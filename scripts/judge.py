#!/usr/bin/env python3
"""Judge one record submission.

    scripts/judge.py records/9a-lower/R002.toml

Run it from a clean checkout of this repository in which the record file is committed. It

1. checks the record file and that its bound strictly beats the ladder's previous record;
2. clones the proof repository at the pinned commit and checks its shape: lakefile.toml, a Lean
   release from v4.35.0-rc1 on, Mathlib pinned at a release tag built for that Lean, and no
   dependencies beyond Mathlib's own, pinned as that Mathlib release pins them;
3. writes a throwaway Lake project in the work directory whose `ContestChallenge` module is the target
   file followed by `theorem Submission.bound : <predicate> q := by sorry`, and runs
   `lake comparator` on it against the record's solution module.

The verdict goes to stdout and, with --verdict FILE, to a JSON file:
`accepted`, `rejected` (the submission is wrong) or `error` (the judge could not finish).
CI uses exactly this script; maintainers run it by hand when a proof is too big for CI.
`lake update` and `lake comparator` build the submission's Lean code; comparator sandboxes the
build, but run the script in a throwaway VM or container when judging by hand anyway.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
import urllib.request
from pathlib import Path

from contest import (MODULE_NAME, RECORD_PATH, SHA, Rejected, challenge_source,
                     comparator_config, improves, load_ladders, mathlib_rev, parse_bound)

# A proof repository may use any Lean release from v4.35.0-rc1 on (the first with
# `lake comparator`), with Mathlib pinned at a release tag built for it. Its other dependencies
# must be exactly Mathlib's own, at the revisions that Mathlib release pins: `lake update` runs
# outside the sandbox and may execute dependencies' build files, so nothing unvetted gets in.
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
TOOLCHAIN = re.compile(r"leanprover/lean4:v4\.(\d+)\.\d+(-rc\d+)?")
MIN_MINOR = 35


# The judge's own challenge module; a different name from the `Challenge` of a Palomar-style
# proof repository, which is also in the judge's workspace.
CHALLENGE = "ContestChallenge"


class JudgeError(Exception):
    """The judge could not finish; says nothing about the submission."""


def run(cmd: list[str], cwd: Path, timeout: int | None = None, check: bool = True,
        env: dict | None = None, quiet: bool = False) -> subprocess.CompletedProcess:
    print(f"$ {' '.join(cmd)}  (in {cwd})", file=sys.stderr, flush=True)
    proc = subprocess.run(cmd, cwd=cwd, timeout=timeout, text=True, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not quiet or proc.returncode != 0:
        sys.stderr.write(proc.stdout[-20000:])
    if check and proc.returncode != 0:
        raise JudgeError(f"`{' '.join(cmd)}` failed with exit code {proc.returncode}")
    return proc


def load_record(contest: Path, rel: str, allow_local: bool) -> dict:
    m = RECORD_PATH.fullmatch(rel)
    if not m:
        raise Rejected(f"{rel}: records live at records/<ladder>/R<NNN>.toml")
    key, num = m.group(1), int(m.group(2))
    ladders = load_ladders(contest)
    if key not in ladders:
        raise Rejected(f"unknown ladder {key}; the ladders are {', '.join(ladders)}")
    ladder = ladders[key]
    if num < 1:
        raise Rejected("record numbers start at R001")
    for k in range(1, num):
        if not (contest / f"records/{key}/R{k:03}.toml").is_file():
            raise Rejected(f"missing records/{key}/R{k:03}.toml: records must be contiguous")
    if (contest / f"records/{key}/R{num + 1:03}.toml").exists():
        raise Rejected(f"R{num:03} is not the newest {key} record")

    with open(contest / rel, "rb") as f:
        meta = tomllib.load(f)
    for field in ("author", "repo", "rev", "module", "bound"):
        if not isinstance(meta.get(field), str) or not meta[field]:
            raise Rejected(f"{rel}: `{field}` must be a non-empty string")
    if not SHA.fullmatch(meta["rev"]):
        raise Rejected(f"{rel}: `rev` must be a full 40-character commit hash")
    if not MODULE_NAME.fullmatch(meta["module"]) or meta["module"] in ("Challenge", CHALLENGE):
        raise Rejected(f"{rel}: `module` must name the Lean module that proves the record")
    repo = meta["repo"]
    if not (repo.startswith("https://") or (allow_local and Path(repo).is_absolute())):
        raise Rejected(f"{rel}: `repo` must be an https:// git URL")
    bound = parse_bound(meta["bound"])

    if num > 1:
        with open(contest / f"records/{key}/R{num - 1:03}.toml", "rb") as f:
            old = parse_bound(tomllib.load(f)["bound"])
        if not improves(ladder["direction"], bound, old):
            word = "above" if ladder["direction"] == "lower" else "below"
            raise Rejected(f"the bound {bound} is not strictly {word} the previous record {old}")
    return {"key": key, "num": num, "ladder": ladder, "meta": meta, "bound": bound}


def mathlib_release(rev: str) -> tuple[str, dict, str]:
    """The Mathlib release tag at commit `rev`, with that release's manifest and toolchain."""
    tags: dict[str, str] = {}
    out = run(["git", "ls-remote", "--tags", MATHLIB_URL, "v4.*"], Path.cwd(), quiet=True).stdout
    for line in out.splitlines():
        sha, ref = line.split("\t")
        tag = ref.removeprefix("refs/tags/").removesuffix("^{}")
        if ref.endswith("^{}") or sha not in tags:
            tags[sha] = tag
    if rev not in tags:
        raise Rejected("Mathlib must be pinned at the commit of a Mathlib release tag "
                       f"(v4.{MIN_MINOR}.0-rc1 or later), not {rev}")
    base = f"https://raw.githubusercontent.com/leanprover-community/mathlib4/{rev}/"
    try:
        with urllib.request.urlopen(base + "lake-manifest.json", timeout=60) as r:
            manifest = json.load(r)
        with urllib.request.urlopen(base + "lean-toolchain", timeout=60) as r:
            toolchain = r.read().decode().strip()
    except OSError as e:
        raise JudgeError(f"could not fetch Mathlib {tags[rev]}'s manifest: {e}")
    return tags[rev], manifest, toolchain


def fetch_submission(work: Path, rec: dict) -> tuple[str, Path, str, str, str]:
    """Clone and vet the proof repository. Returns its package name, its checkout, its
    toolchain, and its Mathlib revision and release tag."""
    src = work / "submission-src"
    meta = rec["meta"]
    run(["git", "clone", "--quiet", "--no-checkout", meta["repo"], str(src)], work)
    if run(["git", "checkout", "--quiet", meta["rev"]], src, check=False).returncode != 0:
        raise Rejected(f"commit {meta['rev']} not found in {meta['repo']}")
    if (src / "lakefile.lean").exists() or not (src / "lakefile.toml").is_file():
        raise Rejected("the proof repository must use lakefile.toml (no lakefile.lean)")
    tc = src / "lean-toolchain"
    toolchain = tc.read_text().strip() if tc.is_file() else ""
    m = TOOLCHAIN.fullmatch(toolchain)
    if not m or int(m.group(1)) < MIN_MINOR:
        raise Rejected(f"the proof repository's lean-toolchain must be a Lean release "
                       f"v4.{MIN_MINOR}.0-rc1 or later, not {toolchain!r}")

    manifest = src / "lake-manifest.json"
    if not manifest.is_file():
        raise Rejected("the proof repository must commit its lake-manifest.json")
    pkgs = {p.get("name"): p for p in json.loads(manifest.read_text()).get("packages", [])}
    ml = pkgs.pop("mathlib", None)
    if not ml or ml.get("type") != "git" or ml.get("url", "").removesuffix(".git") != MATHLIB_URL:
        raise Rejected(f"the proof repository must depend on Mathlib from {MATHLIB_URL}")
    tag, ml_manifest, ml_toolchain = mathlib_release(ml.get("rev", ""))
    if toolchain != ml_toolchain:
        raise Rejected(f"Mathlib {tag} is built with {ml_toolchain}, but the proof repository "
                       f"uses {toolchain}")
    allowed = {p["name"]: p for p in ml_manifest.get("packages", [])}
    for name, p in pkgs.items():
        want = allowed.get(name)
        if not want:
            raise Rejected(f"the proof repository may only depend on Mathlib, found {name!r}")
        if (p.get("url"), p.get("rev")) != (want.get("url"), want.get("rev")):
            raise Rejected(f"dependency {name!r} must be pinned as in Mathlib {tag}'s manifest")

    with open(src / "lakefile.toml", "rb") as f:
        lakefile = tomllib.load(f)
    name = lakefile.get("name")
    if not isinstance(name, str) or not MODULE_NAME.fullmatch(name) \
            or name in set(allowed) | {"mathlib", "judge", "contestization"}:
        raise Rejected("the proof repository's lakefile needs a distinct package name")
    return name, src, toolchain, ml["rev"], tag


def write_project(work: Path, contest: Path, rec: dict, sub_name: str, sub_src: Path,
                  toolchain: str) -> Path:
    proj = work / "judge"
    proj.mkdir()
    (proj / "lean-toolchain").write_text(toolchain + "\n")
    (proj / "lakefile.toml").write_text(
        'name = "judge"\n\n'
        '[leanOptions]\nautoImplicit = false\n\n'
        f'[[require]]\nname = "{sub_name}"\n'
        f'git = "{sub_src}"\nrev = "{rec["meta"]["rev"]}"\n\n'
        f'[[lean_lib]]\nname = "{CHALLENGE}"\n')
    (proj / f"{CHALLENGE}.lean").write_text(challenge_source(contest, rec["ladder"], rec["bound"]))
    (proj / "comparator.json").write_text(comparator_config(rec["meta"]["module"], CHALLENGE))
    return proj


def seed_packages(contest: Path, proj: Path) -> None:
    """Copy the contest's resolved dependencies (Mathlib, already built) into the judge project,
    so that nothing is cloned or rebuilt. A copy, not links: the judged build may write there."""
    src = contest / ".lake" / "packages"
    if not src.is_dir():
        return
    dst = proj / ".lake" / "packages"
    dst.parent.mkdir(parents=True)
    run(["cp", "-a", "--reflink=auto", str(src), str(dst)], proj)


def judge(args: argparse.Namespace) -> dict:
    contest = Path(args.contest).resolve()
    rel = os.path.relpath(Path(args.record).resolve(), contest)
    status = run(["git", "status", "--porcelain", "--", "records", "Contestization",
                  "ladders.toml"], contest).stdout
    if status.strip():
        raise JudgeError("commit the record file first: the judge reads the committed tree")
    rec = load_record(contest, rel, args.allow_local_repos)

    work = Path(args.work).resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)
    sub_name, sub_src, toolchain, ml_rev, ml_tag = fetch_submission(work, rec)
    proj = write_project(work, contest, rec, sub_name, sub_src, toolchain)
    env = {**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
    seeded = ml_rev == mathlib_rev(contest)
    if seeded:  # the contest's own Mathlib, already built: copy it instead of downloading
        seed_packages(contest, proj)
    run(["lake", "update"], proj, env=env)
    if not seeded:
        run(["lake", "exe", "cache", "get"], proj)
    if run(["lake", "build", CHALLENGE], proj, check=False).returncode != 0:
        raise Rejected(f"the challenge does not compile against Mathlib {ml_tag}; "
                       "use a newer Mathlib release")
    proc = run(["lake", "comparator", "--config", "comparator.json"] +
               (["--paranoid"] if args.paranoid else []),
               proj, timeout=args.timeout, check=False)
    if proc.returncode == 0:
        return {"verdict": "accepted", "ladder": rec["key"], "bound": str(rec["bound"])}
    if proc.returncode == 1:
        raise Rejected("lake comparator rejected the proof (see the log above)")
    raise JudgeError(f"lake comparator could not start (exit code {proc.returncode})")


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("record", help="path to records/<ladder>/R<NNN>.toml")
    p.add_argument("--contest", default=".", help="checkout of this repository (default: .)")
    p.add_argument("--work", default="judge-work", help="scratch directory, wiped first")
    p.add_argument("--timeout", type=int, default=None, help="seconds for lake comparator")
    p.add_argument("--paranoid", action="store_true", help="also run the external kernels")
    p.add_argument("--verdict", help="also write the verdict JSON here")
    p.add_argument("--allow-local-repos", action="store_true", help=argparse.SUPPRESS)
    args = p.parse_args()
    try:
        result = judge(args)
    except Rejected as e:
        result = {"verdict": "rejected", "reason": str(e)}
    except subprocess.TimeoutExpired:
        result = {"verdict": "error", "reason": "timed out: needs a maintainer to judge by hand"}
    except JudgeError as e:
        result = {"verdict": "error", "reason": str(e)}
    result["record"] = args.record
    out = json.dumps(result, indent=2)
    print(out)
    if args.verdict:
        Path(args.verdict).write_text(out + "\n")
    return {"accepted": 0, "rejected": 1}.get(result["verdict"], 2)


if __name__ == "__main__":
    sys.exit(main())
