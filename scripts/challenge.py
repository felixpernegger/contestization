#!/usr/bin/env python3
"""Print a record's challenge, or start a proof repository for it.

    scripts/challenge.py print 9a-lower 3.2588
    scripts/challenge.py init ../my-proof 9a-lower 3.2588 --name MyProof

`print` writes the `Challenge.lean` the judge will generate for that ladder and bound.
`init` creates a Lake project in the layout Palomar uses: `Challenge.lean` (the statement, with
`sorry`), `Solution.lean` (a copy to fill in), `comparator.json`, `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json` pinned to the contest's Mathlib. After
`lake exe cache get`, `lake comparator --config comparator.json` checks the proof locally exactly
as the judge will.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from contest import (MODULE_NAME, ROOT, Rejected, challenge_source, comparator_config,
                     load_ladders, parse_bound)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("print", help="print Challenge.lean")
    pi = sub.add_parser("init", help="create a proof repository")
    pi.add_argument("dir")
    for q in (pp, pi):
        q.add_argument("ladder")
        q.add_argument("bound", help="`3`, `3258840745/1000000000` or `3.258840745`")
    pi.add_argument("--name", default="Proof", help="Lake package name (default: Proof)")
    args = p.parse_args()

    ladders = load_ladders()
    if args.ladder not in ladders:
        p.error(f"unknown ladder {args.ladder}; the ladders are {', '.join(ladders)}")
    try:
        bound = parse_bound(args.bound)
    except Rejected as e:
        p.error(str(e))
    challenge = challenge_source(ROOT, ladders[args.ladder], bound)

    if args.cmd == "print":
        sys.stdout.write(challenge)
        return 0

    if not MODULE_NAME.fullmatch(args.name) or args.name in ("mathlib", "judge", "contestization"):
        p.error("--name must be a fresh Lean identifier")
    d = Path(args.dir)
    if d.exists() and any(d.iterdir()):
        p.error(f"{d} exists and is not empty")
    d.mkdir(parents=True, exist_ok=True)
    (d / "Challenge.lean").write_text(challenge)
    (d / "Solution.lean").write_text(challenge)
    (d / "comparator.json").write_text(comparator_config("Solution"))
    (d / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text())
    (d / "lakefile.toml").write_text(
        f'name = "{args.name}"\n\n'
        '[leanOptions]\nautoImplicit = false\n\n'
        '[[require]]\nname = "mathlib"\n'
        'git = "https://github.com/leanprover-community/mathlib4"\n'
        f'rev = "{_mathlib_tag()}"\n\n'
        '[[lean_lib]]\nname = "Challenge"\n\n'
        '[[lean_lib]]\nname = "Solution"\n')
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    manifest["name"] = args.name
    (d / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")
    (d / ".gitignore").write_text("/.lake\n")
    print(f"Created {d}. Replace the `sorry` in Solution.lean (keep everything else), then run\n"
          f"  lake exe cache get && lake comparator --config comparator.json")
    return 0


def _mathlib_tag() -> str:
    for line in (ROOT / "lakefile.toml").read_text().splitlines():
        if line.startswith("rev = "):
            return line.split('"')[1]
    raise SystemExit("no Mathlib rev in lakefile.toml")


if __name__ == "__main__":
    sys.exit(main())
