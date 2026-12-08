"""Shared by judge.py, challenge.py and leaderboard.py: ladders, records, bounds, challenges."""

from __future__ import annotations

import json
import re
import tomllib
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

RECORD_PATH = re.compile(r"^records/([0-9]+[a-z]-(?:lower|upper))/R(\d{3})\.toml$")
MODULE_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$")
SHA = re.compile(r"^[0-9a-f]{40}$")
BOUND = re.compile(r"^(\d+)(?:/(\d+)|\.(\d+))?$")
MAX_BOUND_CHARS = 400

THEOREM = "Submission.bound"
PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


class Rejected(Exception):
    """The submission is wrong."""


def load_ladders(root: Path = ROOT) -> dict[str, dict]:
    with open(root / "ladders.toml", "rb") as f:
        ladders = tomllib.load(f)["ladders"]
    for key, lad in ladders.items():
        assert lad["direction"] in ("lower", "upper"), key
    return ladders


def parse_bound(text: object) -> Fraction:
    """`bound` is a string: an integer `p`, a fraction `p/q` or a decimal `d.ddd`, all exact."""
    if not isinstance(text, str) or len(text) > MAX_BOUND_CHARS:
        raise Rejected(f"`bound` must be a string of at most {MAX_BOUND_CHARS} characters")
    m = BOUND.fullmatch(text)
    if not m:
        raise Rejected("`bound` must look like `3`, `3258840745/1000000000` or `3.258840745`")
    if m.group(2) is not None:
        if int(m.group(2)) == 0:
            raise Rejected("`bound` has denominator 0")
        return Fraction(int(m.group(1)), int(m.group(2)))
    if m.group(3) is not None:
        return Fraction(text)
    return Fraction(int(m.group(1)))


def lean_rat(q: Fraction) -> str:
    return f"({q.numerator} : ℚ)" if q.denominator == 1 else \
        f"({q.numerator} / {q.denominator} : ℚ)"


def improves(direction: str, new: Fraction, old: Fraction) -> bool:
    return new > old if direction == "lower" else new < old


def challenge_source(root: Path, ladder: dict, bound: Fraction) -> str:
    """The challenge: the target file verbatim, then the theorem the record must prove."""
    text = (root / ladder["file"]).read_text()
    if not text.endswith("\n"):
        text += "\n"
    return (text + "\nnamespace Submission\n\n"
            f"/-- The record: {'a lower' if ladder['direction'] == 'lower' else 'an upper'} "
            f"bound for constant {ladder['constant']}. -/\n"
            f"theorem bound : {ladder['predicate']} {lean_rat(bound)} := by\n  sorry\n\n"
            "end Submission\n")


def comparator_config(solution_module: str, challenge_module: str = "Challenge") -> str:
    return json.dumps({
        "challenge_module": challenge_module,
        "solution_module": solution_module,
        "theorem_names": [THEOREM],
        "permitted_axioms": PERMITTED_AXIOMS,
    }, indent=2) + "\n"


def mathlib_rev(root: Path = ROOT) -> str:
    pkgs = json.loads((root / "lake-manifest.json").read_text())["packages"]
    return next(p["rev"] for p in pkgs if p["name"] == "mathlib")


def ladder_records(root: Path, key: str) -> list[tuple[int, dict, Fraction]]:
    out = []
    for path in sorted((root / "records" / key).glob("R[0-9][0-9][0-9].toml")):
        meta = tomllib.loads(path.read_text())
        out.append((int(path.stem[1:]), meta, parse_bound(meta.get("bound"))))
    return out
