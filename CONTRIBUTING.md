# Submitting a record

A submission has two parts: a **proof** in a git repository of your own, and a **record file** in
this repository. Below, `9a-lower` and `R002` stand for your ladder and the next free record
number (one more than the newest file in `records/9a-lower/`, or `R001` on an empty ladder).

## 1. Start a proof repository

From a checkout of this repository:

```bash
python3 scripts/challenge.py init ../my-c7-proof 9a-lower 3258840745/1000000000 --name MyC7Proof
```

The bound is exact: an integer, a fraction `p/q` or a decimal such as `3.258840745`. It must
strictly beat the ladder's previous record. The command creates a Lake project pinned to Lean and
Mathlib v4.36.0, the contest's own version:

* `Challenge.lean`: the target's definitions followed by the theorem you must prove,
  `Submission.bound`, with `sorry`. Do not edit it.
* `Solution.lean`: a copy of `Challenge.lean`. Replace the `sorry` with your proof.
* `comparator.json`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`.

In `Solution.lean` you may add lemmas, and further modules of your own for it to import, but keep
the copied definitions and the theorem statement exactly as they are. The judge compares them
with its own copy. The lemmas in `Contestization/Sanity/` are a starting point: paste what you
need. Do not add dependencies beyond Mathlib.

You may switch to another version: any Lean release from v4.35.0-rc1 on works, with
`lean-toolchain` set to that release and Mathlib pinned at the release tag built for it (for
example `v4.35.0-rc2`). Run `lake update` so that `lake-manifest.json` pins Mathlib's own
dependencies exactly as that Mathlib release does; the judge rejects anything else. It also
checks that the challenge compiles on your version.

Your proof may use any classical reasoning. It may not use `sorry`, `native_decide` or axioms
beyond `propext`, `Quot.sound` and `Classical.choice`. The bound is usually irrational, as in
`α^{1/n}` or the root of a polynomial; round it to a rational in the safe direction and prove that.

## 2. Check it yourself

In your proof repository (needs `bubblewrap`, `apt install bubblewrap`):

```bash
lake exe cache get
```

```bash
lake comparator --config comparator.json
```

This is the check the judge runs. Commit and push, and note the full 40-character commit hash.

## 3. Open the pull request

Fork this repository and add `records/9a-lower/R002.toml`:

```toml
author = "Your Name"
repo = "https://github.com/<you>/my-c7-proof"
rev = "<full 40-character commit of the proof>"
module = "Solution"
bound = "3258840745/1000000000"
description = "Recursive construction of [Ga26], n = 15"
```

`module` names the module that proves `Submission.bound`. The description shows on the
leaderboard; it is not checked, so keep it honest and credit the construction you formalize.
Open a pull request whose only change is this file. Anything else is closed automatically.

To run the full judge on your fork first, commit the record file and run
`python3 scripts/judge.py records/9a-lower/R002.toml`. It prints `accepted`, `rejected` with a
reason, or `error`. CI runs exactly this.

If two people submit the same record number, the first to be merged wins. The other has to
renumber, and must then beat the new record instead.

## Registering with Palomar

The proof repository already has Palomar's layout. To register it at
[palomar-registry.org](https://palomar-registry.org) as well, add the `formalization.yaml` they
ask for and follow their [submission guide](https://palomar-registry.org/how-to-submit).

# For maintainers

* Protect `main`, require the `submission-format` status and the `CI` and `Judge` workflows, and
  allow auto-merge. The `Verdict` workflow merges accepted records and closes rejected ones.
* Create the label `needs-manual-judge`. When a proof is too big for CI, run `scripts/judge.py`
  on the pull request's head inside a throwaway VM or container. Post the verdict JSON in the pull
  request, then merge or close by hand.
* `test/challenges.sh` checks that every ladder's challenge compiles. `test/e2e.sh` runs the judge
  on honest and cheating submissions (about 20 GB of disk, needs `bubblewrap`). Run it after
  changing `scripts/` or bumping Lean.
* A new ladder is a target file in `Contestization/Targets/` (importing only Mathlib), its sanity
  lemmas, and an entry in `ladders.toml`.
* Never edit a target file once its ladder has records: the records were judged against it. Fix a
  wrong definition by opening a new ladder.
* Bumping the contest's own Lean or Mathlib (the build, the scaffold and the seeded packages the
  judge reuses): run both tests afterwards. Submissions choose their own version from v4.35.0-rc1
  on, so a bump never invalidates a record.
