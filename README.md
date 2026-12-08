# contestization

Formally verified records for open optimization constants.

[Tao's optimization-constants table](https://teorth.github.io/optimizationproblems/) collects
constants whose exact values are unknown, with the best bounds anyone has proved. Many of those
bounds now come with Lean proofs, but there is no single place that checks them by one standard
and ranks them. This repository is that place: an append-only ladder of records per constant, in
the style of [name-the-biggest-number](https://github.com/kim-em/name-the-biggest-number), where
every record is a Lean proof checked by CI and has to beat the one before it. The idea goes back
to Michael Stoll's
[suggestion on the Lean Zulip](https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/New.20results.20by.20Alp.C3.B6ge.20and.20anonymous.20author)
of a contest to bring down explicit constants.

See [RECORDS.md](RECORDS.md) for the standings.

## Ladders

A ladder is one side of one constant. A record on a lower ladder proves `C ≥ q`, on an upper
ladder `C ≤ q`, for an exact rational `q`.

| Ladder | Constant | Statement | Literature on 2026-12-08 |
|---|---|---|---|
| `9a-lower` | Shannon capacity of the 7-cycle | [ShannonC7.lean](Contestization/Targets/ShannonC7.lean) | 3.2588 ≤ Θ(C₇) ≤ 3.3177 |
| `89a-upper` | Ramsey multiplicity constant of K₄ | [RamseyK4.lean](Contestization/Targets/RamseyK4.lean) | 0.0296 ≤ C ≤ 0.030139 |
| `49a-lower` | Erdős–Szemerédi 3-sunflower-free capacity | [Sunflower.lean](Contestization/Targets/Sunflower.lean) | 1.56786 ≤ μ₃ ≤ 1.8899 |
| `1b-lower`, `1b-upper` | Erdős minimum overlap constant | [MinOverlap.lean](Contestization/Targets/MinOverlap.lean) | 0.380636 ≤ C ≤ 0.380856 |
| `4b-lower` | Furstenberg–Sárközy exponent | [Sarkozy.lean](Contestization/Targets/Sarkozy.lean) | 0.75807 ≤ C ≤ 1 − c |

Each ladder is on the side where the constant has been moving; the other sides have been stuck
for years (Lovász θ for 9a) or rest on large flag-algebra computations (89a). The ladders started
empty: the first record on a ladder only has to be a proof, and every later one has to beat the
previous record. The literature column is context, not a threshold.
[ladders.toml](ladders.toml) is the list the scripts read.

### Definitions

The target files are this contest's own and frozen once a ladder has records. Nothing depends on
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), but three files
reuse its definitions verbatim, names included, so that existing proofs carry over:

* **1b**: `Erdos36.M` and `Erdos36.MinOverlapQuotient` from `ErdosProblems/36.lean`. Records bound
  `liminf M(n)/n` from below and `limsup M(n)/n` from above, so neither side relies on the limit
  existing. This is Erdős's discrete form; Tao's table states the equivalent continuous form.
* **89a** and **49a**: `Constant89.C89` and `Constant49.C49` as proposed in formal-conjectures pull
  requests [#9082](https://github.com/google-deepmind/formal-conjectures/pull/9082) and
  [#9071](https://github.com/google-deepmind/formal-conjectures/pull/9071). Both are the `limsup`
  of the defining sequence, as in Tao's table.
* **9a** and **4b** are written from Tao's definitions:
  `Θ(C₇) = sup_{n ≥ 1} α(C₇^{⊠n})^{1/n}` and `C_{4b} = limsup log r(N) / log N`.

For every target, [Contestization/Sanity](Contestization/Sanity) proves in Lean the trivial
bounds, for example `Θ(C₇) ≤ 7` and `Lower 3`. These rule out a junk value (an unbounded
`sSup`, say) that would make a ladder trivially winnable or impossible.

## Rules

1. **A record** is a file `records/<ladder>/R<NNN>.toml` naming an exact rational bound and a Lean
   proof in your own git repository, pinned by commit.
2. **It must prove** `theorem Submission.bound : <Lower or Upper> q`, with the target's
   definitions exactly as in its file, and `q` must strictly beat the previous record.
3. **Proofs may be classical.** Only the axioms `propext`, `Quot.sound` and `Classical.choice`
   are allowed. No `sorry`, `native_decide` or new axioms. The proof may depend on Mathlib only.
4. **Credit.** If a record formalizes someone else's construction or argument, say so in its
   description.

**Versions.** A proof may use any Lean release from v4.35.0-rc1 on (the first with
`lake comparator`), with Mathlib pinned at the release tag built for it. Its only other
dependencies are Mathlib's own, pinned exactly as that Mathlib release pins them. The judge
checks that the challenge compiles on the chosen version. The contest's own build, and the
scaffold `scripts/challenge.py init` creates, use v4.36.0.

## How submissions are checked

1. The [submission-format](.github/workflows/submission.yml) check confirms the pull request adds
   exactly one file, the next record of an existing ladder.
2. The [judge](.github/workflows/judge.yml) runs [`scripts/judge.py`](scripts/judge.py). It checks
   that the bound beats the previous record, clones your repository at the pinned commit, and
   writes a challenge module: the target file, verbatim, followed by the theorem with `sorry`.
   Then it runs `lake comparator`, which builds your code in a sandbox, checks that your
   theorem and every definition it mentions match the challenge, replays the proof in the Lean
   kernel and checks the axioms.
3. An accepted record is merged automatically. A rejected one is closed with the reason.
   A proof too big for GitHub's runners (6 hours) is labelled `needs-manual-judge`, and a
   maintainer runs the same script on a bigger machine.

The [end-to-end test](test/e2e.sh) plays honest and cheating submissions through the real judge:
an extra axiom, a proof of a weaker bound, a redefined `Lower`, and a bound that does not improve.

### Palomar

Proof repositories use the layout of the [Palomar registry](https://palomar-registry.org):
`Challenge.lean` (the statement, which imports only Mathlib), `Solution.lean`, `comparator.json`.
`scripts/challenge.py init` creates one. The same repository can therefore also be registered
with Palomar, which additionally asks for a `formalization.yaml`. Palomar records that a proof
checks but does not rank results; this contest ranks them.

## Repository layout

```
ladders.toml              the ladders
Contestization/Targets/   the target definitions, pasted into every challenge
Contestization/Sanity/    trivial bounds, proving the definitions are not degenerate
records/                  accepted records, one .toml each
scripts/                  judge.py, challenge.py, leaderboard.py, contest.py (shared)
test/                     challenges.sh (every challenge compiles), e2e.sh (the judge)
```

The definitions copied from formal-conjectures are Apache-2.0, Copyright The Formal Conjectures
Authors; each target file names the commit it copies.
