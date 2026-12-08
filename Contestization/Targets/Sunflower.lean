/-
`IsSunflowerWithKernel` and `IsSunflower` below are copied verbatim from
google-deepmind/formal-conjectures,
FormalConjecturesForMathlib/Combinatorics/SetFamily/Sunflower.lean at commit
ffdd8feb5fd9a6bdac1ebf9cbb2fa357c4272f72. The definitions in namespace `Constant49` are copied
verbatim, except for the `@[optimization_constant]` attribute, from formal-conjectures pull
request #9071 (FormalConjectures/OptimizationConstants/49a.lean at commit
86a6185dc62094193204c576a0e059654d426268). Both are Copyright The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0. The copies are this contest's own and frozen: they
do not track later changes to formal-conjectures.
-/
module

public import Mathlib

/-!
# Target 49a: the Erdős–Szemerédi 3-sunflower-free capacity

Constant 49a of Tao's optimization-constants table: `lim_{n → ∞} f(n)^{1/n}`, where `f(n)` is the
largest size of a family of subsets of an `n`-element set containing no 3-sunflower (three
distinct sets with equal pairwise intersections). As in Tao's table and formal-conjectures, the
constant is defined as the `limsup`; the limit exists by a tensor-power argument.
Ladder: lower bounds.
-/

@[expose] public section

variable {α : Type*}

/--
A sunflower `F` with kernel `S` is a collection of sets in which all possible distinct pairs of sets
share the same intersection `S`.
-/
def IsSunflowerWithKernel (F : Set (Set α)) (S : Set α) : Prop :=
  F.Pairwise (fun A B => A ∩ B = S)

/--
A sunflower `F` is a collection of sets in which all possible distinct pairs of sets share the
same intersection.
-/
def IsSunflower (F : Set (Set α)) : Prop := ∃ S, IsSunflowerWithKernel F S

open Filter

namespace Constant49

/-- $f(n)$ is the maximum size of a family of subsets of $\{1, \dots, n\}$ that contains no
3-sunflower, that is, no three distinct members whose pairwise intersections coincide. -/
noncomputable def sunflowerFreeMax (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Set (Fin n)),
    (∀ S ⊆ (F : Set (Set (Fin n))), S.ncard = 3 → ¬ IsSunflower S) ∧ F.card = k}

/-- **Tao's Optimization Constant 49a / Erdős–Szemerédi 3-sunflower-free capacity**:
$$C_{49} = \lim_{n \to \infty} f(n)^{1/n},$$
the exponential growth rate of the largest sunflower-free family in $2^{[n]}$.

The limit exists because $f(m + n) \ge f(m)f(n)$: the family of unions $A \cup B$ with
$A$ and $B$ ranging over two sunflower-free families is again sunflower-free. Hence the
constant also equals the displayed `limsup`. -/
noncomputable def C49 : ℝ :=
  limsup (fun n : ℕ => (sunflowerFreeMax n : ℝ) ^ (1 / (n : ℝ))) atTop

end Constant49

namespace Contestization.Sunflower

/-- A record on the 49a ladder proves `q ≤ C49`. -/
def Lower (q : ℚ) : Prop := (q : ℝ) ≤ Constant49.C49

end Contestization.Sunflower
