/-
The definitions in namespace `Constant89` below are copied verbatim, except for the
`@[optimization_constant]` attribute, from google-deepmind/formal-conjectures pull request #9082
(FormalConjectures/OptimizationConstants/89a.lean at commit
fde4637b4054fa354c75db834370b216ce2e1ccf), Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0. The copy is this contest's own and frozen: it does
not track later changes to formal-conjectures.
-/
module

public import Mathlib

/-!
# Target 89a: the Ramsey multiplicity constant of `K₄`

Constant 89a of Tao's optimization-constants table: the limit, as `n → ∞`, of the least number of
monochromatic `K₄`s in a 2-colouring of the edges of `K_n`, divided by `n choose 4`. As in
formal-conjectures, the constant is defined as the `limsup`; the limit exists by an averaging
argument. Ladder: upper bounds.
-/

@[expose] public section

open Filter

namespace Constant89

/-- The number of 4-element vertex sets that are monochromatic in the 2-colouring of `K_n`
given by a graph `G` (red edges) and its complement (blue edges). -/
noncomputable def monoK4 (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S : Finset (Fin n) =>
    S.card = 4 ∧ (G.IsClique (S : Set (Fin n)) ∨ Gᶜ.IsClique (S : Set (Fin n))))).card

/-- The minimum density of monochromatic copies of `K₄` over all 2-colourings of `K_n`. -/
noncomputable def minMonoK4Density (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ G : SimpleGraph (Fin n), r = (monoK4 n G : ℝ) / (Nat.choose n 4 : ℝ)}

/-- **Tao's Optimization Constant 89a / Ramsey multiplicity constant of `K₄`**:
$$C_{89} = \lim_{n \to \infty} \frac{\min k_4}{\binom{n}{4}},$$
where the minimum is over all 2-colourings of the edges of `K_n`. The limit exists by an
averaging argument, so the displayed `limsup` is the value. -/
noncomputable def C89 : ℝ :=
  limsup minMonoK4Density atTop

end Constant89

namespace Contestization.RamseyK4

/-- A record on the 89a ladder proves `C89 ≤ q`. -/
def Upper (q : ℚ) : Prop := Constant89.C89 ≤ q

end Contestization.RamseyK4
