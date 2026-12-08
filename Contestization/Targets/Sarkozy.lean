module

public import Mathlib

/-!
# Target 4b: the Furstenberg–Sárközy exponent

Constant 4b of Tao's optimization-constants table: with `r(N)` the largest size of a set
`A ⊆ {1, …, N}` with no two elements differing by a nonzero square, `C_{4b}` is the least
constant with `r(N) ≤ N^{C_{4b} + o(1)}`, that is `limsup_{N → ∞} log r(N) / log N`.
Ladder: lower bounds.
-/

@[expose] public section

namespace Contestization.Sarkozy

/-- No two elements of `A` differ by a nonzero square. -/
def SquareDiffFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 0 < m → a ≠ b + m ^ 2

/-- `r N`: the largest size of a square-difference-free subset of `{1, …, N}`. -/
noncomputable def r (N : ℕ) : ℕ :=
  ⨆ A : {A : Finset ℕ // A ⊆ Finset.Icc 1 N ∧ SquareDiffFree A}, A.1.card

/-- `C_{4b} = limsup log r(N) / log N`. -/
noncomputable def exponent : ℝ :=
  Filter.limsup (fun N : ℕ => Real.log (r N) / Real.log N) Filter.atTop

/-- A record on the 4b ladder proves `q ≤ C_{4b}`. -/
def Lower (q : ℚ) : Prop := (q : ℝ) ≤ exponent

end Contestization.Sarkozy
