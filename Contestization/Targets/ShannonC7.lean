module

public import Mathlib

/-!
# Target 9a: the Shannon capacity of the 7-cycle

Constant 9a of Tao's optimization-constants table:
`Θ(C₇) = sup_{n ≥ 1} α(C₇^{⊠n})^{1/n}`, where `⊠` is the strong graph product and `α` the
independence number. Ladder: lower bounds.

Vertices of `C₇^{⊠n}` are words `Fin n → ZMod 7`. Two distinct words are adjacent when they are,
in every position, equal or adjacent on the cycle; an independent set is a set of words any two
of which differ somewhere by a pair that is neither equal nor adjacent.
-/

@[expose] public section

namespace Contestization.ShannonC7

/-- Two letters are confusable when they are equal or adjacent on the 7-cycle. -/
def Confusable (a b : ZMod 7) : Prop := b - a = 0 ∨ b - a = 1 ∨ a - b = 1

/-- An independent set of the strong power `C₇^{⊠n}`. -/
def IsIndependent {n : ℕ} (S : Finset (Fin n → ZMod 7)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, ¬ Confusable (x i) (y i)

/-- `Θ(C₇)`: the supremum over `n ≥ 1` (written `n + 1`) and over independent sets `S` of
`C₇^{⊠n}` of `|S|^{1/n}`. -/
noncomputable def capacity : ℝ :=
  ⨆ n : ℕ, ⨆ S : {S : Finset (Fin (n + 1) → ZMod 7) // IsIndependent S},
    (S.1.card : ℝ) ^ ((1 : ℝ) / (n + 1))

/-- A record on the 9a ladder proves `q ≤ Θ(C₇)`. -/
def Lower (q : ℚ) : Prop := (q : ℝ) ≤ capacity

end Contestization.ShannonC7
