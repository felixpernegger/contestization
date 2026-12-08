module

public import Contestization.Targets.ShannonC7

/-!
# Sanity checks for target 9a

`Θ(C₇)` is a genuine supremum (each term is at most `7`), so a record can never exceed `7`, and
the ladder is not empty: `{0, 2, 4}` is independent in `C₇`, so `3` is provable.
-/

@[expose] public section

namespace Contestization.ShannonC7

theorem term_le_seven (n : ℕ) (S : Finset (Fin (n + 1) → ZMod 7)) :
    (S.card : ℝ) ^ ((1 : ℝ) / (n + 1)) ≤ 7 := by
  have h1 : (S.card : ℝ) ≤ (7 : ℝ) ^ (n + 1) := by
    have := S.card_le_univ
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  calc (S.card : ℝ) ^ ((1 : ℝ) / (n + 1)) ≤ ((7 : ℝ) ^ (n + 1)) ^ ((1 : ℝ) / (n + 1)) := by
        gcongr
    _ = 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1)) = 1 := by push_cast; field_simp
        rw [this, Real.rpow_one]

theorem bddAbove_inner (n : ℕ) : BddAbove (Set.range fun S : {S : Finset (Fin (n + 1) → ZMod 7) //
    IsIndependent S} => (S.1.card : ℝ) ^ ((1 : ℝ) / (n + 1))) :=
  ⟨7, by rintro _ ⟨S, rfl⟩; exact term_le_seven n S.1⟩

theorem inner_le_seven (n : ℕ) : (⨆ S : {S : Finset (Fin (n + 1) → ZMod 7) //
    IsIndependent S}, (S.1.card : ℝ) ^ ((1 : ℝ) / (n + 1))) ≤ 7 := by
  have : Nonempty {S : Finset (Fin (n + 1) → ZMod 7) // IsIndependent S} :=
    ⟨⟨∅, by simp [IsIndependent]⟩⟩
  exact ciSup_le fun S => term_le_seven n S.1

/-- Every independent set of `C₇^{⊠(n+1)}` gives a lower bound for `Θ(C₇)`. -/
theorem le_capacity {n : ℕ} (S : Finset (Fin (n + 1) → ZMod 7)) (hS : IsIndependent S) :
    (S.card : ℝ) ^ ((1 : ℝ) / (n + 1)) ≤ capacity :=
  (le_ciSup (bddAbove_inner n) ⟨S, hS⟩).trans
    (le_ciSup (f := fun n : ℕ => ⨆ S : {S : Finset (Fin (n + 1) → ZMod 7) // IsIndependent S},
      (S.1.card : ℝ) ^ ((1 : ℝ) / (n + 1))) ⟨7, by rintro _ ⟨m, rfl⟩; exact inner_le_seven m⟩ n)

theorem capacity_le_seven : capacity ≤ 7 := ciSup_le inner_le_seven

/-- No record on the 9a ladder can exceed the trivial bound `7`. -/
theorem le_seven_of_lower {q : ℚ} (h : Lower q) : (q : ℝ) ≤ 7 := h.trans capacity_le_seven

/-- `{0, 2, 4}` is independent in `C₇`, so `3 ≤ Θ(C₇)`. -/
theorem lower_three : Lower 3 := by
  let S : Finset (Fin 1 → ZMod 7) := {fun _ => 0, fun _ => 2, fun _ => 4}
  have hS : IsIndependent S := by
    simp only [IsIndependent, S, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | exact absurd rfl hxy | exact ⟨0, by simp [Confusable]; decide⟩
  have hc : S.card = 3 := by decide
  have := le_capacity S hS
  rw [hc] at this
  simpa [Lower] using this

end Contestization.ShannonC7
