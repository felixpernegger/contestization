module

public import Contestization.Targets.Sunflower

/-!
# Sanity checks for target 49a

`1 ≤ f n ≤ 2ⁿ`, so `f(n)^{1/n}` lies in `[1, 2]` and `C49` is a genuine `limsup`: no record can
exceed `2`, and the trivial bound `1` is provable.
-/

@[expose] public section

namespace Contestization.Sunflower

open Filter Constant49

theorem one_mem (n : ℕ) : 1 ∈ {k : ℕ | ∃ F : Finset (Set (Fin n)),
    (∀ S ⊆ (F : Set (Set (Fin n))), S.ncard = 3 → ¬ IsSunflower S) ∧ F.card = k} := by
  refine ⟨{∅}, fun S hS h3 _ => ?_, by simp⟩
  have := Set.ncard_le_ncard hS (Set.toFinite _)
  rw [Finset.coe_singleton, Set.ncard_singleton] at this
  omega

theorem bddAbove_set (n : ℕ) : BddAbove {k : ℕ | ∃ F : Finset (Set (Fin n)),
    (∀ S ⊆ (F : Set (Set (Fin n))), S.ncard = 3 → ¬ IsSunflower S) ∧ F.card = k} := by
  classical
  exact ⟨2 ^ n, fun _ ⟨F, _, hF⟩ => hF ▸ (F.card_le_univ.trans (by simp [Fintype.card_set]))⟩

theorem one_le_f (n : ℕ) : 1 ≤ sunflowerFreeMax n := le_csSup (bddAbove_set n) (one_mem n)

theorem f_le_pow (n : ℕ) : sunflowerFreeMax n ≤ 2 ^ n := by
  classical
  exact csSup_le ⟨1, one_mem n⟩ fun _ ⟨F, _, hF⟩ =>
    hF ▸ (F.card_le_univ.trans (by simp [Fintype.card_set]))

theorem root_le_two (n : ℕ) : (sunflowerFreeMax n : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc (sunflowerFreeMax n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
        gcongr; exact_mod_cast f_le_pow n
    _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel
          (by exact_mod_cast hn.ne'), Real.rpow_one]

theorem one_le_root (n : ℕ) : 1 ≤ (sunflowerFreeMax n : ℝ) ^ (1 / (n : ℝ)) :=
  Real.one_le_rpow (by exact_mod_cast one_le_f n) (by positivity)

theorem C49_le_two : C49 ≤ 2 :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop one_le_root)
    (Eventually.of_forall root_le_two)

/-- No record on the 49a ladder can exceed the trivial bound `2`. -/
theorem le_two_of_lower {q : ℚ} (h : Lower q) : (q : ℝ) ≤ 2 := h.trans C49_le_two

/-- The trivial bound `1` is provable. -/
theorem lower_one : Lower 1 := by
  unfold Lower C49
  push_cast
  exact le_limsup_of_frequently_le (Frequently.of_forall one_le_root)
    (isBoundedUnder_of ⟨2, root_le_two⟩)

end Contestization.Sunflower
