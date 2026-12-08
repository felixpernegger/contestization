module

public import Contestization.Targets.RamseyK4

/-!
# Sanity checks for target 89a

`minMonoK4Density n` lies in `[0, 1]`, so `C89` is a genuine `limsup`: no record can go below `0`,
and the trivial bound `1` is provable.
-/

@[expose] public section

namespace Contestization.RamseyK4

open Filter Constant89

theorem monoK4_le_choose (n : ℕ) (G : SimpleGraph (Fin n)) : monoK4 n G ≤ n.choose 4 := by
  classical
  unfold monoK4
  calc _ ≤ ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card = 4).card :=
        Finset.card_le_card fun S hS => by
          simp only [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩
    _ = n.choose 4 := by
        rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]

theorem ratio_mem (n : ℕ) (G : SimpleGraph (Fin n)) :
    0 ≤ (monoK4 n G : ℝ) / (Nat.choose n 4 : ℝ) ∧ (monoK4 n G : ℝ) / (Nat.choose n 4 : ℝ) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases (Nat.cast_nonneg (n.choose 4) : (0 : ℝ) ≤ _).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]; exact_mod_cast monoK4_le_choose n G

theorem density_nonneg (n : ℕ) : 0 ≤ minMonoK4Density n := by
  unfold minMonoK4Density
  exact Real.sInf_nonneg (by rintro _ ⟨G, rfl⟩; exact (ratio_mem n G).1)

theorem density_le_one (n : ℕ) : minMonoK4Density n ≤ 1 := by
  unfold minMonoK4Density
  refine (csInf_le ⟨0, ?_⟩ (Set.mem_ofPred.2 ⟨⊥, rfl⟩)).trans (ratio_mem n ⊥).2
  rintro _ ⟨G, rfl⟩
  exact (ratio_mem n G).1

theorem zero_le_C89 : 0 ≤ C89 :=
  le_limsup_of_frequently_le (Frequently.of_forall density_nonneg)
    (isBoundedUnder_of ⟨1, density_le_one⟩)

/-- No record on the 89a ladder can go below `0`. -/
theorem nonneg_of_upper {q : ℚ} (h : Upper q) : (0 : ℝ) ≤ q := zero_le_C89.trans h

/-- The trivial bound `1` is provable. -/
theorem upper_one : Upper 1 := by
  unfold Upper C89
  push_cast
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop density_nonneg)
    (Eventually.of_forall density_le_one)

end Contestization.RamseyK4
