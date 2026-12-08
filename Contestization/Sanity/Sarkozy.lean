module

public import Contestization.Targets.Sarkozy

/-!
# Sanity checks for target 4b

`1 ≤ r N ≤ N` for `N ≥ 1`, so `log r(N) / log N` lies in `[0, 1]` for `N ≥ 2` and its `limsup` is
genuine: no record can exceed `1`, and the trivial bound `0` is provable.
-/

@[expose] public section

namespace Contestization.Sarkozy

open Filter

theorem card_le {N : ℕ} (A : {A : Finset ℕ // A ⊆ Finset.Icc 1 N ∧ SquareDiffFree A}) :
    A.1.card ≤ N := by
  simpa using Finset.card_le_card A.2.1

theorem r_le (N : ℕ) : r N ≤ N := by
  have : Nonempty {A : Finset ℕ // A ⊆ Finset.Icc 1 N ∧ SquareDiffFree A} :=
    ⟨⟨∅, by simp [SquareDiffFree]⟩⟩
  exact ciSup_le card_le

theorem one_le_r {N : ℕ} (hN : 1 ≤ N) : 1 ≤ r N := by
  have h : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N ∧ SquareDiffFree {1} := by
    refine ⟨by simpa using hN, ?_⟩
    intro a ha b hb m hm
    simp only [Finset.mem_singleton] at ha hb
    subst ha hb
    have : 0 < m ^ 2 := by positivity
    omega
  exact le_ciSup_of_le ⟨N, by rintro _ ⟨A, rfl⟩; exact card_le A⟩ ⟨{1}, h⟩ (by simp)

theorem ratio_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ Real.log (r N) / Real.log N :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_r hN))
    (Real.log_nonneg (by exact_mod_cast hN))

theorem ratio_le_one {N : ℕ} (hN : 1 ≤ N) : Real.log (r N) / Real.log N ≤ 1 := by
  rcases (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]
    exact Real.log_le_log (by exact_mod_cast one_le_r hN) (by exact_mod_cast r_le N)

theorem exponent_le_one : exponent ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
      (eventually_atTop.2 ⟨1, fun _ hN => ratio_nonneg hN⟩))
    (eventually_atTop.2 ⟨1, fun _ hN => ratio_le_one hN⟩)

/-- No record on the 4b ladder can exceed the trivial bound `1`. -/
theorem le_one_of_lower {q : ℚ} (h : Lower q) : (q : ℝ) ≤ 1 := h.trans exponent_le_one

/-- The trivial bound `0` is provable. -/
theorem lower_zero : Lower 0 := by
  unfold Lower exponent
  push_cast
  exact le_limsup_of_frequently_le
    (frequently_atTop.2 fun a => ⟨max a 1, le_max_left _ _, ratio_nonneg (le_max_right _ _)⟩)
    (isBoundedUnder_of_eventually_le (eventually_atTop.2 ⟨1, fun _ hN => ratio_le_one hN⟩))

end Contestization.Sarkozy
