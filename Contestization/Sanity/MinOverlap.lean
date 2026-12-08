module

public import Contestization.Targets.MinOverlap

/-!
# Sanity checks for target 1b

`0 ≤ M(n) ≤ n`, so `M(n) / n` lies in `[0, 1]` and its `liminf` and `limsup` are genuine: no lower
record can exceed `1`, no upper record can go below `0`, and the trivial bounds `0` (lower) and
`1` (upper) are provable.
-/

@[expose] public section

namespace Contestization.MinOverlap

open Filter Erdos36

theorem overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext h (by omega)

theorem M_le (n : ℕ) : M n ≤ n := by
  let A := Finset.Icc (1 : ℤ) n
  let B := Finset.Icc ((n : ℤ) + 1) (2 * n)
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.2 fun x hx hx' => by simp [A, B] at hx hx'; omega
  have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n) := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
  have hA : A.card = n := by simp [A]
  have hcard : A.card = B.card := by simp [A, B]; omega
  calc M n ≤ MaxOverlap A B := Nat.sInf_le ⟨A, B, hdisj, hunion, hcard, rfl⟩
    _ ≤ A.card := ciSup_le fun k => overlap_le_card_left A B k
    _ = n := hA

theorem quotient_nonneg (n : ℕ) : 0 ≤ MinOverlapQuotient n := by
  unfold MinOverlapQuotient; positivity

theorem quotient_le_one (n : ℕ) : MinOverlapQuotient n ≤ 1 := by
  unfold MinOverlapQuotient
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast M_le n

/-- No record on the 1b lower ladder can exceed `1`. -/
theorem le_one_of_lower {q : ℚ} (h : Lower q) : (q : ℝ) ≤ 1 :=
  h.trans (liminf_le_of_frequently_le (Frequently.of_forall quotient_le_one)
    (isBoundedUnder_of ⟨0, quotient_nonneg⟩))

/-- No record on the 1b upper ladder can go below `0`. -/
theorem nonneg_of_upper {q : ℚ} (h : Upper q) : (0 : ℝ) ≤ q :=
  (le_limsup_of_frequently_le (Frequently.of_forall quotient_nonneg)
    (isBoundedUnder_of ⟨1, quotient_le_one⟩)).trans h

/-- The trivial lower bound `0` is provable. -/
theorem lower_zero : Lower 0 := by
  unfold Lower
  push_cast
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop quotient_le_one)
    (Eventually.of_forall quotient_nonneg)

/-- The trivial upper bound `1` is provable. -/
theorem upper_one : Upper 1 := by
  unfold Upper
  push_cast
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop quotient_nonneg)
    (Eventually.of_forall quotient_le_one)

end Contestization.MinOverlap
