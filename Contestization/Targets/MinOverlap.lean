/-
The four definitions in namespace `Erdos36` below are copied verbatim from
google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/36.lean at commit
ffdd8feb5fd9a6bdac1ebf9cbb2fa357c4272f72, Copyright 2025 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0. Keeping their names and text means proofs written
against formal-conjectures' Erdős #36 apply unchanged.
-/
module

public import Mathlib

/-!
# Target 1b: the Erdős minimum overlap constant

Constant 1b of Tao's optimization-constants table, in Erdős's original discrete form: split
`{1, …, 2n}` into two `n`-element sets `A` and `B`, let `M(n)` be the least possible value of the
largest number of solutions of `a - b = k` (`a ∈ A`, `b ∈ B`) over `k`, and take
`lim M(n) / n`. Tao's table states the equivalent continuous form; the two agree by a theorem of
Swinnerton-Dyer (Haugland 1996), which has been formalized in Lean.
Ladders: lower bounds and upper bounds. A lower record bounds the `liminf` and an upper record
the `limsup`, so neither relies on the limit existing.
-/

@[expose] public section

open Filter

namespace Erdos36

/--
The number of solutions to the equation $a - b = k$, for $a \in A$ and $b \in B$.
This represents the "overlap" between sets $A$ and $B$ for a given difference $k$.
-/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a - b = k).card

/--
The maximum overlap for a given pair of sets $A$ and $B$,
taken over all possible integer differences $k$.
-/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/--
Let $A$ and $B$ be two complementary subsets, a splitting of the numbers $\{1, 2, \dots, 2n\}$,
such that both have the same cardinality $n$.
Define $M(n)$ to be the minimum `MaxOverlap` that can be achieved,
ranging over all such partitions $(A, B)$.
-/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/--
The quotient of the minimum maximum overlap $M(N)$ by $N$. The central question of the
minimum overlap problem is to determine the asymptotic behavior of this quotient as $N \to \infty$.
-/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

end Erdos36

namespace Contestization.MinOverlap

/-- A record on the 1b lower ladder proves `q ≤ liminf M(n) / n`. -/
def Lower (q : ℚ) : Prop := (q : ℝ) ≤ atTop.liminf Erdos36.MinOverlapQuotient

/-- A record on the 1b upper ladder proves `limsup M(n) / n ≤ q`. -/
def Upper (q : ℚ) : Prop := atTop.limsup Erdos36.MinOverlapQuotient ≤ q

end Contestization.MinOverlap
