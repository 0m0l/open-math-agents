import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# A girth window for Thomassé's conjecture

The previous steps of this branch settle the directed girth bands `k−1`, `k−2` and `k−3` one at
a time. Here the remaining leaf is split by a single window of width about `√k`.

* `H1`: no directed cycle has `r+1` arcs with `r + ⌊√(k−2)⌋ < k`, that is, the directed girth is
  at least `k + 1 − ⌊√(k−2)⌋`. This case is a theorem: with `j = ⌊√(k−2)⌋ − 1`, so that
  `(j+1)^2 + 2 ≤ k`, an oriented graph of minimum outdegree `k` and directed girth at least `k−j`
  has a directed path of length `2k`. The argument is the maximum-break longest-path method of the
  band steps with every constant replaced by `j`: a shortest cycle in a `k`-vertex set of girth at
  least `k−j` leaves at most `j` outside vertices, and since `k−j > j(j+1)` one of them receives
  more than `j+1` arcs from the cycle, which forces a vertex of outdegree at most one; this pins a
  directed cycle of length exactly `2k−1`, whose at most `2j+1` exit vertices cannot absorb the
  long chords counted at the other vertices.
* `H2`: the complementary case, a directed cycle with `r+1` arcs and `r + ⌊√(k−2)⌋ < k`.

In this branch the window reaches beyond the `k−3` band once `k ≥ 27`.
-/

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Inside the parent leaf: no directed cycle with `r+1` arcs and `r + ⌊√(k−2)⌋ < k`, i.e.
directed girth at least `k + 1 − ⌊√(k−2)⌋`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    (k = 5 ∨ (∃ r : ℕ, r+1 < k-2 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) →
    (k ≤ 7 ∨ (∃ r : ℕ, r+1 < k-3 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) →
    ¬ (∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    HasDirectedPathOfLength G (2*k)

/-- The complement: a directed cycle with `r+1` arcs and `r + ⌊√(k−2)⌋ < k`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    (k = 5 ∨ (∃ r : ℕ, r+1 < k-2 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) →
    (k ≤ 7 ∨ (∃ r : ℕ, r+1 < k-3 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) →
    (∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    HasDirectedPathOfLength G (2*k)

theorem main : H1 → H2 →
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro window rest V _ _ G _ k oriented nonTournament degree hk upper low lower
  by_cases short : ∃ r : ℕ, r + Nat.sqrt (k-2) < k ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)
  · exact rest V G k oriented nonTournament degree hk upper low lower short
  · exact window V G k oriented nonTournament degree hk upper low lower short

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
