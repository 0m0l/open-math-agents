import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1

-- Credit: @realTaki

/-! Strengthen the girth split: the only remaining case has a directed cycle of at most k−2 arcs. -/

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- At directed girth at least k−1, the exact bound 2k follows. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    ¬ (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

/-- The branch with a cycle of at most k−2 arcs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

theorem main : H1 → H2 → OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1.H2 := by
  intro high low V _ _ G _ k oriented nonTournament degree hk _short
  classical
  by_cases h : (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))
  · exact low V G k oriented nonTournament degree hk h
  · exact high V G k oriented degree hk h

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1
