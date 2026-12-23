import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @realTaki

/-! Split the girth-(k−2) complement at the exact next boundary, for k≥8. -/

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- In this branch k≥8 and the inherited short-cycle witness together with
the new lower girth bound give girth exactly k−3. -/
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
    8 ≤ k →
    ¬ (∃ r : ℕ, r+1 < k-3 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

/-- Keep the lower-k cases and strictly smaller directed girth as the open complement. -/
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
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) → HasDirectedPathOfLength G (2*k)

theorem main : H1 → H2 → OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro band remaining V _ _ G _ k oriented nonTournament degree hk upper low
  classical
  by_cases short : (∃ r : ℕ, r+1 < k-3 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))
  · exact remaining V G k oriented nonTournament degree hk upper low (Or.inr short)
  · by_cases big : 8 ≤ k
    · exact band V G k oriented nonTournament degree hk upper low big short
    · exact remaining V G k oriented nonTournament degree hk upper low (Or.inl (by omega))

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
