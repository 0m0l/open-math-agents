import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1

-- Credit: @realTaki

/-! Split the prior short-cycle leaf into the exact girth-k−2 boundary and its complement. -/

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Inside the parent branch, these hypotheses say that the directed girth is exactly k−2
and k is at least six. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → 6 ≤ k →
    ¬ (∃ r : ℕ, r+1 < k-2 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) → HasDirectedPathOfLength G (2*k)

/-- The remaining cases are k = 5, or a directed cycle with fewer than k−2 arcs.
The parent short-cycle hypothesis excludes k ≤ 4 in an oriented graph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k →
    (∃ r : ℕ, r+1 < k-1 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0)) →
    (k = 5 ∨ (∃ r : ℕ, r+1 < k-2 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))) → HasDirectedPathOfLength G (2*k)

theorem main : H1 → H2 → OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro boundary remaining V _ _ G _ k oriented nonTournament degree hk short
  classical
  by_cases h : (∃ r : ℕ, r+1 < k-2 ∧ ∃ q : ℕ → V,
      (∀ i j, i ≤ r → j ≤ r → q i = q j → i = j) ∧
      (∀ i, i < r → G.Adj (q i) (q (i+1))) ∧ G.Adj (q r) (q 0))
  · exact remaining V G k oriented nonTournament degree hk short (Or.inr h)
  · by_cases big : 6 ≤ k
    · exact boundary V G k oriented nonTournament degree hk short big h
    · have kFive : k = 5 := by
        obtain ⟨r,hr,q,path,arcs,close⟩ := short
        have hrLow : 2 ≤ r := by
          by_contra! tiny
          rcases (show r = 0 ∨ r = 1 by omega) with h₀ | h₁
          · subst r
            exact oriented _ _ close close
          · subst r
            exact oriented _ _ (arcs 0 (by omega)) close
        omega
      exact remaining V G k oriented nonTournament degree hk short (Or.inl kFive)

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H2_R1_H2_R1_H2_R1
