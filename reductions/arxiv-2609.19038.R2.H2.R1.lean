import OMAReductions.R_arxiv_2609_19038_R2

/-!
The cover criterion at a single palette size suffices for arbitrarily
many initial labels. The small cases use short words whose ordered
pairs occur in at most one word of the family.
-/

namespace OMA.R_arxiv_2609_19038_R2_H2_R1

/-- Add private symbols for all extra labels. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → 2*n+1 ≤ k →
    (∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False) →
    ∃ (N : ℕ) (W : Fin (k+1) → ℕ → Fin k), 0 < N ∧
    ∀ (a : Fin (k+1)) (b : Fin n → Fin (k+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

/-- The one and two generator cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 2 →
    ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

/-- Only the first palette reduction is needed in each higher degree. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2609_19038_R2.H2 := by
  intro pad small large n k hn hk
  apply pad n k hn hk
  by_cases h : n ≤ 2
  · exact small n hn h
  · exact large n (by omega)

end OMA.R_arxiv_2609_19038_R2_H2_R1
