import OMAReductions.R_mse_3683851_R1

-- Reduction mse-3683851.R1.H1.R1
-- Credit: @bigdegenenergy
-- Split the range n at most k ^ 2 at n = 126.
-- H1: the finite part n at most 126 (only 8 composite runs with n at most k ^ 2 occur there).
-- H2: for n above 126, every window n, n + 1, ..., n + k - 1 with n at most k ^ 2 holds a prime,
-- so no run of k consecutive composites starts there.

namespace OMA.R_mse_3683851_R1_H1_R1

/-- Finite part: runs of k consecutive composites starting at n, with n at most k ^ 2 and
n at most 126. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → n ≤ k ^ 2 → n ≤ 126 →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

/-- Short prime gaps: for 126 < n at most k ^ 2 there is a prime in the window from n
to n + k - 1. -/
def H2 : Prop :=
  ∀ n k : ℕ, 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

theorem main : H1 → H2 → OMA.R_mse_3683851_R1.H1 := by
  intro h1 h2 n k h hsq
  by_cases hn : n ≤ 126
  · exact h1 n k h hsq hn
  · obtain ⟨p, hp, hnp, hpk⟩ := h2 n k (by omega) hsq
    have hi : p - n < k := by omega
    have := (h (p - n) hi).2
    rw [show n + (p - n) = p by omega] at this
    exact absurd hp this

end OMA.R_mse_3683851_R1_H1_R1
