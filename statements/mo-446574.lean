import Mathlib

namespace OMA.S_mo_446574

/-- MathOverflow 446574. A polynomial upper bound for the progression
threshold in cyclic groups at density `1 - 10 / k`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, 10 < K ∧ ∀ k : ℕ, K ≤ k →
        ∀ N : ℕ, (k : ℝ) ^ (C + ε) < (N : ℝ) →
          ∀ A : Finset (ZMod N), (1 - 10 / (k : ℝ)) * (N : ℝ) < (A.card : ℝ) →
            ∃ x d : ZMod N, d ≠ 0 ∧ ∀ j : ℕ, j < k → x + (j : ZMod N) * d ∈ A := by
  sorry

end OMA.S_mo_446574
