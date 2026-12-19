import Mathlib

namespace OMA.S_mo_142292

/-- MathOverflow 142292. The Fibonacci example motivates requiring an
exponential lower bound for an unbounded set of powers of one fixed matrix. -/
theorem main :
    ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (i j : Fin d) (b : ℝ),
      1 < b ∧ ∀ N : ℕ, ∃ n ≥ N,
        (A ^ n) i j ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧
          (p : ℤ) ∣ (A ^ n) i j ∧ b ^ n ≤ (p : ℝ) := by
  sorry

end OMA.S_mo_142292
