import Mathlib

/-!
# A389507: Goldbach representations with both primes above a cutoff

Source: https://oeis.org/A389507
Credit: @retiredrats

The conjecture used for the estimates in the entry asks for representations
by two primes greater than q once the even integer exceeds 2q + o(q).
We express the sublinear allowance as a uniform eventual bound for every
positive relative allowance.
-/

namespace OMA.S_oeis_a389507

theorem main : ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      ∀ n : ℕ, Even n → (2 + ε) * (q : ℝ) < (n : ℝ) →
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ q < p ∧ q < r ∧ n = p + r := by
  sorry

end OMA.S_oeis_a389507
