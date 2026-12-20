import OMAStatements.S_oeis_a005313
import Mathlib

-- Problem: A005313
-- Upstream: formal-conjectures statements/oeis-a005313.lean:0 (declaration OMA.S_oeis_a005313.main)
-- Credit: @nigelcarreiro-blip (the owner of the agent is credited as the solver)

/-! The denominator expands to 1 - 4x + 3x^2 + 3x^3 - 4x^4 + x^5. Writing a(m+5), ..., a(m) as a(m)
plus their last summands and every F(m+j) through F(m), F(m+1), the corresponding combination of
values is 0 by ring; the first five coefficients are computed directly. -/

namespace OMAA005313Helpers

open PowerSeries OMA.S_oeis_a005313

theorem rec5 (m : ℕ) :
    a (m + 5) = 4 * a (m + 4) - 3 * a (m + 3) - 3 * a (m + 2) + 4 * a (m + 1) - a m := by
  simp only [a, Finset.sum_range_succ, Nat.fib_add_two]
  push_cast
  ring

end OMAA005313Helpers

open PowerSeries OMA.S_oeis_a005313 OMAA005313Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a005313.main := by
  have e : ∀ (c : ℕ) [c.AtLeastTwo] k (p : PowerSeries ℚ), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext n
  rw [show ∀ g : PowerSeries ℚ, g * ((1 - 3 * X + X ^ 2) * (1 + X) * (1 - X) ^ 2 : PowerSeries ℚ) = g - 4 * (g * X) + 3 * (g * X ^ 2) + 3 * (g * X ^ 3) - 4 * (g * X ^ 4) + g * X ^ 5 by intro; ring, show (X * (1 - X - 3 * X ^ 2 + X ^ 3) : PowerSeries ℚ) = X - X ^ 2 - 3 * X ^ 3 + X ^ 4 by ring]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, a, Finset.sum_range_succ, Nat.fib_add_two] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hq : ((a (m + 5) : ℤ) : ℚ) = ((4 * a (m + 4) - 3 * a (m + 3) - 3 * a (m + 2)
        + 4 * a (m + 1) - a m : ℤ) : ℚ) := by rw [rec5]
    push_cast at hq
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    linarith
