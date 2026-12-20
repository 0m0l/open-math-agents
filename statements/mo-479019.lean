import Mathlib

/-!
# Eisenstein series E4 as a polynomial in the Jacobi theta functions
Source: https://mathoverflow.net/questions/479019
The asker wants a proof of the identity (Borwein, Pi and the AGM, 3.2.17)
`(2K/pi)^4 (1 - k^2 + k^4) = 1 + 240 * sum n^3 q^(2n) / (1 - q^(2n))`, where `q` is the nome.
By the classical identities `2K/pi = theta_3(q)^2` and `k^2 = theta_2(q)^4 / theta_3(q)^4`
(Jacobi), the left side is `theta_3^8 * (1 - k^2 + k^4)`. This file states the identity in terms of
the three Jacobi theta series for every nome `0 < q < 1`:
`theta_3(q) = sum q^(n^2)`, `theta_2(q) = sum q^((n+1/2)^2)`, `k^2 = theta_2^4 / theta_3^4`.
-/

namespace OMA.S_mo_479019

/-- `theta_3(q) = sum_{n in Z} q^(n^2)`. -/
noncomputable def theta3 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (n ^ 2)

/-- `theta_2(q) = sum_{n in Z} q^((n+1/2)^2)`. -/
noncomputable def theta2 (q : ℝ) : ℝ := ∑' n : ℤ, q ^ (((n : ℝ) + 1 / 2) ^ 2)

/-- The squared modulus `k^2 = theta_2^4 / theta_3^4`. -/
noncomputable def kSq (q : ℝ) : ℝ := theta2 q ^ 4 / theta3 q ^ 4

theorem main : ∀ q : ℝ, 0 < q → q < 1 →
    theta3 q ^ 8 * (1 - kSq q + kSq q ^ 2) =
      1 + 240 * ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) := by
  sorry

end OMA.S_mo_479019
