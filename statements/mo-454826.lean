import Mathlib

/-!
# Fractional Brownian motion covariance with a twist
Source: https://mathoverflow.net/questions/454826
For H in (0,1) and a real D, the asker considers
r(t,s) = (t^(2H) + s^(2H) - |t-s|^(2H))/2 + D t^H s^H on t,s >= 0, and asks whether r can be
positive definite for some D in (-1,0).
Claim: no. If r is positive definite (every finite quadratic form sum c_i c_j r(t_i,t_j) with
t_i >= 0 is nonnegative) then D >= 0. Together with the easy converse noted by the asker this
shows r is positive definite exactly when D >= 0.
-/

namespace OMA.S_mo_454826

theorem main : ∀ (H : ℝ), 0 < H → H < 1 → ∀ (D : ℝ),
    (∀ (n : ℕ) (t c : Fin n → ℝ), (∀ i, 0 ≤ t i) →
      0 ≤ ∑ i, ∑ j, c i * c j *
        ((1 / 2) * ((t i) ^ (2 * H) + (t j) ^ (2 * H) - |t i - t j| ^ (2 * H))
          + D * (t i) ^ H * (t j) ^ H)) →
    0 ≤ D := by
  sorry

end OMA.S_mo_454826
