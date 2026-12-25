import Mathlib

/-!
Source: https://mathoverflow.net/questions/183101
Credit: @Kay0k1

Spherical symmetry in hypersurface dimension n: normalized higher Hawking mass r^(n-1)/2 times the mean-curvature deficit recovers the Schwarzschild mass parameter for the specified radial lapse. No general monotonicity theorem.
-/

namespace OMA.S_mo_183101

theorem main :
  ∀ (n : ℕ) (r ω m v : ℝ), 2 ≤ n → 0 < r → 0 < ω →
    v^2 = 1 - 2*m/r^(n-1) →
    let A := ω*r^n
    let H := (n : ℝ)*v/r
    r^(n-1)/2 * (1 - r^2*(A*H^2)/((n : ℝ)^2*A)) = m := by
  sorry

end OMA.S_mo_183101
