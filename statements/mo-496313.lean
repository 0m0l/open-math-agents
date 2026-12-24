import Mathlib

/-!
Source: https://mathoverflow.net/questions/496313
Credit: @Kay0k1

Curve case conditional on the curvature mass formula and Riemann-Roch lower bound. Positive mass on one patch forces a uniform linear section bound for every tensor power at least twice the genus. No analytic construction of the current.
-/

namespace OMA.S_mo_496313

theorem main :
  ∀ (d g : ℕ) (s : ℕ → ℕ) (patch rest : ℝ),
    0 < patch → 0 ≤ rest → (d : ℝ) = patch + rest →
    (∀ m, m*d + 1 ≤ s m + g) → ∀ m, 2*g ≤ m → m + 2 ≤ 2*s m := by
  sorry

end OMA.S_mo_496313
