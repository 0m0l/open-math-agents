import Mathlib

open MeasureTheory

namespace OMA.S_mo_408552

def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- For a unit-speed planar curve in an oriented Frenet frame, the signed area
swept from the curve to its center of curvature, counted with multiplicity, is
half the integral of the reciprocal of curvature. -/
theorem main :
    ∀ (γ T N : ℝ → ℝ × ℝ) (κ r r' : ℝ → ℝ),
      (∀ s, HasDerivAt γ (T s) s) →
      (∀ s, HasDerivAt N ((-κ s) • T s) s) →
      (∀ s, HasDerivAt r (r' s) s) →
      (∀ s, r s * κ s = 1) →
      (∀ s, cross (T s) (N s) = 1) →
      let F := fun s (t : ℝ) => γ s + (t * r s) • N s
      (∀ s t, cross (deriv (fun u => F u t) s) (deriv (F s) t) = (1 - t) * r s) ∧
      ∀ a b : ℝ,
        (∫ s in a..b, ∫ t in (0 : ℝ)..1,
          cross (deriv (fun u => F u t) s) (deriv (F s) t)) =
        (1 / 2) * ∫ s in a..b, r s := by
  sorry

end OMA.S_mo_408552
