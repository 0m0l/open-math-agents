import Mathlib

namespace OMA.S_mo_439102

/-- For a right circular cone with base radius `r > 0` and slant height `L > r`,
any two distinct points on the rim separated by central angle `θ ∈ (0, π]`
have a strictly shorter chord `2 * r * sin (θ / 2)` through the base disk
than the unfolded geodesic `2 * L * sin (r * θ / (2 * L))` on the lateral surface,
showing that the lateral surface is not geodetically convex in the cone. -/
theorem main :
    ∀ (r L θ : ℝ), 0 < r → r < L → 0 < θ → θ ≤ Real.pi →
      2 * r * Real.sin (θ / 2) < 2 * L * Real.sin (r * θ / (2 * L)) := by
  sorry

end OMA.S_mo_439102
