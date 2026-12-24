import Mathlib

/-!
# On extension of mean curvature flow from the surface to the whole inside body
Source: https://mathoverflow.net/questions/486723

Counterexample: the closed unit disk in the Euclidean plane (identified with ℂ).
Its curve shortening flow takes a unit vector z to r z at time (1-r²)/2,
for every 0 < r ≤ 1. At that point the outward normal is z and curvature
is 1/r. No smooth autonomous generator on the disk can even realize these
required boundary velocities, hence it cannot generate an extending flow.
-/

namespace OMA.S_mo_486723

theorem main : ¬ ∃ η : ℂ → ℂ,
    ContDiffOn ℝ ⊤ η (Metric.closedBall 0 1) ∧
    ∀ r : ℝ, 0 < r → r < 1 → ∀ z : ℂ, ‖z‖ = 1 →
      η ((r : ℂ) * z) = -(z / (r : ℂ)) := by
  sorry

end OMA.S_mo_486723
