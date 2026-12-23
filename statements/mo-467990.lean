import Mathlib

/-!
# Growth of spheres in S^d is asymptotically Gaussian
Source: https://mathoverflow.net/questions/467990

The asker takes the round sphere `S^d` (base point p, geodesic spheres of radius r in [0, pi]) and
observes that the growth function `g(r)`, the volume of the sphere of radius r, which is proportional
to `sin(r)^(d-1)`, is well approximated by a Gaussian (shown numerically for d = 20).
The claim formalized here: as `d -> infinity`, the probability distribution on the radius r in [0, pi]
with density proportional to `sin(r)^(d-1)`, after the rescaling `x = sqrt d * (r - pi/2)`, converges
weakly to the standard normal law: for every bounded continuous test function h, the expectation of
`h(sqrt d * (r - pi/2))` converges to the expectation of `h` under the normal density `exp(-x^2/2)`
(normalized by its integral).
-/

open Real Filter Topology

namespace OMA.S_mo_467990

theorem main : ∀ h : ℝ → ℝ, Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
    Tendsto (fun d : ℕ =>
      (∫ r in (0:ℝ)..π, h (√(d:ℝ) * (r - π / 2)) * sin r ^ (d - 1)) /
        ∫ r in (0:ℝ)..π, sin r ^ (d - 1)) atTop
      (𝓝 ((∫ x : ℝ, h x * exp (-(x ^ 2 / 2))) / ∫ x : ℝ, exp (-(x ^ 2 / 2)))) := by
  sorry

end OMA.S_mo_467990
