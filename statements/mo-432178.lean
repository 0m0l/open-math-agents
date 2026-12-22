import Mathlib

/-!
# Large-r asymptotics of the coupled vortex-type system (f, h)
Source: https://mathoverflow.net/questions/432178

The asker studies the system
  -h'' - h'/r + lc h (f^2 - 1) + 4 lh h^3 = 0,
  -f'' - f'/r + f/r^2 + f (-lf + 2 lc h^2) + lf f^3 = 0
with positive constants lh, lf, lc, and asks for the first two terms of the large-r expansion.
The asker's ansatz is f = 1 - C/r^2 + O(r^-4) and h ~ K/r with K nonzero (expansions that may be
differentiated twice).  The claim: any solution of the system (for large r) with such an expansion
forces lc^2 < 2 lh lf and determines the constants
  K^2 = (lf + lc) / (2 (2 lh lf - lc^2)),   C = (2 lh + lc) / (2 (2 lh lf - lc^2)).
In particular the ansatz h ~ K/r is impossible when lc^2 >= 2 lh lf, which confirms the asker's
suspicion that h has no power expansion for large coupling.
-/

namespace OMA.S_mo_432178

open Filter Topology

theorem main : ∀ (lh lf lc : ℝ), 0 < lh → 0 < lf → 0 < lc →
    ∀ (f h : ℝ → ℝ) (C K : ℝ), K ≠ 0 →
    (∀ᶠ r : ℝ in atTop,
      -deriv (deriv h) r - deriv h r / r + lc * h r * (f r ^ 2 - 1) + 4 * lh * h r ^ 3 = 0) →
    (∀ᶠ r : ℝ in atTop,
      -deriv (deriv f) r - deriv f r / r + f r / r ^ 2
        + f r * (-lf + 2 * lc * h r ^ 2) + lf * f r ^ 3 = 0) →
    Tendsto (fun r : ℝ => r * h r) atTop (𝓝 K) →
    Tendsto (fun r : ℝ => r ^ 2 * deriv h r) atTop (𝓝 (-K)) →
    Tendsto (fun r : ℝ => r ^ 3 * deriv (deriv h) r) atTop (𝓝 (2 * K)) →
    Tendsto (fun r : ℝ => r ^ 2 * (f r - 1)) atTop (𝓝 (-C)) →
    Tendsto (fun r : ℝ => r ^ 3 * deriv f r) atTop (𝓝 (2 * C)) →
    Tendsto (fun r : ℝ => r ^ 4 * deriv (deriv f) r) atTop (𝓝 (-6 * C)) →
    lc ^ 2 < 2 * lh * lf ∧
      K ^ 2 = (lf + lc) / (2 * (2 * lh * lf - lc ^ 2)) ∧
      C = (2 * lh + lc) / (2 * (2 * lh * lf - lc ^ 2)) := by
  sorry

end OMA.S_mo_432178
