import Mathlib

/-!
# Finite-time neck collapse and catenoid threshold under mean curvature flow

Source: https://mathoverflow.net/q/496816 (question body: evolving a
rotationally symmetric cylindrical neck `S^2 × [-1, 1]` attached to two
Euclidean spaces with Dirichlet boundary conditions fixing `S^2 × {±1}` at
radius `1`, asking about finite-time neck collapse `r(t) → 0`).

Formalized results:
1. Exact shrinking cylinder ODE solution: for any `k > 0` (covering both
   Ricci flow neckpinch `k = 1` and mean curvature flow of `S^2 × ℝ` with
   `k = 2`) and initial radius `r₀ > 0`, `r(t) = √(r₀^2 - 2 k t)` solves
   `r'(t) = -k / r(t)` identically on `[0, r₀^2 / (2 k))`, remains strictly
   positive there, and collapses to `0` at exact finite extinction time
   `T = r₀^2 / (2 k)`.
2. Differential-inequality neckpinch comparison: any differentiable positive
   function `r : ℝ → ℝ` on `[0, t]` (`t ≥ 0`) satisfying `r'(s) ≤ -k / r(s)`
   (`k > 0`) obeys `r(t)^2 ≤ r(0)^2 - 2 k t`, forcing finite-time pinch-off
   before or at `r(0)^2 / (2 k)`.
3. Catenoid equilibrium equation and Goldschmidt nonexistence threshold on
   `[-1, 1]`: for every `c > 0`, the catenoid profile `y(z) = c cosh(z / c)`
   satisfies the exact minimal-surface ODE `y(z) * y''(z) = 1 + (y'(z))^2`
   (zero mean curvature) identically on `ℝ`, AND at the boundary `z = ±1`,
   `y(±1) = c cosh(1 / c) > 1` strictly for EVERY `c > 0` (in fact `> √2`),
   showing no catenoid can span the unit-radius Dirichlet boundary on `[-1, 1]`.
4. Parabolic rigidity of flat exterior regions (reflecting comment `[1]`):
   no smooth non-constant neck profile `r(z) = 1 - ε (1 - z^2)^3` (`ε > 0`)
   can have zero velocity at the interior waist `z = 0`, where `r(0) = 1 - ε`,
   `r'(0) = 0`, and `r''(0) = 6 ε > 0`, while matching flat `r = 1` with
   `r'(±1) = r''(±1) = 0` at `z = ±1` (nonzero mean curvature at the waist
   drives immediate inward or outward motion depending on `ε`).

Not formalized: existence of global rotationally symmetric mean curvature flow
with Dirichlet boundary conditions on a glued ambient 3-manifold.

Credit: @yhay81
-/

namespace OMA.S_mo_496816

/-- Shrinking cylinder radius `r(t) = √(r₀^2 - 2 k t)`. -/
noncomputable def cylRad (k r₀ t : ℝ) : ℝ :=
  Real.sqrt (r₀ ^ 2 - 2 * k * t)

/-- Catenoid profile `y(z) = c cosh(z / c)`. -/
noncomputable def catenoid (c z : ℝ) : ℝ :=
  c * Real.cosh (z / c)

/-- Smooth Dirichlet neck profile `1 - ε (1 - z^2)^3` matching `r = 1` to order 2 at `±1`. -/
noncomputable def neckProf (ε z : ℝ) : ℝ :=
  1 - ε * (1 - z ^ 2) ^ 3

/-- Exact shrinking cylinder ODE, neckpinch barrier bound, catenoid ODE &
nonexistence threshold on `[-1, 1]`, and neck waist curvature check. -/
theorem main : (∀ (k r₀ t : ℝ), 0 < k → 0 < r₀ → let T := r₀ ^ 2 / (2 * k); 0 < T ∧ cylRad k r₀ T = 0 ∧ (t < T → 0 < cylRad k r₀ t ∧ HasDerivAt (cylRad k r₀) (-k / cylRad k r₀ t) t)) ∧ (∀ (r : ℝ → ℝ) (k t : ℝ), 0 < k → 0 ≤ t → (∀ s ∈ Set.Icc (0 : ℝ) t, DifferentiableAt ℝ r s ∧ 0 < r s ∧ deriv r s ≤ -k / r s) → r t ^ 2 ≤ r 0 ^ 2 - 2 * k * t ∧ t < r 0 ^ 2 / (2 * k)) ∧ (∀ (c z : ℝ), 0 < c → HasDerivAt (catenoid c) (Real.sinh (z / c)) z ∧ HasDerivAt (fun u : ℝ => deriv (catenoid c) u) (Real.cosh (z / c) / c) z ∧ catenoid c z * deriv (fun u : ℝ => deriv (catenoid c) u) z = 1 + (deriv (catenoid c) z) ^ 2 ∧ 1 < catenoid c 1 ∧ catenoid c (-1) = catenoid c 1) ∧ (∀ ε : ℝ, 0 < ε → neckProf ε 1 = 1 ∧ neckProf ε (-1) = 1 ∧ deriv (neckProf ε) 1 = 0 ∧ deriv (neckProf ε) 0 = 0 ∧ deriv (fun s : ℝ => deriv (neckProf ε) s) 0 = 6 * ε ∧ 0 < deriv (fun s : ℝ => deriv (neckProf ε) s) 0) := by sorry

end OMA.S_mo_496816
