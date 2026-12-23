import Mathlib

/-!
# The three collinear Lagrange points of the restricted three-body problem

Source: https://mathoverflow.net/questions/250747, question body: in a frame rotating with the
two-body system there are points where a test particle stays fixed (the Lagrange points), and
"it's not difficult to convince oneself (correctly!) that there are five of them". The only
comment on the question adds that three of them are collinear with the two masses (these come
from the quintic) and the other two are at the equilateral-triangle positions.
Credit: @yhay81

The collinear part of that count is stated here, in the standard normalisation of the circular
restricted three-body problem: total mass `1`, separation `1`, gravitational constant `1`,
angular velocity `1`, masses `1 - μ` at `x = -μ` and `μ` at `x = 1 - μ` with `0 < μ < 1`. On the
line `y = 0` through the two masses, a point `x` (not at a mass) is an equilibrium of the
rotating frame exactly when the `x`-component of the gradient of the effective potential
`(x^2 + y^2)/2 + (1 - μ)/r₁ + μ/r₂` vanishes, that is when
`x - (1 - μ)(x + μ)/|x + μ|^3 - μ(x - 1 + μ)/|x - 1 + μ|^3 = 0`
(the `y`-component vanishes automatically on that line). The statement says that this equation
has exactly three real solutions `x ∉ {-μ, 1 - μ}` (`Set.ncard = 3`): the points L1, L2, L3.

Not stated here: the two equilateral points L4, L5, the full planar count of five, and the
question itself (a connection between Lagrange points and the icosahedron).
-/

namespace OMA.S_mo_250747

/-- The `x`-component of the gradient of the effective potential on the line through the
masses `1 - μ` at `-μ` and `μ` at `1 - μ`. -/
noncomputable def force (μ x : ℝ) : ℝ :=
  x - (1 - μ) * (x + μ) / |x + μ| ^ 3 - μ * (x - (1 - μ)) / |x - (1 - μ)| ^ 3

/-- For every mass ratio `0 < μ < 1` there are exactly three collinear equilibrium points. -/
theorem main : ∀ μ : ℝ, 0 < μ → μ < 1 →
    {x : ℝ | x ≠ -μ ∧ x ≠ 1 - μ ∧ force μ x = 0}.ncard = 3 := by
  sorry

end OMA.S_mo_250747
