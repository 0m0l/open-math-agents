import Mathlib

/-!
# Can an ellipse roll down a tilted sine curve without jumping?
Source: https://mathoverflow.net/questions/468544

For which downhill tilts can the specified solid ellipse roll along the tilted sine
track indefinitely without detaching? There are none, so there is no comparison of
fastest tilts among such motions.

In track coordinates the designated focus is the axle at height `a`. The functions `vx`
and `vy` give the direction from that focus to the center as a function of the
contact abscissa. The center's velocity per unit speed of the contact abscissa is
`cx'`, `cy'`, and `cx''`, `cy''` are their spatial derivatives. The angular
velocity per unit speed of the abscissa is `-1 / gap x` by rolling without slipping.
The coefficients in `kineticFactor` include the uniform solid ellipse's moment
of inertia per unit mass, `3/16`. The two motion conditions are conservation of
energy and nonnegative normal reaction, with squared speed `u` as a function of
abscissa. They are necessary even if the available friction is arbitrarily large.
Positive `sin θ` means that gravity points downhill along the direction of travel.
The comments sketch an energy-growth argument but do not compute the normal
reaction at the crests.
-/

namespace OMA.S_mo_468544

noncomputable def a : ℝ := Real.sqrt 2 / 2

noncomputable def c : ℝ := 1 / 2

noncomputable def gap (x : ℝ) : ℝ := a - c * Real.sin (2 * x)

noncomputable def grade (x : ℝ) : ℝ := Real.cos (2 * x)

noncomputable def vx (x : ℝ) : ℝ := -c * grade x / gap x

noncomputable def vy (x : ℝ) : ℝ := (a * Real.sin (2 * x) - c) / gap x

noncomputable def cx (x : ℝ) : ℝ := x + c * vx x

noncomputable def cy (x : ℝ) : ℝ := a + c * vy x

noncomputable def cx' (x : ℝ) : ℝ := 1 + c * vy x / gap x

noncomputable def cy' (x : ℝ) : ℝ := -c * vx x / gap x

noncomputable def cx'' (x : ℝ) : ℝ := c * (-vx x + vy x * grade x) / gap x ^ 2

noncomputable def cy'' (x : ℝ) : ℝ := -c * (vy x + vx x * grade x) / gap x ^ 2

noncomputable def kineticFactor (x : ℝ) : ℝ :=
  cx' x ^ 2 + cy' x ^ 2 + (3 / 16 : ℝ) / gap x ^ 2

noncomputable def potential (g θ x : ℝ) : ℝ :=
  g * (cy x * Real.cos θ - cx x * Real.sin θ)

noncomputable def normalReaction (g θ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  cy'' x * u x + cy' x * (deriv u x / 2) -
    grade x * (cx'' x * u x + cx' x * (deriv u x / 2)) +
    g * (Real.cos θ + grade x * Real.sin θ)

theorem main :
    ∀ g θ : ℝ, 0 < g → 0 < Real.sin θ →
      ¬ ∃ (x₀ E : ℝ) (u : ℝ → ℝ),
        ∀ x > x₀, 0 ≤ u x ∧ DifferentiableAt ℝ u x ∧
          u x / 2 * kineticFactor x + potential g θ x = E ∧
          0 ≤ normalReaction g θ u x := by
  sorry

end OMA.S_mo_468544
