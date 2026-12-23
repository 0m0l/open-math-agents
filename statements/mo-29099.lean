import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Central curvature versus boundary holonomy, MO 29099

The requirement that the bundle on the **closed** surface be trivial
prevents the proposed identification. Take g = n = k = 1 and the square
flat complex torus with area one. In a global unitary frame write a
connection as i(-g dx + f dy), so its curvature divided by i has density
∂₁f + ∂₂g. On the universal cover the coefficients are smooth periodic
real functions. We compare existence already before quotienting by gauge:
taking orbits preserves emptiness and nonemptiness.

For the punctured torus remove the open disc of radius 1/4 about
(1/2,1/2). We exhibit a flat connection which extends over this disc,
a stronger existence assertion. The circle is parametrized clockwise,
so the exponent in parallel transport is minus i times the real period.
-/

open Real
open scoped ContDiff

namespace OMA.S_mo_29099

def Coefficient (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ x y : ℝ, f (x + 1, y) = f (x, y)) ∧
    (∀ x y : ℝ, f (x, y + 1) = f (x, y))

def HasCurvature (f g : ℝ × ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ p : ℝ × ℝ, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = c

noncomputable def boundary (t : ℝ) : ℝ × ℝ :=
  (1/2 + cos t / 4, 1/2 - sin t / 4)

noncomputable def holonomy (f g : ℝ × ℝ → ℝ) : ℂ :=
  Complex.exp (-(↑(∫ t in (0:ℝ)..2*π,
    (-g (boundary t)) * (-sin t / 4) + f (boundary t) * (-cos t / 4)) : ℂ) * Complex.I)

theorem main :
    (¬ ∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g (-(2*π))) ∧
    (∃ f g : ℝ × ℝ → ℝ, Coefficient f ∧ Coefficient g ∧ HasCurvature f g 0 ∧
      holonomy f g = Complex.exp (-(2 * (π : ℂ)) * Complex.I)) := by
  sorry

end OMA.S_mo_29099
