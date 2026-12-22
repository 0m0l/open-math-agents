import Mathlib

/-!
# Poincaré exactness for the plane double-form complex

Source: https://mathoverflow.net/questions/265852

The question asks how Poincaré's lemma extends to the displayed double-form complex
on the complex plane. Use smooth complex-valued coefficients on the whole plane
and the fixed coordinate `z = x + iy`, with the plane represented by `ℝ × ℝ`.

Write `P = ∂z²` and `Q = ∂z̄²`. The source sends a function to `(Pf, Qf)` and
a pair `(u, v)` to `Pv - Qu`. Use the invertible change of degree-one
coefficients `(u,v) ↦ (2(u+v), i(u-v))` and multiply the degree-two coefficient
by `-4i`, the determinant of this change. The differential is then given by
the two operators `A = ∂x² - ∂y²` and `B = ∂x∂y`.

The claim is that this complex is exact in degrees one and two on the plane.
In degree zero its kernel consists exactly of the functions
`a + bx + cy + d(x² + y²)`, with complex constants.
-/

namespace OMA.S_mo_265852

open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev Coeff := Plane → ℂ

noncomputable def dx (f : Coeff) : Coeff :=
  fun p => fderiv ℝ f p (1, 0)

noncomputable def dy (f : Coeff) : Coeff :=
  fun p => fderiv ℝ f p (0, 1)

noncomputable def A (f : Coeff) : Coeff := dx (dx f) - dy (dy f)

noncomputable def B (f : Coeff) : Coeff := dx (dy f)

noncomputable def degreeTwo (u v : Coeff) : Coeff := A v - B u

theorem main :
    (∀ u v : Coeff, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (degreeTwo u v = 0 ↔ ∃ f : Coeff, ContDiff ℝ ∞ f ∧ A f = u ∧ B f = v)) ∧
    (∀ w : Coeff, ContDiff ℝ ∞ w →
      ∃ u v : Coeff, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ degreeTwo u v = w) ∧
    (∀ f : Coeff, ContDiff ℝ ∞ f →
      (A f = 0 ∧ B f = 0 ↔ ∃ a b c d : ℂ, ∀ x y : ℝ,
        f (x, y) = a + b * x + c * y + d * ((x : ℂ)^2 + (y : ℂ)^2))) := by
  sorry

end OMA.S_mo_265852
