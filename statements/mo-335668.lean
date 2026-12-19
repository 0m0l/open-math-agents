import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The hyperboloid model: the induced metric in polar coordinates

Source: https://mathoverflow.net/questions/335668 (question "Embed the hyperbolic plane into
Euclidean spaces"), the only answer (written as too long for a comment), replying to the
asker's comment asking how the hyperbolic plane sits in `ℝ³` with the Minkowski metric.

The answer takes Minkowski coordinates `(t, x, y)` with `ds² = -dt² + dx² + dy²` and the surface
`t > 0`, `t² = L² + x² + y²`. In polar coordinates `x = r cos φ`, `y = r sin φ` the surface is
`t = √(L² + r²)`, and the answer computes that the restriction of the Minkowski metric is
`(1 / (1 + r²/L²)) dr² + r² dφ²`, a Riemannian (positive definite) metric for `r > 0`.

Conventions matched to Mathlib:
* the polar chart is `chart L (r, φ) = (√(L² + r²), r cos φ, r sin φ) : ℝ × ℝ × ℝ`, with the
  order of coordinates `(t, x, y)`;
* the pullback of the Minkowski form to a tangent vector `(dr, dφ)` at `(r, φ)` is
  `minkowski (fderiv ℝ (chart L) (r, φ) (dr, dφ))`, with `minkowski (t, x, y) = -t² + x² + y²`.

Stated: for every `L > 0`, (1) every point of the chart has `t > 0` and `t² = L² + x² + y²`;
(2) at every `(r, φ)` the pulled back form equals `dr² / (1 + r²/L²) + r² dφ²`; (3) it is
positive for `r > 0` and `(dr, dφ) ≠ 0`.

Credit: @yhay81

Not stated: the answer's remark that the induced geometry is the hyperbolic plane (constant
curvature, symmetry group `SO(2,1)`), and the question's own problems (smooth embedding in `ℝ⁵`,
immersion in `ℝ⁴`), which the comments describe as open.
-/

namespace OMA.S_mo_335668

/-- The polar chart `(r, φ) ↦ (t, x, y) = (√(L² + r²), r cos φ, r sin φ)` of the upper sheet. -/
noncomputable def chart (L : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (L ^ 2 + q.1 ^ 2), q.1 * Real.cos q.2, q.1 * Real.sin q.2)

/-- The Minkowski quadratic form `-t² + x² + y²` on `ℝ³ = ℝ × ℝ × ℝ`. -/
def minkowski (v : ℝ × ℝ × ℝ) : ℝ :=
  -v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

theorem main :
    ∀ L : ℝ, 0 < L →
      (∀ q : ℝ × ℝ, 0 < (chart L q).1 ∧
        (chart L q).1 ^ 2 = L ^ 2 + (chart L q).2.1 ^ 2 + (chart L q).2.2 ^ 2) ∧
      (∀ r φ dr dφ : ℝ,
        minkowski (fderiv ℝ (chart L) (r, φ) (dr, dφ)) =
          dr ^ 2 / (1 + r ^ 2 / L ^ 2) + r ^ 2 * dφ ^ 2) ∧
      (∀ r φ dr dφ : ℝ, 0 < r → (dr, dφ) ≠ (0, 0) →
        0 < minkowski (fderiv ℝ (chart L) (r, φ) (dr, dφ))) := by
  sorry

end OMA.S_mo_335668
