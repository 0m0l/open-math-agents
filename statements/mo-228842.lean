import Mathlib

/-!
# Flows associated with Killing fields

Source: https://mathoverflow.net/questions/228842

A geodesic in a Riemannian manifold contains two isotropically conjugate points:
a nonzero Jacobi field along it vanishes at both points and is the restriction
of a Killing field. The question asks for the Gaussian curvature of the surface
swept out by the associated flow and its relation to ambient sectional curvature.

We answer at every regular point of the parametrized sweep. Use unit-speed
parameter `s` on the geodesic and flow parameter `t`. The squared length `w(s)`
of the Killing field is independent of `t`. Its inner product with the
geodesic velocity is constant along the geodesic by the Killing equation and
vanishes at a conjugate point. Thus the induced metric is `ds² + w(s) dt²`.
At a regular point `w(s) > 0`. This formulation concerns local immersed
branches, including when the image has self-intersections.

Extend these two coordinates by an orthonormal frame of the normal bundle on
the patch. This gives ambient metric coefficients whose values on the patch
are diagonal with entries `1, w(s), 1, ..., 1`. The functions below are
total representatives of local coefficient functions. The restriction on the
coordinate plane can be used outside the patch to extend the coefficient
functions. Positivity is needed only locally, so this extension does not
require a nondegenerate metric at the two zeros of `w`.
The Christoffel symbols of the first kind with two geodesic directions vanish
because the flow consists of isometries and each `s`-curve is a geodesic.
The coordinate curvature formula uses the inverse metric at the point,
which is diagonal there. The ambient term is the sectional curvature of
the tangent plane of the sweep.

The Gaussian curvature is
`-w''(s)/(2 w(s)) + w'(s)^2/(4 w(s)^2)`. It equals the ambient sectional
curvature minus the squared norm of the mixed second fundamental form
`II(∂s, ∂t)` divided by `w(s)`. In particular it is bounded above by that
sectional curvature. The coordinates need only describe the regular branch;
no curvature of the parametrization is assigned at a zero of `w`.
-/

namespace OMA.S_mo_228842

abbrev Index (n : ℕ) := Sum Bool (Fin n)
abbrev Coord (n : ℕ) := Index n → ℝ
abbrev MetricCoeffs (n : ℕ) := Index n → Index n → Coord n → ℝ

def alongS {n : ℕ} : Index n := .inl false
def alongT {n : ℕ} : Index n := .inl true

noncomputable def axis {n : ℕ} (i : Index n) : Coord n := Pi.single i 1

noncomputable def sheet {n : ℕ} (s t : ℝ) : Coord n :=
  s • axis alongS + t • axis alongT

/-- The coordinate partial derivative along direction `i` at `x`. -/
noncomputable def coordDeriv {n : ℕ} (i : Index n) (f : Coord n → ℝ)
    (x : Coord n) : ℝ :=
  deriv (fun r : ℝ => f (x + r • axis i)) 0

/-- Christoffel symbol of the first kind, with lowered index `k`. -/
noncomputable def christoffel {n : ℕ} (g : MetricCoeffs n) (x : Coord n)
    (i j k : Index n) : ℝ :=
  (coordDeriv i (g j k) x + coordDeriv j (g i k) x -
    coordDeriv k (g i j) x) / 2

/-- Diagonal entries of the metric in the adapted coordinates on the sheet. -/
def diagonal {n : ℕ} (v : ℝ) (i : Index n) : ℝ := if i = alongT then v else 1

/-- Coordinate formula for the sectional curvature of the plane spanned by
the two tangent coordinate vectors, where the metric has the given diagonal. -/
noncomputable def sectional {n : ℕ} (g : MetricCoeffs n) (x : Coord n)
    (v : ℝ) : ℝ :=
  (coordDeriv alongS (coordDeriv alongT (g alongS alongT)) x -
    (coordDeriv alongS (coordDeriv alongS (g alongT alongT)) x +
      coordDeriv alongT (coordDeriv alongT (g alongS alongS)) x) / 2 +
    ∑ k : Index n, (diagonal v k)⁻¹ *
      ((christoffel g x alongS alongT k)^2 -
        christoffel g x alongS alongS k * christoffel g x alongT alongT k)) / v

/-- Intrinsic metric of the swept surface in its two coordinates. -/
noncomputable def intrinsic (w : ℝ → ℝ) : MetricCoeffs 0 :=
  fun i j x => if i = j then diagonal (w (x alongS)) i else 0

noncomputable def gaussian (w : ℝ → ℝ) (s t : ℝ) : ℝ :=
  sectional (intrinsic w) (sheet s t) (w s)

/-- The normal components of the mixed second fundamental form in the
orthonormal normal frame are the corresponding lowered Christoffel symbols. -/
noncomputable def mixedNormSq {n : ℕ} (g : MetricCoeffs n) (x : Coord n) : ℝ :=
  ∑ k : Fin n, (christoffel g x alongS alongT (.inr k))^2

theorem main :
    ∀ (n : ℕ) (g : MetricCoeffs n) (w : ℝ → ℝ) (a b s t : ℝ),
      a < b → w a = 0 → w b = 0 → 0 < w s →
      ContDiffAt ℝ 2 w s →
      (∀ i j, ContDiffAt ℝ 2 (g i j) (sheet s t)) →
      (∀ i j, g i j = g j i) →
      (∀ i j u v, g i j (sheet u v) = if i = j then diagonal (w u) i else 0) →
      (∀ k, christoffel g (sheet s t) alongS alongS k = 0) →
      gaussian w s t =
        -deriv (deriv w) s / (2 * w s) + (deriv w s)^2 / (4 * (w s)^2) ∧
      gaussian w s t = sectional g (sheet s t) (w s) -
        mixedNormSq g (sheet s t) / w s ∧
      gaussian w s t ≤ sectional g (sheet s t) (w s) := by
  sorry

end OMA.S_mo_228842
