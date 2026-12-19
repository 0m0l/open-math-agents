import Mathlib

/-!
# Transport map to lower dimension on the sphere

Source: https://mathoverflow.net/questions/481633
Asked on MathOverflow (2024), no answers.

Setup of the source. Let `S^{d-1}` be the unit sphere in `ℝ^d`. Given a `C^∞` function
`f : S^{d-1} → ℝ`, define `g : S^{d-1} → S^{d-1}` by `g(x) = exp_x(∇f(x))`, where `∇f(x)` is
the Riemannian gradient of `f` and `exp` is the exponential map on the sphere. The question asks
whether one can construct `f` such that `I + ∇²f(x) ≻ 0` everywhere on `S^{d-1}` and there
exists a set `S ⊆ S^{d-1}` with `μ(S) > 0` and `μ(g(S)) = 0`.

Translation notes.
* We assume `3 ≤ d`, since for `d = 2` (`S^1`), `I + ∇²f > 0` forces `g` to be a local
  diffeomorphism and the title ("Transport map to lower dimension?") refers to collapsing to a
  positive-codimension lower-dimensional subset of `S^{d-1}`.
* Smooth functions on `S^{d-1}` are represented by `C^∞` ambient functions
  `f : EuclideanSpace ℝ (Fin d) → ℝ` (every `C^∞` function on `S^{d-1}` extends smoothly to `ℝ^d`,
  and the definitions of the Riemannian gradient, Hessian, and `g` below depend only on the
  restriction of `f` to `S^{d-1}`).
* At `x ∈ S^{d-1}`, the tangent space is `T_x S^{d-1} = {v | ⟪x, v⟫ = 0}`, the Riemannian gradient
  is `∇_S f(x) = ∇f(x) - ⟪∇f(x), x⟫ • x`, the spherical exponential map is
  `exp_x(v) = cos ‖v‖ • x + Real.sinc ‖v‖ • v`, and the Riemannian Hessian bilinear form on
  `T_x S^{d-1}` is `D²f(x)(v, w) - ⟪∇f(x), x⟫ ⟪v, w⟫` (by the Weingarten equation for `S^{d-1}`).
* `μ` is the `(d - 1)`-dimensional Hausdorff measure on `EuclideanSpace ℝ (Fin d)`.
-/

namespace OMA.S_mo_481633

open MeasureTheory

/-- The Euclidean gradient of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`. -/
noncomputable def eucGrad (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)

/-- The Riemannian gradient of `f` restricted to the unit sphere at `x`. -/
noncomputable def sphereGrad (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let g := eucGrad d f x
  g - inner ℝ g x • x

/-- The Riemannian exponential map on the unit sphere at `x` applied to `v ∈ T_x S^{d-1}`. -/
noncomputable def sphereExp (d : ℕ) (x v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Real.cos ‖v‖ • x + Real.sinc ‖v‖ • v

/-- The map `g(x) = exp_x(∇f(x))` on the unit sphere. -/
noncomputable def transportMap (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  sphereExp d x (sphereGrad d f x)

/-- The quadratic form `v ↦ (I + ∇²f(x))(v, v)` on `T_x S^{d-1}`. -/
noncomputable def onePlusHessianQuad (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v‖ ^ 2 + (iteratedFDeriv ℝ 2 f x) ![v, v] - inner ℝ (eucGrad d f x) x * ‖v‖ ^ 2

theorem main : ∀ d : ℕ, 3 ≤ d →
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (S : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ x v = 0 → v ≠ 0 →
          0 < onePlusHessianQuad d f x v) ∧
      S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      0 < Measure.hausdorffMeasure (d - 1 : ℝ) S ∧
      Measure.hausdorffMeasure (d - 1 : ℝ) (transportMap d f '' S) = 0 := by
  sorry

end OMA.S_mo_481633
