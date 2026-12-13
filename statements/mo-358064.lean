import Mathlib

/-!
# Local error of the intrinsic (geodesic) Euler method
Source: https://mathoverflow.net/questions/358064

The asker considers an ODE `x' = V(x)` on a Riemannian manifold and the intrinsic explicit Euler
scheme `x_{k+1} = exp_{x_k}(h V(x_k))`, and asks for a guaranteed rate for its local error.

Answer: the local error is `O(h²)` (so the scheme has order one), locally uniformly in the base
point. The statement is local, so it is formulated in a chart: the chart is an open piece of a
normed space `E`, the geodesics are the solutions of `γ'' = -Γ(γ)(γ', γ')` where `Γ` are the
Christoffel symbols of the metric in the chart, and `exp_y(v) = γ(1)` for the geodesic with
`γ(0) = y`, `γ'(0) = v` (the predicate `IsExpValue` below). `IsFlowValue` says that `z` is the value
at time `h` of a solution of `x' = V(x)` started at `y`. Since the Riemannian distance is comparable
to the norm of the chart near a point, the bound below gives
`d(exp_y(h V(y)), Φ_h(y)) ≤ C' h²` on the manifold. The result is proved for any continuous field
of bilinear maps `Γ` (any affine connection), in particular for the Levi-Civita connection, and
any `C¹` vector field `V`, uniformly for base points `y` near any given point `x` and for every
geodesic and every solution (no a-priori bounds are assumed: they are derived).

The second conjunct shows that the exponent 2 cannot be improved, so the method has order exactly
one: on the flat line (`Γ = 0`) with `V(x) = x` and `y = 1`, every Euler step and every exact
solution differ by at least `h² / 2`.

The third conjunct exhibits an intrinsic Taylor method of order two: in the chart,
`DV(y)(V(y)) + Γ(y)(V(y), V(y))` is the covariant derivative `(∇_V V)(y)`, and the step
`x_{k+1} = exp_{x_k}(h V(x_k) + (h² / 2) (∇_V V)(x_k))` has local error `O(h³)` (for a `C¹`
connection and a `C²` vector field), again locally uniformly and for every geodesic and solution.
-/

namespace OMA.S_mo_358064

open Set

/-- `γ` with velocity `dγ` solves the geodesic equation `γ' = dγ`, `dγ' = -Γ(γ)(dγ, dγ)` on
`[0, 1]`. -/
def IsGeodesicOn01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ dγ : ℝ → E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (dγ t) t ∧ HasDerivAt dγ (-(Γ (γ t) (dγ t) (dγ t))) t

/-- `z = exp_y(v)`: `z = γ(1)` for a geodesic with `γ(0) = y`, `γ'(0) = v`. -/
def IsExpValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (y v z : E) : Prop :=
  ∃ γ dγ : ℝ → E, γ 0 = y ∧ dγ 0 = v ∧ IsGeodesicOn01 Γ γ dγ ∧ γ 1 = z

/-- `z = Φ_h(y)`: `z = φ(h)` for a solution of `φ' = V(φ)` on `[0, h]` with `φ(0) = y`. -/
def IsFlowValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (y : E) (h : ℝ) (z : E) : Prop :=
  ∃ φ : ℝ → E, φ 0 = y ∧ (∀ t ∈ Icc 0 h, HasDerivAt φ (V (φ t)) t) ∧ φ h = z

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E), Continuous Γ → ContDiff ℝ 1 V →
      ∀ x : E, ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ z₁ z₂ : E, IsExpValue Γ y (h • V y) z₁ → IsFlowValue V y h z₂ →
          ‖z₁ - z₂‖ ≤ C * h ^ 2) ∧
    (∀ h : ℝ, 0 < h → ∀ z₁ z₂ : ℝ,
        IsExpValue (fun _ => (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) 1 (h • (fun x : ℝ => x) 1) z₁ →
        IsFlowValue (fun x : ℝ => x) 1 h z₂ → h ^ 2 / 2 ≤ ‖z₁ - z₂‖) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E), ContDiff ℝ 1 Γ → ContDiff ℝ 2 V →
      ∀ x : E, ∃ δ > 0, ∃ C : ℝ, ∀ y : E, dist y x < δ → ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ z₁ z₂ : E,
          IsExpValue Γ y (h • V y + (h ^ 2 / 2) • (fderiv ℝ V y (V y) + Γ y (V y) (V y))) z₁ →
          IsFlowValue V y h z₂ → ‖z₁ - z₂‖ ≤ C * h ^ 3) := by
  sorry

end OMA.S_mo_358064
