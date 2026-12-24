import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MathOverflow 332715: Realizing curves as geodesics of positively curved metrics

Source: https://mathoverflow.net/questions/332715

Given a smooth Riemannian manifold `(M, gTilde)` of positive sectional curvature and a smooth
closed curve `c` on `M` (under standard regularity conditions avoiding pathologies, namely a
smooth simple closed curve), does there always exist a smooth Riemannian metric `g` on `M` of
positive sectional curvature in which `c` is realized as a geodesic (allowing smooth regular
reparametrization)?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_332715

universe u

/-- A smooth (`C^∞`) Riemannian metric on a smooth `n`-manifold `M`: a symmetric,
positive-definite bilinear form on each tangent space `TangentSpace (𝓡 n) x` whose component
functions in every atlas chart are `C^∞`. -/
structure SmoothRiemannianMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  inner : ∀ x : M, TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), inner x v w = inner x w v
  pos : ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < inner x v v
  smooth_in_chart :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ i j : Fin n,
      ContDiffOn ℝ ∞
        (fun y => inner (e.symm y)
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1)))
        e.target

/-- Metric matrix `g_{ij}(y)` of `g` in a local chart `e` at `y ∈ ℝ^n`. -/
noncomputable def metricMat {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.inner (e.symm y)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
    (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))

/-- Partial derivative `∂_i f(y)` along the `i`-th standard basis vector of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

/-- Christoffel symbols `Γ^k_{ij}(y) = (1/2) ∑_l g^{kl}(∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`
of the Levi-Civita connection of `g` in a local chart `e`. -/
noncomputable def christoffel {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (k i j : Fin n) : ℝ :=
  ∑ l : Fin n, (1 / 2 : ℝ) * (metricMat g e y)⁻¹ k l *
    (coordDeriv (fun z => metricMat g e z j l) i y +
      coordDeriv (fun z => metricMat g e z i l) j y -
      coordDeriv (fun z => metricMat g e z i j) l y)

/-- Riemann curvature components `R^l_{ijk}(y)` given by
`R(∂_i, ∂_j) ∂_k = ∑_l R^l_{ijk} ∂_l`. -/
noncomputable def riemannCoord {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (l i j k : Fin n) : ℝ :=
  coordDeriv (fun z => christoffel g e z l j k) i y -
    coordDeriv (fun z => christoffel g e z l i k) j y +
    ∑ m : Fin n,
      (christoffel g e y m j k * christoffel g e y l i m -
        christoffel g e y m i k * christoffel g e y l j m)

/-- Lowered Riemann curvature tensor
`R_{ijkp}(y) = g(R(∂_i, ∂_j) ∂_k, ∂_p) = ∑_l g_{pl} R^l_{ijk}`. -/
noncomputable def riemannLower {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (i j k p : Fin n) : ℝ :=
  ∑ l : Fin n, metricMat g e y p l * riemannCoord g e y l i j k

/-- Sectional curvature `K(v, w) = g(R(v, w) w, v) / (g(v, v) g(w, w) - g(v, w)^2)` of the
2-plane spanned by coordinate tangent vectors `v, w` at `y`. -/
noncomputable def sectionalCurvatureCoord {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (v w : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n,
      v i * w j * w k * v p * riemannLower g e y i j k p) /
    ((∑ i : Fin n, ∑ j : Fin n, v i * v j * metricMat g e y i j) *
        (∑ i : Fin n, ∑ j : Fin n, w i * w j * metricMat g e y i j) -
      (∑ i : Fin n, ∑ j : Fin n, v i * w j * metricMat g e y i j) ^ 2)

/-- `g` has strictly positive sectional curvature on every tangent 2-plane at every point of
`M`. -/
def HasPositiveSectionalCurvature {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ x ∈ e.source,
    ∀ v w : Fin n → ℝ, LinearIndependent ℝ ![v, w] →
      0 < sectionalCurvatureCoord g e (e x) v w

/-- A smooth curve `γ : ℝ → M` is a geodesic of `g` if it satisfies the Levi-Civita geodesic
equation `ẍ^k(t) + ∑_{i, j} Γ^k_{ij}(x(t)) ẋ^i(t) ẋ^j(t) = 0` in every chart around `γ(t)`. -/
def IsGeodesic {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M) (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ t : ℝ, γ t ∈ e.source →
      ∀ k : Fin n,
        deriv (fun s => deriv (fun r => (e (γ r)).ofLp k) s) t +
          ∑ i : Fin n, ∑ j : Fin n,
            christoffel g e (e (γ t)) k i j *
              deriv (fun r => (e (γ r)).ofLp i) t *
              deriv (fun r => (e (γ r)).ofLp j) t = 0

/-- A curve `c : ℝ → M` is realized as a geodesic of `g` (allowing arbitrary smooth regular
reparametrization `γ = c ∘ τ`, including `τ = id`). -/
def IsGeodesicUpToReparam {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (g : SmoothRiemannianMetric n M) (c : ℝ → M) : Prop :=
  ∃ τ : ℝ → ℝ,
    ContDiff ℝ ∞ τ ∧
    Function.Surjective τ ∧
    (∀ s : ℝ, deriv τ s ≠ 0) ∧
    IsGeodesic g (c ∘ τ)

/-- `c : ℝ → M` is a smooth (`C^∞`) simple closed curve of period `T > 0`: periodic, everywhere
regular (`c'(t) ≠ 0`), and injective on `[0, T)`. -/
def IsSmoothSimpleClosedCurve (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (T : ℝ) (c : ℝ → M) : Prop :=
  0 < T ∧
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c ∧
    Function.Periodic c T ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) c t (1 : ℝ) ≠ 0) ∧
    Set.InjOn c (Set.Ico 0 T)

/-- Can every smooth simple closed curve on a smooth connected Riemannian manifold `(M, gTilde)`
of positive sectional curvature be realized as a geodesic of some smooth Riemannian metric `g`
on `M` of positive sectional curvature? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        (gTilde : SmoothRiemannianMetric n M),
        HasPositiveSectionalCurvature gTilde →
        ∀ (T : ℝ) (c : ℝ → M),
          IsSmoothSimpleClosedCurve n M T c →
          ∃ g : SmoothRiemannianMetric n M,
            HasPositiveSectionalCurvature g ∧ IsGeodesicUpToReparam g c := by
  sorry

end OMA.S_mo_332715
