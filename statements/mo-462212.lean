import Mathlib

/-!
# Functional of fully nonlinear equations

Source: https://mathoverflow.net/questions/462212

Reading. `(M, g₀)` is a compact smooth manifold without boundary of dimension `n > 2`
(modelled on `EuclideanSpace ℝ (Fin n)`), with a smooth Riemannian metric `g₀`, and `μ` is its
Riemannian volume measure. For `1 ≤ k < n / 2` and a smooth positive function `v`, the claim is
that the first variation of
  `J(v) = (n-2)/(2n-4k) ∫ v^(2n/(n-2) - k(n+2)/(n-2)) σ_k(λ(V)) dμ - (n-2)/(2n) ∫ v^(2n/(n-2)) dμ`
in a smooth direction `φ` equals a fixed positive multiple (depending only on `n` and `k`) of
`∫ (L[v] - v^((n+2)/(n-2))) φ dμ`, where `L[v] = v^((1-k)(n+2)/(n-2)) σ_k(λ(V))`.

All local quantities are computed at a point `x₀` in the preferred chart `extChartAt` at `x₀`.
In Mathlib the tangent space at `y` is identified with `EuclideanSpace ℝ (Fin n)` through the
chart at `y`; the coordinate vector fields of the chart at `x₀` are transported there with
`tangentCoordChange`. Christoffel symbols, the Riemann and Ricci tensors, the scalar curvature,
the Schouten tensor, the Hessian and the gradient are the usual coordinate expressions of the
Levi-Civita objects. `σ_k(λ(V))`, the `k`-th elementary symmetric function of the eigenvalues of
`V` with respect to `g₀`, is `(-1)^k` times the coefficient of `X^(n-k)` in the characteristic
polynomial of `g₀⁻¹ V`. The Riemannian volume is characterised chartwise by the density
`sqrt (det g_ij)` against Lebesgue measure (this determines `μ` uniquely).
-/

open MeasureTheory
open scoped ContDiff Manifold

namespace OMA.S_mo_462212

/-- The model space `ℝ^n`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The model with corners of a boundaryless `n`-manifold. -/
noncomputable abbrev I (n : ℕ) : ModelWithCorners ℝ (E n) (E n) := modelWithCornersSelf ℝ (E n)

/-- The `i`-th standard basis vector of `ℝ^n`. -/
noncomputable def e {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i (1 : ℝ)

/-- Partial derivative `∂_i f (z)` of a function on `ℝ^n`. -/
noncomputable def pd {n : ℕ} (f : E n → ℝ) (i : Fin n) (z : E n) : ℝ :=
  fderiv ℝ f z (e i)

section Geometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold (I n) ∞ M]

/-- A metric datum: at each point a bilinear form on the (Mathlib) tangent space. -/
abbrev MetricDatum (n : ℕ) (M : Type) : Type := M → E n →L[ℝ] E n →L[ℝ] ℝ

/-- Coefficients `g_ij(z)` of the metric in the chart at `x₀`, at the chart point `z`. -/
noncomputable def coordMetric (g : MetricDatum n M) (x₀ : M) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    g ((extChartAt (I n) x₀).symm z)
      (tangentCoordChange (I n) x₀ ((extChartAt (I n) x₀).symm z)
        ((extChartAt (I n) x₀).symm z) (e i))
      (tangentCoordChange (I n) x₀ ((extChartAt (I n) x₀).symm z)
        ((extChartAt (I n) x₀).symm z) (e j))

/-- A smooth Riemannian metric: symmetric, positive definite, with smooth coefficients in
every chart. -/
def IsSmoothRiemannianMetric (g : MetricDatum n M) : Prop :=
  (∀ x (a b : E n), g x a b = g x b a) ∧
  (∀ x (a : E n), a ≠ 0 → 0 < g x a a) ∧
  (∀ (x₀ : M) (i j : Fin n),
    ContDiffOn ℝ ∞ (fun z => coordMetric g x₀ z i j) (extChartAt (I n) x₀).target)

/-- `μ` is the Riemannian volume measure of `g`. -/
def IsRiemannianVolume [MeasurableSpace M] (g : MetricDatum n M) (μ : Measure M) : Prop :=
  ∀ x₀ : M,
    (μ.restrict (extChartAt (I n) x₀).source).map (extChartAt (I n) x₀) =
      (volume.restrict (extChartAt (I n) x₀).target).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (coordMetric g x₀ z).det))

/-- Christoffel symbols `Γ^k_{ij}` in the chart at `x₀`. -/
noncomputable def christoffel (g : MetricDatum n M) (x₀ : M) (k i j : Fin n) (z : E n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, ((coordMetric g x₀ z)⁻¹ k l) *
    (pd (fun w => coordMetric g x₀ w l j) i z + pd (fun w => coordMetric g x₀ w l i) j z
      - pd (fun w => coordMetric g x₀ w i j) l z)

/-- Riemann tensor `R^l_{ijk}` with `R(∂_i, ∂_j) ∂_k = R^l_{ijk} ∂_l`. -/
noncomputable def riemann (g : MetricDatum n M) (x₀ : M) (l i j k : Fin n) (z : E n) : ℝ :=
  pd (christoffel g x₀ l j k) i z - pd (christoffel g x₀ l i k) j z
    + ∑ m, (christoffel g x₀ l i m z * christoffel g x₀ m j k z
      - christoffel g x₀ l j m z * christoffel g x₀ m i k z)

/-- Ricci tensor `R_{jk} = R^i_{ijk}` in the chart at `x₀`, at the point `x₀`. -/
noncomputable def ricci (g : MetricDatum n M) (x₀ : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => ∑ i, riemann g x₀ i i j k (extChartAt (I n) x₀ x₀)

/-- The metric matrix at `x₀` in its own chart. -/
noncomputable def gAt (g : MetricDatum n M) (x₀ : M) : Matrix (Fin n) (Fin n) ℝ :=
  coordMetric g x₀ (extChartAt (I n) x₀ x₀)

/-- Scalar curvature at `x₀`. -/
noncomputable def scalarCurv (g : MetricDatum n M) (x₀ : M) : ℝ :=
  ∑ j, ∑ k, (gAt g x₀)⁻¹ j k * ricci g x₀ j k

/-- Schouten tensor `A = (Ric - R/(2(n-1)) g)/(n-2)` at `x₀`. -/
noncomputable def schouten (g : MetricDatum n M) (x₀ : M) : Matrix (Fin n) (Fin n) ℝ :=
  ((1 : ℝ) / ((n : ℝ) - 2)) •
    (ricci g x₀ - (scalarCurv g x₀ / (2 * ((n : ℝ) - 1))) • gAt g x₀)

/-- A function in the chart at `x₀`. -/
noncomputable def inChart (x₀ : M) (v : M → ℝ) : E n → ℝ := fun z => v ((extChartAt (I n) x₀).symm z)

/-- First derivatives `∂_i v` at `x₀`. -/
noncomputable def dv (x₀ : M) (v : M → ℝ) (i : Fin n) : ℝ :=
  pd (inChart x₀ v) i (extChartAt (I n) x₀ x₀)

/-- Covariant Hessian `∇²v` at `x₀`. -/
noncomputable def hess (g : MetricDatum n M) (x₀ : M) (v : M → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    pd (pd (inChart x₀ v) j) i (extChartAt (I n) x₀ x₀)
      - ∑ k, christoffel g x₀ k i j (extChartAt (I n) x₀ x₀) * dv x₀ v k

/-- `|∇v|²` at `x₀`. -/
noncomputable def gradSq (g : MetricDatum n M) (x₀ : M) (v : M → ℝ) : ℝ :=
  ∑ i, ∑ j, (gAt g x₀)⁻¹ i j * dv x₀ v i * dv x₀ v j

/-- The tensor `V` of the post at `x₀`. -/
noncomputable def Vten (g : MetricDatum n M) (x₀ : M) (v : M → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -hess g x₀ v
    + ((n : ℝ) / ((n : ℝ) - 2) / v x₀) • Matrix.of (fun i j => dv x₀ v i * dv x₀ v j)
    - ((1 : ℝ) / ((n : ℝ) - 2) * gradSq g x₀ v / v x₀) • gAt g x₀
    + (((n : ℝ) - 2) / 2 * v x₀) • schouten g x₀

/-- `σ_k(λ(V))`: `k`-th elementary symmetric function of the eigenvalues of `V` w.r.t. `g₀`. -/
noncomputable def sigmaV (g : MetricDatum n M) (k : ℕ) (v : M → ℝ) (x₀ : M) : ℝ :=
  (-1 : ℝ) ^ k * ((gAt g x₀)⁻¹ * Vten g x₀ v).charpoly.coeff (n - k)

/-- The operator `L[v] = v^((1-k)(n+2)/(n-2)) σ_k(λ(V))`. -/
noncomputable def Lop (g : MetricDatum n M) (k : ℕ) (v : M → ℝ) (x : M) : ℝ :=
  v x ^ ((1 - (k : ℝ)) * (((n : ℝ) + 2) / ((n : ℝ) - 2))) * sigmaV g k v x

/-- The functional `J`. -/
noncomputable def Jfun [MeasurableSpace M] (g : MetricDatum n M) (μ : Measure M) (k : ℕ)
    (v : M → ℝ) : ℝ :=
  ((n : ℝ) - 2) / (2 * (n : ℝ) - 4 * (k : ℝ)) *
      ∫ x, v x ^ (2 * (n : ℝ) / ((n : ℝ) - 2) - (k : ℝ) * (((n : ℝ) + 2) / ((n : ℝ) - 2)))
        * sigmaV g k v x ∂μ
    - ((n : ℝ) - 2) / (2 * (n : ℝ)) * ∫ x, v x ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂μ

end Geometry

/-- For every `n > 2` and `1 ≤ k < n/2` there is a constant `c > 0` such that on every compact
Riemannian `n`-manifold, for every smooth `v > 0` and smooth `φ`,
`d/dt J(v + t φ) |_{t=0} = c ∫ (L[v] - v^((n+2)/(n-2))) φ dμ`. -/
theorem main :
    ∀ n : ℕ, 2 < n → ∀ k : ℕ, 1 ≤ k → 2 * k < n →
    ∃ c : ℝ, 0 < c ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold (I n) ∞ M]
      [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
      (g : MetricDatum n M), IsSmoothRiemannianMetric g →
      ∀ μ : Measure M, IsRiemannianVolume g μ →
      ∀ v : M → ℝ, ContMDiff (I n) 𝓘(ℝ, ℝ) ∞ v → (∀ x, 0 < v x) →
      ∀ φ : M → ℝ, ContMDiff (I n) 𝓘(ℝ, ℝ) ∞ φ →
        HasDerivAt (fun t : ℝ => Jfun g μ k (fun x => v x + t * φ x))
          (c * ∫ x, (Lop g k v x - v x ^ (((n : ℝ) + 2) / ((n : ℝ) - 2))) * φ x ∂μ) 0 := by
  sorry

end OMA.S_mo_462212
