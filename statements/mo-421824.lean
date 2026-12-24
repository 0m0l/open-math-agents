import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Prescribing variations that preserve the area (MathOverflow 421824)

Let `(M³, g)` be a real-analytic Riemannian `3`-manifold without boundary and `φ : Σ → M` a
two-sided real-analytic embedding of a closed (compact, boundaryless) real-analytic surface `Σ`
into `M`, with unit normal vector field `N` and mean curvature `H_Σ`. Assuming `φ` is not a
minimal embedding (`H_Σ` is not identically zero), MathOverflow 421824 asks whether for every
real-analytic function `f : Σ → ℝ` satisfying `∫_Σ f H_Σ dA = 0` there exists a real-analytic
variation `φ_t : Σ → M`, `t ∈ (-ε, ε)`, with constant induced area `Area(Σ, φ_t* g)` and
variational vector field `(d/dt)|_{t=0} φ_t = f N`.

Reference: https://mathoverflow.net/questions/421824
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_421824

/-- Standard `n`-dimensional Euclidean coordinate space `ℝⁿ`. -/
abbrev Euc (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- A real-analytic Riemannian metric `g` on a real-analytic `3`-manifold `M`. -/
abbrev AnalyticRiemannianMetric
    (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M] : Type _ :=
  Bundle.ContMDiffRiemannianMetric (𝓡 3) ω (Euc 3) (TangentSpace (𝓡 3) (M := M))

/-- A map `φ : S → M` from a real-analytic surface `S` to a real-analytic `3`-manifold `M` is a
real-analytic embedding if it is real-analytic (`C^ω`), a topological embedding, and an immersion
at every point. -/
def IsAnalyticEmbedding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) ω φ ∧
    Topology.IsEmbedding φ ∧
    ∀ p : S, Function.Injective (mfderiv (𝓡 2) (𝓡 3) φ p)

/-- A real-analytic global unit normal vector field `N` along `φ : S → M` with respect to `g`
(witnessing that `φ` is two-sided). -/
def IsUnitNormalField
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p)) : Prop :=
  ContMDiff (𝓡 2) ((𝓡 3).prod 𝓘(ℝ, Euc 3)) ω
      (fun p : S => Bundle.TotalSpace.mk' (Euc 3) (φ p) (N p)) ∧
    (∀ p : S, g.inner (φ p) (N p) (N p) = 1) ∧
    ∀ (p : S) (v : TangentSpace (𝓡 2) p),
      g.inner (φ p) (N p) (mfderiv (𝓡 2) (𝓡 3) φ p v) = 0

/-- Coordinate Gram matrix `(ψ* g)_{ij}(x)` of the pullback metric `ψ* g` in a surface chart `e`. -/
noncomputable def pullbackGram
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) (e : OpenPartialHomeomorph S (Euc 2)) (x : Euc 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    let u := mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x (EuclideanSpace.single i 1)
    let v := mfderiv 𝓘(ℝ, Euc 2) (𝓡 3) (ψ ∘ e.symm) x (EuclideanSpace.single j 1)
    g.inner (ψ (e.symm x)) u v

/-- Local Riemannian area measure `√(det(ψ* g)) dx` pushed forward from a surface chart `e`. -/
noncomputable def chartAreaMeasure
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) (e : OpenPartialHomeomorph S (Euc 2)) : MeasureTheory.Measure S :=
  ((MeasureTheory.volume.restrict e.target).withDensity
    (fun x => ENNReal.ofReal (Real.sqrt (pullbackGram g ψ e x).det))).map e.symm

/-- Canonical induced Riemannian area measure `dA` of `(S, ψ* g)`, obtained by gluing the
compatible local chart measures across the atlas of `S`. -/
noncomputable def inducedAreaMeasure
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) : MeasureTheory.Measure S :=
  ⨆ e ∈ atlas (Euc 2) S, chartAreaMeasure g ψ e

/-- Total surface area `Area(S, ψ* g)` with respect to the pullback metric `ψ* g`. -/
noncomputable def surfaceArea
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace (Euc 2) S]
    (ψ : S → M) : ℝ :=
  (inducedAreaMeasure g ψ Set.univ).toReal

/-- Coordinate matrix `g_{ab}(y)` of the ambient Riemannian metric `g` in a `3`-manifold chart
`κ`. -/
noncomputable def metricMatrix
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    (κ : OpenPartialHomeomorph M (Euc 3)) (y : Euc 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    let ua := mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y (EuclideanSpace.single a 1)
    let ub := mfderiv 𝓘(ℝ, Euc 3) (𝓡 3) κ.symm y (EuclideanSpace.single b 1)
    g.inner (κ.symm y) ua ub

/-- Levi-Civita Christoffel symbols `Γ^c_{ab}(y)` of `g` in a `3`-manifold chart `κ`. -/
noncomputable def christoffel
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    (κ : OpenPartialHomeomorph M (Euc 3)) (y : Euc 3) (c a b : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin 3, (metricMatrix g κ y)⁻¹ c d *
    (fderiv ℝ (fun z => metricMatrix g κ z b d) y (EuclideanSpace.single a 1) +
      fderiv ℝ (fun z => metricMatrix g κ z a d) y (EuclideanSpace.single b 1) -
      fderiv ℝ (fun z => metricMatrix g κ z a b) y (EuclideanSpace.single d 1))

/-- Scalar second fundamental form `II_{ij}(x) = g(∇_{∂_i}(dφ(∂_j)), N)` in charts `(e, κ)`. -/
noncomputable def secondFundForm
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p))
    (e : OpenPartialHomeomorph S (Euc 2)) (κ : OpenPartialHomeomorph M (Euc 3))
    (x : Euc 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Φ : Euc 2 → Euc 3 := κ ∘ φ ∘ e.symm
  let dΦ (i : Fin 2) (a : Fin 3) : ℝ :=
    fderiv ℝ (fun z => (Φ z).ofLp a) x (EuclideanSpace.single i 1)
  let ddΦ (i j : Fin 2) (c : Fin 3) : ℝ :=
    fderiv ℝ (fun z => fderiv ℝ (fun w => (Φ w).ofLp c) z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)
  let covHess (i j : Fin 2) (c : Fin 3) : ℝ :=
    ddΦ i j c + ∑ a : Fin 3, ∑ b : Fin 3, christoffel g κ (Φ x) c a b * dΦ i a * dΦ j b
  let ν : Euc 3 := mfderiv (𝓡 3) 𝓘(ℝ, Euc 3) κ (φ (e.symm x)) (N (e.symm x))
  Matrix.of fun i j =>
    ∑ c : Fin 3, ∑ d : Fin 3, metricMatrix g κ (Φ x) c d * covHess i j c * ν.ofLp d

/-- Mean curvature `H_Σ(p) = (1 / 2) tr_{φ* g}(II)` of `φ` with respect to the unit normal `N`. -/
noncomputable def meanCurvature
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p)) (p : S) : ℝ :=
  let e := chartAt (Euc 2) p
  let κ := chartAt (Euc 3) (φ p)
  (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
    (pullbackGram g φ e (e p))⁻¹ i j * secondFundForm g φ N e κ (e p) i j

/-- An embedding `φ : S → M` with unit normal `N` is minimal if its mean curvature vanishes
identically on `S`. -/
def IsMinimalEmbedding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p)) : Prop :=
  ∀ p : S, meanCurvature g φ N p = 0

/-- A real-analytic area-preserving variation `Φ : (-ε, ε) × S → M` of `φ` with prescribed initial
variational vector field `(d/dt)|_{t=0} Φ_t = f N`. -/
def IsAnalyticAreaPreservingVariation
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
    (g : AnalyticRiemannianMetric M)
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace (Euc 2) S]
    (φ : S → M) (N : ∀ p : S, TangentSpace (𝓡 3) (φ p))
    (f : S → ℝ) (ε : ℝ) (Φ : ℝ → S → M) : Prop :=
  0 < ε ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ω (Function.uncurry Φ)
      (Set.Ioo (-ε) ε ×ˢ Set.univ) ∧
    (∀ p : S, Φ 0 p = φ p) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, IsAnalyticEmbedding (Φ t)) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, surfaceArea g (Φ t) = surfaceArea g φ) ∧
    ∀ p : S, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => Φ t p) 0 (1 : ℝ) = f p • N p

/-- For every non-minimal two-sided real-analytic embedding `φ : Σ → M` of a closed real-analytic
surface into a real-analytic Riemannian `3`-manifold `(M, g)` with unit normal `N`, and every
real-analytic function `f : Σ → ℝ` satisfying `∫_Σ f H_Σ dA = 0`, there exists a real-analytic
variation `φ_t : Σ → M`, `t ∈ (-ε, ε)`, preserving `Area(Σ, φ_t* g)` with variational vector field
`(d/dt)|_{t=0} φ_t = f N` (MathOverflow 421824). -/
theorem main :
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ω M]
      (g : AnalyticRiemannianMetric M)
      {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ω S]
      {φ : S → M}, IsAnalyticEmbedding φ →
      ∀ {N : ∀ p : S, TangentSpace (𝓡 3) (φ p)}, IsUnitNormalField g φ N →
      ¬ IsMinimalEmbedding g φ N →
      ∀ {f : S → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ω f →
      ∫ p, f p * meanCurvature g φ N p ∂(inducedAreaMeasure g φ) = 0 →
      ∃ (ε : ℝ) (Φ : ℝ → S → M),
        IsAnalyticAreaPreservingVariation g φ N f ε Φ := by sorry

end OMA.S_mo_421824
