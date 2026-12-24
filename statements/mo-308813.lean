import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# MathOverflow 308813: Existence of compact leaf for certain foliation of a symplectic manifold

Ali Taghavi asks whether there exists a symplectic manifold `(M, ω)` equipped with a Riemannian
metric `g` such that `d^* ω ∧ d(d^* ω) = 0` and the codimension-`1` foliation of `M \ S` defined
by `d^* ω = 0` admits a compact leaf, where `d^*` is the formal `L²`-adjoint of the exterior
derivative `d` and `S = {x ∈ M | (d^* ω)_x = 0}` is the singular set of `d^* ω`.
-/

namespace OMA.S_mo_308813

open scoped ContDiff Manifold

universe u v

/-- Standard `m`-dimensional Euclidean model space `ℝ^m`. -/
abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A differential `k`-form on an `m`-manifold `M`. -/
abbrev DiffForm (m k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc m) M] :=
  ∀ x : M, TangentSpace (𝓡 m) x [⋀^Fin k]→L[ℝ] ℝ

/-- Pullback of a differential `k`-form `η` to `ℝ^m` along the inverse of a chart `e`. -/
noncomputable def chartForm {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (η : DiffForm m k M)
    (e : OpenPartialHomeomorph M (Euc m)) (u : Euc m) :
    Euc m [⋀^Fin k]→L[ℝ] ℝ :=
  (η (e.symm u)).compContinuousLinearMap (mfderiv (𝓡 m) (𝓡 m) e.symm u)

/-- A differential `k`-form is smooth (`C^∞`) if all of its atlas chart representations are
`C^∞` on their chart targets. -/
def IsSmoothForm {m k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (η : DiffForm m k M) : Prop :=
  ∀ e ∈ atlas (Euc m) M, ContDiffOn ℝ ∞ (chartForm η e) e.target

/-- The exterior derivative `dη` of a differential `k`-form `η` on `M`. -/
noncomputable def manifoldExtDeriv {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (η : DiffForm m k M) : DiffForm m (k + 1) M :=
  fun x =>
    (extDeriv (chartForm η (chartAt (Euc m) x)) (chartAt (Euc m) x x)).compContinuousLinearMap
      (mfderiv (𝓡 m) (𝓡 m) (chartAt (Euc m) x) x)

/-- A symplectic form on `M`: a smooth, closed, everywhere non-degenerate `2`-form. -/
def IsSymplecticForm {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (σ : DiffForm m 2 M) : Prop :=
  IsSmoothForm σ ∧
    manifoldExtDeriv σ = 0 ∧
    ∀ (x : M) (v : TangentSpace (𝓡 m) x), v ≠ 0 →
      ∃ w : TangentSpace (𝓡 m) x, σ x ![v, w] ≠ 0

/-- The wedge product `α ∧ β` of a `1`-form `α` and a `2`-form `β` at `x ∈ M`. -/
noncomputable def wedge12At {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (α : DiffForm m 1 M) (β : DiffForm m 2 M) (x : M)
    (v : Fin 3 → TangentSpace (𝓡 m) x) : ℝ :=
  α x ![v 0] * β x ![v 1, v 2] -
    α x ![v 1] * β x ![v 0, v 2] +
    α x ![v 2] * β x ![v 0, v 1]

/-- A fiberwise continuous bilinear form on the tangent bundle of `M`. -/
abbrev MetricTensor (m : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc m) M] :=
  ∀ x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ

/-- The local Gram matrix `(g_{ij}(u))` of a metric tensor `g` in a chart `e`. -/
noncomputable def chartGram {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : MetricTensor m M)
    (e : OpenPartialHomeomorph M (Euc m)) (u : Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  let d := mfderiv (𝓡 m) (𝓡 m) e.symm u
  Matrix.of fun i j =>
    g (e.symm u) (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))

/-- A smooth Riemannian metric on `M`: smooth in all atlas charts, symmetric, and everywhere
positive-definite. -/
def IsRiemannianMetric {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (g : MetricTensor m M) : Prop :=
  (∀ e ∈ atlas (Euc m) M, ∀ i j : Fin m,
      ContDiffOn ℝ ∞ (fun u => chartGram g e u i j) e.target) ∧
    (∀ (x : M) (v w : TangentSpace (𝓡 m) x), g x v w = g x w v) ∧
    ∀ (x : M) (v : TangentSpace (𝓡 m) x), v ≠ 0 → 0 < g x v v

/-- Pointwise Riemannian inner product `⟨φ, α⟩_g` of `1`-forms at `x ∈ M`. -/
noncomputable def innerForm1 {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : MetricTensor m M)
    (φ α : DiffForm m 1 M) (x : M) : ℝ :=
  let e := chartAt (Euc m) x
  let gInv := (chartGram g e (e x))⁻¹
  let p := chartForm φ e (e x)
  let a := chartForm α e (e x)
  ∑ i : Fin m, ∑ j : Fin m,
    gInv i j * p ![EuclideanSpace.single i 1] * a ![EuclideanSpace.single j 1]

/-- Pointwise Riemannian inner product `⟨β, ω⟩_g` of `2`-forms at `x ∈ M`. -/
noncomputable def innerForm2 {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : MetricTensor m M)
    (β σ : DiffForm m 2 M) (x : M) : ℝ :=
  let e := chartAt (Euc m) x
  let gInv := (chartGram g e (e x))⁻¹
  let b := chartForm β e (e x)
  let w := chartForm σ e (e x)
  (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
    gInv i k * gInv j l *
      b ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
      w ![EuclideanSpace.single k 1, EuclideanSpace.single l 1]

/-- Local Riemannian volume measure `√(det g) du` pushed forward from a chart `e`. -/
noncomputable def chartVolume {m : ℕ} {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (Euc m) M] (g : MetricTensor m M)
    (e : OpenPartialHomeomorph M (Euc m)) : MeasureTheory.Measure M :=
  ((MeasureTheory.volume.restrict e.target).withDensity
    (fun u => ENNReal.ofReal (Real.sqrt (chartGram g e u).det))).map e.symm

/-- Global Riemannian volume measure on `(M, g)` for its Borel σ-algebra. -/
noncomputable def riemannianVolume {m : ℕ} {M : Type u} [TopologicalSpace M]
    [MeasurableSpace M] [ChartedSpace (Euc m) M] (g : MetricTensor m M) :
    MeasureTheory.Measure M :=
  sSup (chartVolume g '' atlas (Euc m) M)

/-- `α = d^* ω`: `α` is a smooth `1`-form satisfying the formal `L²`-adjoint identity
`∫ ⟨dφ, ω⟩_g dvol_g = ∫ ⟨φ, α⟩_g dvol_g` for every compactly supported smooth `1`-form `φ`. -/
def IsCodifferential {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (g : MetricTensor m M) (σ : DiffForm m 2 M) (α : DiffForm m 1 M) : Prop :=
  letI : MeasurableSpace M := borel M
  IsSmoothForm α ∧
    ∀ φ : DiffForm m 1 M, IsSmoothForm φ → IsCompact (closure {x : M | φ x ≠ 0}) →
      ∫ x, innerForm2 g (manifoldExtDeriv φ) σ x ∂riemannianVolume g =
        ∫ x, innerForm1 g φ α x ∂riemannianVolume g

/-- The singular set `S = {x ∈ M | α_x = 0}` of a `1`-form `α`. -/
def singularSet {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (α : DiffForm m 1 M) : Set M :=
  {x | α x = 0}

/-- The codimension-`1` foliation of `M \ S` defined by `α = 0` has a compact leaf: a compact
connected (hence nonempty) smooth `(m - 1)`-manifold without boundary `L` and an injective
smooth immersion `ι : L → M` into `M \ S` whose tangent spaces equal `ker(α)` everywhere. -/
def HasCompactLeaf {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (α : DiffForm m 1 M) : Prop :=
  ∃ (L : Type v) (_ : TopologicalSpace L) (_ : T2Space L) (_ : SecondCountableTopology L)
    (_ : CompactSpace L) (_ : ConnectedSpace L)
    (_ : ChartedSpace (Euc (m - 1)) L) (_ : IsManifold (𝓡 (m - 1)) ∞ L)
    (ι : L → M),
    ContMDiff (𝓡 (m - 1)) (𝓡 m) ∞ ι ∧
    Function.Injective ι ∧
    (∀ y : L, Function.Injective (mfderiv (𝓡 (m - 1)) (𝓡 m) ι y)) ∧
    (∀ y : L, ι y ∉ singularSet α) ∧
    ∀ (y : L) (w : TangentSpace (𝓡 m) (ι y)),
      (∃ v : TangentSpace (𝓡 (m - 1)) y, mfderiv (𝓡 (m - 1)) (𝓡 m) ι y v = w) ↔
        α (ι y) ![w] = 0

/-- Existence of a symplectic manifold `(M, ω)` with a Riemannian metric `g` such that
`d^* ω ∧ d(d^* ω) = 0` and the foliation of `M \ S` defined by `d^* ω = 0` has a compact leaf. -/
theorem main :
    ∃ (m : ℕ) (_ : 0 < m)
      (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (Euc m) M) (_ : IsManifold (𝓡 m) ∞ M)
      (σ : DiffForm m 2 M) (g : MetricTensor m M) (α : DiffForm m 1 M),
      IsSymplecticForm σ ∧
      IsRiemannianMetric g ∧
      IsCodifferential g σ α ∧
      (∀ (x : M) (v : Fin 3 → TangentSpace (𝓡 m) x),
        wedge12At α (manifoldExtDeriv α) x v = 0) ∧
      HasCompactLeaf.{u, v} α := by
  sorry

end OMA.S_mo_308813
