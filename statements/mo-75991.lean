import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Bundle Manifold MeasureTheory
open scoped ContDiff

/-!
# MathOverflow 75991: Between Being a Connection and Being an Elliptic Operator

Source: https://mathoverflow.net/questions/75991
Asked by S.Z., September 20, 2011.

Let `E` be a smooth complex vector bundle over a smooth compact manifold `M`, endowed with smooth
Riemannian and Hermitian metrics, and let `H` be the `ℤ/2ℤ`-graded complex Hilbert space of `L²`
differential forms on `M` with values in `E` (graded by even/odd form degree), viewed as a module
over the exterior algebra `Ω•(M)` of smooth real differential forms. A connection `∇` on `E`
satisfies `[∇, η] = dη` and hence `[∇, dη] = 0` for all `η ∈ Ω•(M)` with respect to the graded
commutator.

The question asks whether there exists any densely defined closed odd linear operator `P` on `H`
such that:
1. `[P, dη] = 0` for every `η ∈ Ω•(M)`, and
2. `P` has compact resolvent.

Conventions:
- Nondegenerate positive dimension (`1 ≤ n`) and positive bundle rank (`1 ≤ r`) are required, as
  when `n = 0` or `r = 0` the space `H` is finite-dimensional (with trivial odd part) and `P = 0`
  trivially has compact resolvent.
- Smooth manifolds are Hausdorff, second-countable, boundaryless `C^∞` manifolds modeled on `ℝⁿ`.
- The Hilbert space `H` of `L²` `E`-valued differential forms is characterized up to unique unitary
  isomorphism as a complex Hilbert space containing the smooth `E`-valued forms densely with the
  Hodge-Hermitian `L²` inner product integrated against the Riemannian volume measure `μ`, with
  `γ` the even/odd grading involution and `act` the continuous extension of exterior multiplication
  by smooth scalar forms `η ∈ Ωᵖ(M)`.
- For a densely defined closed odd operator `P : dom →ₗ[ℂ] H` and a bounded homogeneous operator
  `T = act (k + 1) (dη)`, the graded commutator condition `[P, dη] = 0` is `T(dom) ⊆ dom` with
  `P (T u) = (-1)^(k + 1) T (P u)` for all `u ∈ dom`.
-/

namespace OMA.S_mo_75991

/-- The Riemannian metric matrix `g_{ij}(u) = ⟪∂_i, ∂_j⟫` of `M` in a local chart `e`. -/
noncomputable def metricMatrix {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    @inner ℝ (TangentSpace (𝓡 n) (e.symm u)) _
      (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e.symm u (EuclideanSpace.single j 1))

/-- `μ` is the Riemannian volume measure on `M`: on every atlas chart `e`, `μ` is the pushforward
under `e.symm` of `√(det g_{ij}(u)) du` on `e.target`. -/
def IsRiemannianVolume (n : ℕ) {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    μ.restrict e.source =
      Measure.map e.symm
        ((volume.restrict e.target).withDensity
          (fun u => ENNReal.ofReal (Real.sqrt (metricMatrix e u).det)))

/-- A rank-`r` complex vector bundle `E` over a smooth real `n`-manifold `M` is smooth when all
`ℂ`-linear transition maps between atlas trivializations are `C^∞`. -/
def IsSmoothComplexVectorBundle (n r : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E] : Prop :=
  ∀ (Z Z' : Trivialization (EuclideanSpace ℂ (Fin r)) (π (EuclideanSpace ℂ (Fin r)) E))
    [MemTrivializationAtlas Z] [MemTrivializationAtlas Z'],
      ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) ∞
        (fun x => (Z.coordChangeL ℂ Z' x :
          EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)))
        (Z.baseSet ∩ Z'.baseSet)

/-- The Hermitian inner product on the fibers of `E` varies smoothly over `M`. -/
def IsSmoothHermitianBundle (n r : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E] : Prop :=
  ∀ (Z : Trivialization (EuclideanSpace ℂ (Fin r)) (π (EuclideanSpace ℂ (Fin r)) E))
    [MemTrivializationAtlas Z] (v w : EuclideanSpace ℂ (Fin r)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞
        (fun x => @inner ℂ (E x) _ (Z.symmL ℂ x v) (Z.symmL ℂ x w)) Z.baseSet

/-- A real differential `k`-form on `M`. -/
abbrev ScalarForm (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : ℕ) : Type :=
  ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ

/-- Pullback of a real differential `k`-form along the inverse of a local chart `e`. -/
noncomputable def chartPullback {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (η : ScalarForm n M k) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  (η (e.symm u)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) e.symm u)

/-- Smoothness (`C^∞`) of a real differential `k`-form on `M`. -/
def IsSmoothForm {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (η : ScalarForm n M k) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ContDiffOn ℝ ∞ (chartPullback e η) e.target

/-- Exterior derivative `dη` of a real differential `k`-form `η` on `M`. -/
noncomputable def extDerivForm {n k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (η : ScalarForm n M k) : ScalarForm n M (k + 1) :=
  fun x =>
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    (extDeriv (chartPullback e η) (e x)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) e x)

/-- An `E`-valued differential `k`-form on `M`. -/
abbrev BundleForm (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (E : M → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (k : ℕ) : Type :=
  ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] E x

/-- Smoothness (`C^∞`) of an `E`-valued differential `k`-form in local charts and trivializations. -/
def IsSmoothBundleForm (n r : ℕ) {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (s : BundleForm n E k) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ x₀ : M,
    let Z := trivializationAt (EuclideanSpace ℂ (Fin r)) E x₀
    ∀ v : Fin k → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞
        (fun u => Z.continuousLinearMapAt ℂ (e.symm u)
          (s (e.symm u) (fun j => mfderiv (𝓡 n) (𝓡 n) e.symm u (v j))))
        (e.target ∩ e.symm ⁻¹' Z.baseSet)

/-- Smoothness of a full `E`-valued differential form `s ∈ ⨁_{k=0}^n Ω^k(M, E)`. -/
def IsSmoothGradedForm (n r : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (s : ∀ k : Fin (n + 1), BundleForm n E k) : Prop :=
  ∀ k : Fin (n + 1), IsSmoothBundleForm n r (s k)

/-- Pointwise exterior wedge product of a real `p`-form and an `E_x`-valued `q`-form. -/
noncomputable def wedgeAt {p q : ℕ} {V W : Type}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (η : V [⋀^Fin p]→L[ℝ] ℝ) (α : V [⋀^Fin q]→ₗ[ℝ] W) : V [⋀^Fin (p + q)]→ₗ[ℝ] W :=
  ((TensorProduct.lid ℝ W).toLinearMap.compAlternatingMap
    (η.toAlternatingMap.domCoprod α)).domDomCongr finSumFinEquiv

/-- Exterior multiplication `η ∧ s` of a real `p`-form on a graded `E`-valued form. -/
noncomputable def wedgeGraded {n p : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (η : ScalarForm n M p) (s : ∀ k : Fin (n + 1), BundleForm n E k) :
    ∀ k : Fin (n + 1), BundleForm n E k :=
  fun k x =>
    if h : p ≤ k.1 then
      (wedgeAt (η x) (s ⟨k.1 - p, Nat.lt_of_le_of_lt (Nat.sub_le k.1 p) k.2⟩ x)).domDomCongr
        (finCongr (Nat.add_sub_of_le h))
    else 0

/-- Even/odd `ℤ/2ℤ`-grading involution on `E`-valued differential forms (`+1` on even, `-1` on odd). -/
noncomputable def parityInvolution {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (s : ∀ k : Fin (n + 1), BundleForm n E k) :
    ∀ k : Fin (n + 1), BundleForm n E k :=
  fun k => if Even k.1 then s k else -s k

/-- Pointwise Hodge-Hermitian inner product on `Λ^k T*_x M ⊗ E_x` induced by the Riemannian metric
on `T_x M` and the Hermitian metric on `E_x`. -/
noncomputable def fiberInner (n : ℕ) {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (x : M) (α β : TangentSpace (𝓡 n) x [⋀^Fin k]→ₗ[ℝ] E x) : ℂ :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)
  ((k.factorial : ℂ)⁻¹) *
    ∑ i : Fin k → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)),
      @inner ℂ (E x) _ (α (fun j => b (i j))) (β (fun j => b (i j)))

/-- Global `L²` inner product on `E`-valued differential forms over `(M, μ)`. -/
noncomputable def l2Inner (n : ℕ) {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (μ : Measure M) (s₁ s₂ : ∀ k : Fin (n + 1), BundleForm n E k) : ℂ :=
  ∑ k : Fin (n + 1), ∫ x : M, fiberInner n x (s₁ k x) (s₂ k x) ∂μ

/-- `(H, ι, γ, act)` is the `ℤ/2ℤ`-graded complex Hilbert space `L²(M, Λ• T*M ⊗ E)` with its
`Ω•(M)`-module action by exterior multiplication. -/
def IsL2FormHilbertSpace (n r : ℕ) {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    (μ : Measure M) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : (∀ k : Fin (n + 1), BundleForm n E k) → H)
    (γ : H →L[ℂ] H)
    (act : ∀ p : ℕ, ScalarForm n M p → (H →L[ℂ] H)) : Prop :=
  ι 0 = 0 ∧
  (∀ s₁ s₂, IsSmoothGradedForm n r s₁ → IsSmoothGradedForm n r s₂ → ι (s₁ + s₂) = ι s₁ + ι s₂) ∧
  (∀ (c : ℂ) s, IsSmoothGradedForm n r s → ι (c • s) = c • ι s) ∧
  Dense {h : H | ∃ s, IsSmoothGradedForm n r s ∧ ι s = h} ∧
  (∀ s₁ s₂, IsSmoothGradedForm n r s₁ → IsSmoothGradedForm n r s₂ →
    @inner ℂ H _ (ι s₁) (ι s₂) = l2Inner n μ s₁ s₂) ∧
  (∀ s, IsSmoothGradedForm n r s → γ (ι s) = ι (parityInvolution s)) ∧
  (∀ (p : ℕ) (η : ScalarForm n M p) s,
    IsSmoothForm η → IsSmoothGradedForm n r s → act p η (ι s) = ι (wedgeGraded η s))

/-- `P : dom →ₗ[ℂ] H` is a densely defined closed odd operator with respect to `γ`. -/
def IsDenselyDefinedClosedOdd {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ : H →L[ℂ] H) {dom : Submodule ℂ H} (P : dom →ₗ[ℂ] H) : Prop :=
  Dense (dom : Set H) ∧
  IsClosed {q : H × H | ∃ u : dom, q = (u.1, P u)} ∧
  (∀ u : dom, ∃ hu : γ u.1 ∈ dom, P ⟨γ u.1, hu⟩ = -γ (P u))

/-- Graded commutation `[P, dη] = 0` for every smooth real differential form `η ∈ Ω^k(M)`. -/
def GradedCommutesWithExactForms (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (act : ∀ p : ℕ, ScalarForm n M p → (H →L[ℂ] H))
    {dom : Submodule ℂ H} (P : dom →ₗ[ℂ] H) : Prop :=
  ∀ (k : ℕ) (η : ScalarForm n M k), IsSmoothForm η →
    let T := act (k + 1) (extDerivForm η)
    ∀ u : dom, ∃ hu : T u.1 ∈ dom,
      P ⟨T u.1, hu⟩ = if Even (k + 1) then T (P u) else -T (P u)

/-- `P : dom →ₗ[ℂ] H` has compact resolvent: for some `z ∈ ℂ`, `P - z I : dom → H` has a compact
bounded two-sided inverse `R : H →L[ℂ] H`. -/
def HasCompactResolvent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {dom : Submodule ℂ H} (P : dom →ₗ[ℂ] H) : Prop :=
  ∃ (z : ℂ) (R : H →L[ℂ] H),
    IsCompactOperator R ∧
    (∀ u : dom, R (P u - z • u.1) = u.1) ∧
    (∀ v : H, ∃ hv : R v ∈ dom, P ⟨R v, hv⟩ - z • R v = v)

/-- Existence of a densely defined closed odd operator `P` on `H = L²(M, Λ• T*M ⊗ E)` over a
positive-dimensional smooth compact Riemannian manifold `M` and positive-rank smooth Hermitian
complex vector bundle `E` satisfying `[P, dη] = 0` for all `η ∈ Ω•(M)` and having compact
resolvent. -/
theorem main :
    ∃ (n r : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ r)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : Nonempty M) (_ : MeasurableSpace M) (_ : BorelSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x))
      (μ : Measure M)
      (E : M → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℂ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E))
      (_ : FiberBundle (EuclideanSpace ℂ (Fin r)) E)
      (_ : VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ι : (∀ k : Fin (n + 1), BundleForm n E k) → H)
      (γ : H →L[ℂ] H)
      (act : ∀ p : ℕ, ScalarForm n M p → (H →L[ℂ] H))
      (dom : Submodule ℂ H)
      (P : dom →ₗ[ℂ] H),
      IsRiemannianVolume n μ ∧
      IsSmoothComplexVectorBundle n r E ∧
      IsSmoothHermitianBundle n r E ∧
      IsL2FormHilbertSpace n r μ ι γ act ∧
      IsDenselyDefinedClosedOdd γ P ∧
      GradedCommutesWithExactForms n act P ∧
      HasCompactResolvent P := by
  sorry

end OMA.S_mo_75991
