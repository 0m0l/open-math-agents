import Mathlib

namespace OMA.S_mo_323723

open Bundle Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, Coordinates n)
abbrev ModelFiber (k : ℕ) := Fin k → ℂ
noncomputable abbrev Tangent {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] :=
  TangentSpace (Model n) (M := M)

section Metric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

noncomputable def metricMatrix (g : ContMDiffRiemannianMetric (Model n) ∞
    (Coordinates n) (Tangent (n := n) (M := M))) (a x : M) : Matrix (Fin n) (Fin n) ℝ :=
  let v := (trivializationAt (Coordinates n) (Tangent (n := n) (M := M)) a).symmL ℝ x
  fun i j => g.inner x (v (EuclideanSpace.basisFun (Fin n) ℝ i))
    (v (EuclideanSpace.basisFun (Fin n) ℝ j))

def IsRiemannianVolume [MeasurableSpace M]
    (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
    (μ : Measure M) : Prop :=
  ∀ a : M, let c := chartAt (Coordinates n) a
    Measure.map c (μ.restrict c.source) =
      (volume.restrict c.target).withDensity
        (fun z => ENNReal.ofReal (Real.sqrt (metricMatrix g a (c.symm z)).det))

end Metric

section Connection

variable {n k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {E : M → Type} [TopologicalSpace (TotalSpace (ModelFiber k) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [∀ x, InnerProductSpace ℂ (E x)]
  [FiberBundle (ModelFiber k) E] [VectorBundle ℝ (ModelFiber k) E]

noncomputable abbrev Connection := CovariantDerivative (Model n) (ModelFiber k) E

def SmoothSection (s : ∀ x, E x) : Prop :=
  ContMDiff (Model n) ((Model n).prod 𝓘(ℝ, ModelFiber k)) ∞
    (fun x => TotalSpace.mk' (ModelFiber k) x (s x))

def TestSection (s : ∀ x, E x) : Prop :=
  SmoothSection (n := n) (k := k) s ∧ IsCompact (closure {x | s x ≠ 0})

def IsHermitianConnection (cov : Connection (n := n) (k := k) (E := E)) : Prop :=
  ∀ (s r : ∀ x, E x), SmoothSection (n := n) (k := k) s →
    SmoothSection (n := n) (k := k) r →
    ∀ (x : M) (v : Tangent (n := n) x),
      cov (fun z => Complex.I • s z) x v = Complex.I • cov s x v ∧
      mfderiv (Model n) 𝓘(ℝ, ℂ) (fun z => inner ℂ (s z) (r z)) x v =
        inner ℂ (cov s x v) (r x) + inner ℂ (s x) (cov r x v)

abbrev Kernel (E : M → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] := ℝ → (x y : M) → E x →L[ℂ] E y

def SmoothKernel [VectorBundle ℂ (ModelFiber k) E] (h : Kernel E) : Prop :=
  ∀ a b : M,
    let e := trivializationAt (ModelFiber k) E a
    let f := trivializationAt (ModelFiber k) E b
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((Model n).prod (Model n)))
      𝓘(ℝ, ModelFiber k →L[ℂ] ModelFiber k) ∞
      (fun p : ℝ × M × M =>
        (f.continuousLinearMapAt ℂ p.2.2).comp
          ((h p.1 p.2.1 p.2.2).comp (e.symmL ℂ p.2.1)))
      (Set.Ioi 0 ×ˢ (e.baseSet ×ˢ f.baseSet))

variable [IsManifold (Model n) ∞ M] [MeasurableSpace M]

noncomputable def energyDensity
    (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
    (cov : Connection (n := n) (k := k) (E := E))
    (s r : ∀ x, E x) (x : M) : ℝ :=
  let v := (trivializationAt (Coordinates n) (Tangent (n := n) (M := M)) x).symmL ℝ x
  let basis := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i, ∑ j, ((metricMatrix g x x)⁻¹) i j *
    (inner ℂ (cov s x (v (basis i))) (cov r x (v (basis j)))).re

noncomputable def l2Sq (μ : Measure M) (s : ∀ x, E x) : ℝ≥0∞ :=
  ∫⁻ x, ‖s x‖ₑ ^ 2 ∂μ

noncomputable def energySq
    (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
    (cov : Connection (n := n) (k := k) (E := E)) (μ : Measure M)
    (s : ∀ x, E x) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (energyDensity g cov s s x) ∂μ

/-- Membership in the closed Friedrichs form domain for a smooth section. -/
def InFormDomain
    (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
    (cov : Connection (n := n) (k := k) (E := E)) (μ : Measure M)
    (s : ∀ x, E x) : Prop :=
  l2Sq μ s < ⊤ ∧ energySq g cov μ s < ⊤ ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ∀ x, E x, TestSection (n := n) (k := k) r ∧
      l2Sq μ (s - r) + energySq g cov μ (s - r) < ε

/-- The integral of the kernel against test data solves the strong L² evolution
for the operator associated to the closed connection energy form. -/
def IsFriedrichsHeatKernel [VectorBundle ℂ (ModelFiber k) E]
    (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
    (cov : Connection (n := n) (k := k) (E := E)) (μ : Measure M) (h : Kernel E) : Prop :=
  SmoothKernel (n := n) (k := k) h ∧
  ∀ s : ∀ x, E x, TestSection (n := n) (k := k) s →
    let u := fun (t : ℝ) (y : M) => ∫ x, h t x y (s x) ∂μ
    Tendsto (fun t => l2Sq μ (u t - s)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ t > (0 : ℝ),
      let w := fun y : M => deriv (fun r => u r y) t
      SmoothSection (n := n) (k := k) (u t) ∧ InFormDomain g cov μ (u t) ∧
      SmoothSection (n := n) (k := k) w ∧ l2Sq μ w < ⊤ ∧
      Tendsto (fun r => l2Sq μ ((r - t)⁻¹ • (u r - u t) - w)) (𝓝[≠] t) (𝓝 0) ∧
      ∀ q : ∀ x, E x, TestSection (n := n) (k := k) q →
        (∫ x, (inner ℂ (w x) (q x)).re ∂μ) = -(∫ x, energyDensity g cov (u t) q x ∂μ)

end Connection

/--
Source https://mathoverflow.net/questions/323723, asked by Alex M.

Does there exist a Riemannian manifold with a Hermitian bundle and Hermitian connection
whose heat kernel is the zero map from the source fiber to the target fiber at some
positive time and some pair of points?

The opening sentence, beginning with ‘Let M be a Riemannian manifold’, uses the
smooth, finite-dimensional, Hausdorff, second-countable manifold convention with no
boundary. The sentence beginning with ‘I know that the answer is negative’ compares
with nonvanishing for the ordinary Laplace–Beltrami kernel, indicating a connected base.
The sentence beginning with ‘I am mostly interested’ singles out a complex line, and
the formulation requires positive bundle rank. The Hermitian bundle in the opening
sentence is a smooth complex vector bundle with smooth fiber inner products. The real
and complex inner products share the same norm.
The opening paragraph specifies the Friedrichs extension and the direction from source to
target. The operator is represented by its closed form, the closure of the connection
energy on compactly supported smooth sections. The weak identity uses the real part of the
Hermitian inner product, which suffices because the test sections include their multiples
by the imaginary unit. The kernel acts by integration over the source against Riemannian
volume.

Not stated here: vanishing on an open target set at a fixed time and source point is the
separate second question. The preferred complex line is included in the general
existential claim.

Numerical control on the circle of length 2π at t = 1, x = 0, using Fourier modes
−16 through 15. For d + i a dθ, at the antipode the kernel magnitudes were about
0.0478461 for a = 0 and 9.2e−18 for a = 1/2. At y = π/2, the latter magnitude was
about 0.151135. These check pointwise cancellation against nonzero values.
-/
theorem main :
    ∃ (n k : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Coordinates n) M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (_ : IsManifold (Model n) ∞ M)
      (g : ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (Tangent (n := n) (M := M)))
      (E : M → Type) (_ : TopologicalSpace (TotalSpace (ModelFiber k) E))
      (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : ∀ x, InnerProductSpace ℂ (E x)) (_ : ∀ x, IsScalarTower ℝ ℂ (E x))
      (_ : FiberBundle (ModelFiber k) E) (_ : VectorBundle ℝ (ModelFiber k) E)
      (_ : VectorBundle ℂ (ModelFiber k) E)
      (_ : ContMDiffVectorBundle ∞ (ModelFiber k) E (Model n))
      (_ : IsContMDiffRiemannianBundle (Model n) ∞ (ModelFiber k) E)
      (cov : Connection (n := n) (k := k) (E := E))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞),
      letI : MeasurableSpace M := borel M
      ∃ (μ : Measure M) (h : Kernel E) (t : ℝ) (x y : M),
        0 < k ∧ IsRiemannianVolume g μ ∧ IsHermitianConnection cov ∧
          IsFriedrichsHeatKernel g cov μ h ∧ 0 < t ∧ h t x y = 0 := by
  sorry

end OMA.S_mo_323723
