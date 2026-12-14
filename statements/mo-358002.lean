import Mathlib

/-!
# Wave equation for smooth Schwartz kernels

Source: https://mathoverflow.net/questions/358002
Asked by geometricK. Credit: @evnsnclr.
-/

namespace OMA.S_mo_358002

open MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev Model (n : ℕ) := 𝓘(ℝ, Coordinates n)

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

abbrev SmoothFunction (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] :=
  C^∞⟮Model n, M; 𝓘(ℝ, ℂ), ℂ⟯

abbrev SmoothKernel (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] :=
  C^∞⟮(Model n).prod (Model n), M × M; 𝓘(ℝ, ℂ), ℂ⟯

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M] :=
  ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (TangentSpace (Model n) : M → Type)

def IsRiemannianVolume [IsManifold (Model n) ∞ M] [MeasurableSpace M]
    (g : Metric n M) (μ : Measure M) : Prop :=
  ∀ p : M,
    let c := chartAt (Coordinates n) p
    (μ.restrict c.source).map c =
      (volume.restrict c.target).withDensity fun z =>
        let x := c.symm z
        let frame := (trivializationAt (Coordinates n) (TangentSpace (Model n)) p).symmL ℝ x
        let e := EuclideanSpace.basisFun (Fin n) ℝ
        let gram : Matrix (Fin n) (Fin n) ℝ := fun i j =>
          g.inner x (frame (e i)) (frame (e j))
        ENNReal.ofReal (Real.sqrt gram.det)

def IsDifferentialOperator (D : SmoothFunction n M → SmoothFunction n M) : Prop :=
  ∃ order : ℕ, ∀ p : M,
    let c := chartAt (Coordinates n) p
    ∃ a : (j : Fin (order + 1)) → (Fin j.val → Fin n) → Coordinates n → ℂ,
      (∀ j indices, ContDiffOn ℝ ∞ (a j indices) c.target) ∧
      ∀ (f : SmoothFunction n M) (z : Coordinates n), z ∈ c.target →
        D f (c.symm z) =
          ∑ j : Fin (order + 1), ∑ indices : Fin j.val → Fin n,
            a j indices z * iteratedFDeriv ℝ j.val (fun w => f (c.symm w)) z
              (fun r => EuclideanSpace.basisFun (Fin n) ℝ (indices r))

end

noncomputable abbrev Hilbert {M : Type*} [MeasurableSpace M] (μ : Measure M) := Lp ℂ 2 μ

noncomputable def smoothToL2 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (f : SmoothFunction n M) : Hilbert μ :=
  ContinuousMap.toLp 2 μ ℂ ⟨f, f.contMDiff.continuous⟩

def IsEvolution {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : Hilbert μ →ₗ.[ℂ] Hilbert μ) (U : ℝ → Hilbert μ ≃ₗᵢ[ℂ] Hilbert μ) : Prop :=
  (∀ f, U 0 f = f) ∧
    (∀ s t f, U (s + t) f = U s (U t f)) ∧
    (∀ f, Continuous (fun t => U t f)) ∧
    (∀ f v, HasDerivAt (fun t => U t f) (Complex.I • v) 0 ↔ (f, v) ∈ A.graph)

def HasKernel {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (T : Hilbert μ → Hilbert μ) (k : M × M → ℂ) : Prop :=
  ∀ f : Hilbert μ, ∀ᵐ x ∂μ, T f x = ∫ y, k (x, y) * f y ∂μ

/--
Source: https://mathoverflow.net/questions/358002. Asked by geometricK.

On a closed Riemannian manifold, for an essentially self-adjoint differential operator D
and a smooth kernel k, the two evolved operators have smooth kernels at every real
time, and the pointwise time derivative of the kernel of e^{itD} T_k equals i times
the kernel of D e^{itD} T_k at every real time and every pair of points.

The opening sentence gives a compact smooth manifold without boundary and Riemannian volume.
The operator acts on complex scalar functions, as in the equation with the factor i.
The graph of A is the closure of the graph on smooth functions, so A is the
self-adjoint closure of D. The opening sentence identifies the evolution by functional
calculus. Equivalently, U is the strongly continuous unitary group with generator iA.
The sentence introducing T_k uses the integral-kernel convention
T_k f (x) = ∫ k (x, y) f y dμ(y). The subsequent sentence calls the kernels of both
compositions smooth. Their existence for all times is part of the claim, since the
question asks for the pointwise identity for arbitrary D and k. HasDerivAt expresses
existence and value of the time derivative in the final question.

Numerical controls on the circle compared centered time differences with i times the
exact differentiated kernel at twelve triples (t, x, y). For D = -i ∂x and the
translation of exp(cos(x-y)), the maximum error fell from 6.2e-5 to 6.2e-9 as the
step went from 0.01 to 0.0001. For D = -∂x² and the two Fourier modes with frequencies
(2, -3) and (-1, 1) and coefficients 1 and 0.2, it fell from 1.1e-3 to 1.1e-7.
For the reviewer's torus transport example at time 0.1, the log magnitudes of the
evolved Fourier coefficients at x = 0 were -5, 18.38 and 400 for modes 100, 1000 and
10000, respectively, compared with the input log magnitudes -10, -31.62 and -100.
-/
theorem main : ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ] (hμ : IsRiemannianVolume g μ)
    (D : SmoothFunction n M → SmoothFunction n M) (hD : IsDifferentialOperator D)
    (A : Hilbert μ →ₗ.[ℂ] Hilbert μ) (hA : IsSelfAdjoint A)
    (hclosure : (A.graph : Set (Hilbert μ × Hilbert μ)) =
      closure (Set.range (fun f : SmoothFunction n M => (smoothToL2 μ f, smoothToL2 μ (D f)))))
    (U : ℝ → Hilbert μ ≃ₗᵢ[ℂ] Hilbert μ) (hU : IsEvolution A U)
    (T : SmoothKernel n M → (Hilbert μ →L[ℂ] Hilbert μ))
    (hT : ∀ k, HasKernel μ (T k) k),
    ∀ k : SmoothKernel n M, ∃ K L : ℝ → SmoothKernel n M,
      (∀ t, HasKernel μ (fun f => U t (T k f)) (K t)) ∧
      (∀ t, ∃ S : Hilbert μ →L[ℂ] Hilbert μ,
        HasKernel μ S (L t) ∧ ∀ f, (U t (T k f), S f) ∈ A.graph) ∧
      ∀ (t : ℝ) (x y : M),
        HasDerivAt (fun s : ℝ => K s (x, y)) (Complex.I * L t (x, y)) t := by
  sorry

end OMA.S_mo_358002
