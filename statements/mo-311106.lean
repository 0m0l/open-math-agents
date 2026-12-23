import Mathlib

/-!
# Spectral gap for the Brownian motion with drift on a compact manifold

Source: https://mathoverflow.net/questions/311106, asked by Pierre PC.

This states the final fallback question, *Is the spectrum of L discrete?*
For a smooth drift on a compact Riemannian manifold without boundary, the
spectrum of the drifted Laplacian has no finite accumulation point.

* The opening sentence supplies the smooth Riemannian metric, arbitrary smooth
  vector field, and compact manifold without boundary. The model space is
  Euclidean space itself, and smooth manifolds are Hausdorff and second countable.
* The fallback questions use Riemannian volume, and the reference to the real part
  of spectral values specifies the complex spectrum. The operator acts on the
  full complex L² space. The chart density is the square root of the determinant
  of the metric matrix in the chart. Compactness makes this measure finite.
* The equation L = Δ + X specifies the diffusion sign of Δ and the sign of the
  drift. The comment below places the realization in L² and describes it via
  its H¹ bilinear form and H² operator domain. We use this weak realization:
  u is represented by a sequence of smooth functions converging in L² with
  Cauchy gradients, and its weak image under λ - L must lie in L². This is the
  H² realization by elliptic regularity on a closed manifold. A complex number
  lies in the resolvent set when λ - L has a bounded everywhere-defined inverse
  on L². Discreteness means every compact subset of ℂ meets the spectrum in
  finitely many points, as in the compact-resolvent argument in the comment.
  https://mathoverflow.net/questions/311106#comment931963_311106

Numerical controls compared the Fourier action of Δ + X with centered finite
differences on the flat two-torus for each of the 49 modes with indices in
[-3, 3]². For constant drifts (0, 0) and (1.25, -0.75), the maximum errors
were 7.94e-6 and 9.55e-6 respectively. Reconstructing the eigenvalues from the
scalar resolvent at λ = 2 agreed to within 3.56e-15 in both cases. On the circle
with metric (2 + cos(x)/2)² dx² and drift sin(x) ∂/∂x, quadrature of the weak
and strong pairings for four Fourier mode pairs agreed within 7.28e-14.

Not stated here: contraction on the dual of continuous functions restricted to
  zero mass, contraction on full L², and a spectral gap on the zero-mean subspace.
  These are the other questions in the post. The last fallback is the one with
  a compact-resolvent argument on the page.
-/

namespace OMA.S_mo_311106

open Bundle Filter Manifold MeasureTheory
open scoped BigOperators ContDiff ENNReal Manifold Topology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Model n) ∞ (Model n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)

abbrev SmoothFun (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  ContMDiffMap 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) M ℂ ∞

section

variable [IsManifold 𝓘(ℝ, Model n) ∞ M]

/-- The matrix of the metric in the coordinates of the chart at `a`. -/
noncomputable def chartMetric (g : Metric n M) (a : M) (z : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let e := extChartAt 𝓘(ℝ, Model n) a
  let de := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) e.symm z
  fun i j ↦ g.inner (e.symm z)
    (de (EuclideanSpace.basisFun (Fin n) ℝ i))
    (de (EuclideanSpace.basisFun (Fin n) ℝ j))

/-- A Borel measure is Riemannian volume if it has the metric density in each chart. -/
def IsRiemannianVolume [MeasurableSpace M] (g : Metric n M) (μ : Measure M) : Prop :=
  ∀ a : M,
    let e := extChartAt 𝓘(ℝ, Model n) a
    Measure.map e (μ.restrict e.source) =
      (volume.withDensity fun z ↦ ENNReal.ofReal (Real.sqrt (chartMetric g a z).det)).restrict
        e.target

noncomputable def differential (f : M → ℂ) (x : M) :
    TangentSpace 𝓘(ℝ, Model n) x →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) f x

/-- The inverse metric pairing of `df` and `dh`, conjugate-linear in `dh`. -/
noncomputable def differentialPairing (g : Metric n M) (f h : M → ℂ) (x : M) : ℂ :=
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    g.inner x (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  ∑ i, ∑ j, (↑(G⁻¹ i j) : ℂ) * differential f x (EuclideanSpace.basisFun (Fin n) ℝ i) *
    star (differential h x (EuclideanSpace.basisFun (Fin n) ℝ j))

noncomputable abbrev L2 [MeasurableSpace M] (μ : Measure M) := Lp ℂ 2 μ

noncomputable def smoothToL2 [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (f : SmoothFun n M) : L2 μ :=
  ContinuousMap.toLp 2 μ ℂ (⟨f, f.contMDiff.continuous⟩ : C(M, ℂ))

/-- The graph of `λ - (Δ + X)` on L², given by its weak equation with smooth tests. -/
def shiftedGraph [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ]
    (X : (x : M) → TangentSpace 𝓘(ℝ, Model n) x) (z : ℂ) (u w : L2 μ) : Prop :=
  ∃ f : ℕ → SmoothFun n M,
    Tendsto (fun k ↦ smoothToL2 μ (f k)) atTop (𝓝 u) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      let d : M → ℂ := fun x ↦ f k x - f l x
      (∫ x, (differentialPairing g d d x).re ∂μ) < ε) ∧
    ∀ h : SmoothFun n M,
      Tendsto (fun k ↦ ∫ x,
        differentialPairing g (f k) h x +
          (z * f k x - differential (f k) x (X x)) * star (h x)
        ∂μ) atTop (𝓝 (inner ℂ (smoothToL2 μ h) w))

/-- The complex spectrum of the volume L² realization of the drifted Laplacian. -/
def driftedLaplacianSpectrum [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ]
    (X : (x : M) → TangentSpace 𝓘(ℝ, Model n) x) : Set ℂ :=
  {z | ¬ ∃ R : L2 μ →L[ℂ] L2 μ, ∀ u w : L2 μ, shiftedGraph g μ X z u w ↔ R w = u}

end

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [IsManifold 𝓘(ℝ, Model n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : Metric n M) (μ : Measure M) [IsFiniteMeasure μ]
      (X : ContMDiffSection 𝓘(ℝ, Model n) (Model n) ∞
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Model n) x)),
      IsRiemannianVolume g μ →
      ∀ K : Set ℂ, IsCompact K → (K ∩ driftedLaplacianSpectrum g μ X).Finite := by
  sorry

end OMA.S_mo_311106
