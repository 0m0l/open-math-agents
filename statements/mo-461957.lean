import Mathlib

/-!
# On the convergence of isometries

Source https://mathoverflow.net/questions/461957
Asked by Raz Kupferman. Credit @evnsnclr.

If isometries of a closed compact Riemannian manifold have L² displacement
from the identity at most 1/n, then for each natural k their C^k displacement
from the identity is at most C_k/n for all positive n.

The opening sentence gives compactness and a smooth manifold without boundary,
modeled on finite-dimensional Euclidean space. An isometry of (M,g) is a smooth
self-diffeomorphism whose differential preserves g. The L² displacement in
the first display uses Riemannian volume and pointwise Riemannian path distance,
with extended distance across components. The coordinate density of volume is
the square root of the determinant of the matrix of g in the chart.

The sentence allowing local charts for the C^k norm is implemented by fixing a
smooth Euclidean embedding of the target and a finite compact cover by source
chart patches. Take the supremum of the operator norms of derivatives of orders
0 through k of the embedded coordinate difference. This gives a norm defined
even for early terms whose images leave a particular source chart.
Both displays use 1/n, so the sequence starts at n = 1, encoded by m + 1.
The second display and the same-rate sentence use C_k independent of n.

Numerical control on the unit circle with its standard embedding and arclength
charts. For rotations by 1/(sqrt(2π)n), sampled 256 arclength points at
n = 1, 2, 10, 100. Quadrature gave n times the L² displacement equal to 1
at each n. For k = 0 through 4 the sampled C^k maxima agreed with the chord
length 2 sin(1/(2 sqrt(2π)n)), and n times each maximum was at most 1/sqrt(2π)
to numerical tolerance.
-/

namespace OMA.S_mo_461957

open Bundle Manifold MeasureTheory
open scoped Bundle ContDiff ENNReal Manifold NNReal

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev SmoothMetric (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold 𝓘(ℝ, Model d) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Model d) ∞ (Model d)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Model d) x)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold 𝓘(ℝ, Model d) ∞ M]

noncomputable def volumeDensity (g : SmoothMetric d M) (a : M) (y : Model d) : ℝ≥0∞ :=
  let I := 𝓘(ℝ, Model d)
  let φ := chartAt (Model d) a
  let D := mfderiv I I φ.symm y
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let G : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦ g.inner (φ.symm y) (D (b i)) (D (b j))
  ENNReal.ofReal (Real.sqrt G.det)

def IsMetricVolume [MeasurableSpace M] (g : SmoothMetric d M) (μ : Measure M) : Prop :=
  ∀ a : M, let φ := chartAt (Model d) a
    Measure.map φ (μ.restrict φ.source) =
      (volume.restrict φ.target).withDensity (volumeDensity g a)

def PreservesMetric (g : SmoothMetric d M)
    (f : M ≃ₘ⟮𝓘(ℝ, Model d), 𝓘(ℝ, Model d)⟯ M) : Prop :=
  ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, Model d) x),
    g.inner (f x) (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) f x v)
      (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) f x w) = g.inner x v w

noncomputable def l2Displacement [MeasurableSpace M] (g : SmoothMetric d M)
    (μ : Measure M) (f : M → M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Model d) x) :=
    ⟨g.toRiemannianMetric⟩
  (∫⁻ x, riemannianEDist 𝓘(ℝ, Model d) (f x) x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)

structure ChartCover (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model d) M] where
  size : ℕ
  center : Fin size → M
  patch : Fin size → Set M
  compact : ∀ i, IsCompact (patch i)
  subset_source : ∀ i, patch i ⊆ (chartAt (Model d) (center i)).source
  covers : ∀ x, ∃ i, x ∈ interior (patch i)

noncomputable def ckDisplacement {p : ℕ} (A : ChartCover d M) (e : M → Model p)
    (k : ℕ) (f : M → M) : ℝ≥0∞ :=
  ⨆ (i : Fin A.size) (j : Fin (k + 1)) (x : A.patch i),
    let φ := chartAt (Model d) (A.center i)
    ‖iteratedFDeriv ℝ (j : ℕ) (fun y ↦ e (f (φ.symm y)) - e (φ.symm y)) (φ x)‖ₑ

theorem main :
    ∀ [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M],
    ∀ (g : SmoothMetric d M) (μ : Measure M), IsMetricVolume g μ →
    ∀ (A : ChartCover d M) (p : ℕ) (e : M → Model p),
      ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model p) ∞ e →
      Topology.IsEmbedding e →
      (∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model p) e x)) →
    ∀ (f : ℕ → (M ≃ₘ⟮𝓘(ℝ, Model d), 𝓘(ℝ, Model d)⟯ M)),
      (∀ m, PreservesMetric g (f m)) →
      (∀ m, l2Displacement g μ (f m) ≤ 1 / ((m + 1 : ℕ) : ℝ≥0∞)) →
      ∀ k : ℕ, ∃ C : ℝ≥0, ∀ m,
        ckDisplacement A e k (f m) ≤ (C : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) := by
  sorry

end OMA.S_mo_461957
