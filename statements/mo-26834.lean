import Mathlib

/-!
# Do there exist Markov partitions with (nearly) uniform Riemannian measures?
-/

namespace OMA.S_mo_26834

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

section

variable {d : ℕ} {M : Type} [EMetricSpace M] [ChartedSpace (E d) M]

abbrev Diffeomorphism :=
  M ≃ₘ^1⟮𝓘(ℝ, E d), 𝓘(ℝ, E d)⟯ M

variable [IsManifold 𝓘(ℝ, E d) 1 M]

abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E d) ∞ (E d)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, E d) x)

noncomputable def tangentNorm (g : SmoothMetric (d := d) (M := M))
    (x : M) (v : TangentSpace 𝓘(ℝ, E d) x) : ℝ :=
  Real.sqrt (g.inner x v v)

def IsAnosov (g : SmoothMetric (d := d) (M := M)) (T : Diffeomorphism (d := d) (M := M)) : Prop :=
  ∃ P : ∀ x : M, TangentSpace 𝓘(ℝ, E d) x →L[ℝ] TangentSpace 𝓘(ℝ, E d) x,
    Continuous (fun z : TangentBundle 𝓘(ℝ, E d) M ↦
      Bundle.TotalSpace.mk' (E d) z.1 (P z.1 z.2)) ∧
    (∀ x v, P x (P x v) = P x v) ∧
    (∀ x v,
      let D := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) (T : M → M) x
      P (T x) (D v) = D (P x v)) ∧
    ∃ (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E d) x), P x v = v →
        let f := (T : M → M)^[k]
        tangentNorm g (f x) (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) f x v)
          ≤ C * ρ ^ k * tangentNorm g x v) ∧
      (∀ (k : ℕ) (x : M) (v : TangentSpace 𝓘(ℝ, E d) x), P x v = 0 →
        let f := (T.symm : M → M)^[k]
        tangentNorm g (f x) (mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) f x v)
          ≤ C * ρ ^ k * tangentNorm g x v)

def plaque (f : M → M) (ε : ℝ≥0∞) (x : M) : Set M :=
  {y | ∀ k : ℕ, edist (f^[k] x) (f^[k] y) ≤ ε}

def IsMarkovPartition {n : ℕ} (T : Diffeomorphism (d := d) (M := M)) (R : Fin n → Set M) : Prop :=
  ∃ ε δ : ℝ≥0∞, 0 < δ ∧ δ ≤ ε ∧ ε < ⊤ ∧
    let S := plaque (T : M → M) ε
    let U := plaque (T.symm : M → M) ε
    (∀ x y, y ∈ plaque (T : M → M) (ε + ε) x →
      y ∈ plaque (T.symm : M → M) (ε + ε) x → x = y) ∧
    (∀ x y, edist x y < δ → ∃! z, z ∈ S x ∩ U y) ∧
    (⋃ j, R j) = univ ∧
    (∀ j, (R j).Nonempty ∧ closure (interior (R j)) = R j ∧
      ∀ x ∈ R j, ∀ y ∈ R j, edist x y < δ ∧ S x ∩ U y ⊆ R j) ∧
    (∀ i j, i ≠ j → Disjoint (interior (R i)) (interior (R j))) ∧
    (∀ i j x, x ∈ interior (R i) → T x ∈ interior (R j) →
      (T : M → M) '' (S x ∩ R i) ⊆ S (T x) ∩ R j ∧
      (T.symm : M → M) '' (U (T x) ∩ R j) ⊆ U x ∩ R i)

noncomputable def chartDensity (g : SmoothMetric (d := d) (M := M))
    (x : M) (u : E d) : ℝ≥0∞ :=
  let c := ((chartAt (E d) x).symm : E d → M)
  let D := mfderiv 𝓘(ℝ, E d) 𝓘(ℝ, E d) c u
  let basis := EuclideanSpace.basisFun (Fin d) ℝ
  let gram : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦ g.inner (c u) (D (basis i)) (D (basis j))
  ENNReal.ofReal (Real.sqrt gram.det)

def IsRiemannianVolume [MeasurableSpace M] (g : SmoothMetric (d := d) (M := M))
    (μ : Measure M) : Prop :=
  ∀ (x : M) (A : Set M), MeasurableSet A → A ⊆ (chartAt (E d) x).source →
    μ A = (volume.withDensity (chartDensity g x)) ((chartAt (E d) x) '' A)

end

/--
Source: https://mathoverflow.net/questions/26834
Asker: Steve Huntsman
Settlement of the existential part: https://mathoverflow.net/questions/26834#comment-57160

The exact existential part asks whether some compact finite-dimensional Riemannian manifold
and Anosov diffeomorphism admit a Markov partition whose rectangles all have normalized
Riemannian volume 1/n. The word *ever* permits the metric to be chosen along with the
manifold and map. Gogolev's comment gives the local change of metric, and his follow-up
explains why changing the metric preserves the Anosov property.

The phrase *nontrivial uniform measure* means n > 1. The Anosov diffeomorphisms in the
question, which mentions hyperbolic toral automorphisms, are understood in positive
dimension, with a smooth manifold without boundary and a C¹ diffeomorphism. A continuous
projection on the tangent bundle encodes the invariant stable and unstable splitting.
The volume in the sentence defining v is Borel measure given in coordinates by the square
root of the Gram determinant, divided by the total volume.

For the Markov partition linked in the question, we use proper rectangles with disjoint
interiors, local stable and unstable plaques, and the two Markov inclusions on interiors.
Closeness for the plaques is measured by an extended metric inducing the manifold topology.
The plaques use forward and backward orbit distances at a scale below expansivity.
The smooth Riemannian tensor determines volume and tangent norms.

Numerical controls used the five-rectangle cat-map partition and its thirteen-rectangle
one-step refinement from Huntsman, https://arxiv.org/abs/1009.2127, Section V.
Using the reported relative areas, we added the difference from the largest area to each
rectangle and compared the normalized masses with 1/5 and 1/13. The maximum absolute
errors were below 3 × 10⁻¹⁷. This checks the mass calculation.

Not stated here: The exact universal question with a prescribed Riemannian metric remains
unresolved in the thread. The approximate questions leave the mode of convergence open.
-/
theorem main :
    ∃ d : ℕ, 0 < d ∧
      ∃ (M : Type) (_ : EMetricSpace M) (_ : ChartedSpace (E d) M)
        (_ : CompactSpace M) (_ : IsManifold 𝓘(ℝ, E d) ∞ M),
        letI : MeasurableSpace M := borel M
        ∃ (g : SmoothMetric (d := d) (M := M)) (T : Diffeomorphism (d := d) (M := M))
          (μ : Measure M) (n : ℕ) (R : Fin n → Set M),
          IsAnosov g T ∧ IsRiemannianVolume g μ ∧ 0 < μ univ ∧ μ univ < ⊤ ∧
          1 < n ∧ IsMarkovPartition T R ∧
          ∀ j, μ (R j) / μ univ = (n : ℝ≥0∞)⁻¹ := by
  sorry

end OMA.S_mo_26834
