import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory
open scoped ContDiff ENNReal Topology

namespace OMA.S_mo_477492

/-- A smooth Riemannian metric tensor on `n`-dimensional Euclidean space, represented in standard
coordinates as an entrywise smooth field of symmetric positive-definite `n × n` real matrices. -/
def IsSmoothRiemannianMetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiff ℝ ∞ (fun x => g x i j)) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), (g x).PosDef

/-- A nonempty compact embedded smooth hypersurface (without boundary) in `ℝ^n`, defined locally
around each of its points as the regular zero set of a smooth real-valued function. -/
def IsCompactEmbeddedHypersurface (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P.Nonempty ∧ IsCompact P ∧
  ∀ x ∈ P, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x ≠ 0 ∧
    U ∩ P = {y ∈ U | f y = 0}

/-- A bounded open region `Ω ⊂ ℝ^n` whose topological boundary is the hypersurface `P`. -/
def IsBoundedComplementRegion (n : ℕ) (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ frontier Ω = P

/-- Predicate that `ν` is a Euclidean unit normal vector to `P` at `x`. -/
def IsUnitNormalAt (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P ∧ ‖ν‖ = 1 ∧ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ U ∩ P = {y ∈ U | f y = 0} ∧
    ∃ c : ℝ, c ≠ 0 ∧ ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ f x w = c * inner ℝ ν w

/-- Pointwise Riemannian `(n - 1)`-volume density of a smooth hypersurface `P` at `x` with respect
to normalized Euclidean `(n - 1)`-dimensional Hausdorff measure, equal by Cramer's rule to
`√⟨ν, adj(g(x)) ν⟩ = √(det g(x) · ⟨ν, g(x)⁻¹ ν⟩)` for either Euclidean unit normal `±ν`. -/
noncomputable def hypersurfaceAreaDensity (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {s : ℝ | ∃ ν : EuclideanSpace ℝ (Fin n), IsUnitNormalAt n P x ν ∧
    s = Real.sqrt (dotProduct ν.ofLp ((g x).adjugate.mulVec ν.ofLp))}

/-- The intrinsic Riemannian `(n - 1)`-dimensional volume of a hypersurface `P ⊂ ℝ^n` induced by
the metric `g`. -/
noncomputable def riemannianHypersurfaceArea (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in P, ENNReal.ofReal (hypersurfaceAreaDensity n g P x)
    ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))

/-- The Riemannian `n`-dimensional volume of a region `Ω ⊂ ℝ^n` induced by the metric `g`. -/
noncomputable def riemannianVolume (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (Real.sqrt (g x).det) ∂volume

/-- In every dimension `n ≥ 2`, `ℝ^n` admits a smooth Riemannian metric with two non-homeomorphic
compact embedded smooth hypersurfaces `M` and `N` that have the same `(n - 1)`-dimensional volume
`ℓ > 0` and the same enclosed `n`-dimensional volume `A > 0`, and simultaneously maximize enclosed
`n`-dimensional volume among all compact embedded smooth hypersurfaces of `(n - 1)`-dimensional
volume `ℓ`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin n))) (ℓ A : ℝ),
        IsSmoothRiemannianMetric n g ∧
        0 < ℓ ∧ 0 < A ∧
        IsCompactEmbeddedHypersurface n M ∧
        IsCompactEmbeddedHypersurface n N ∧
        ¬ Nonempty (M ≃ₜ N) ∧
        IsBoundedComplementRegion n M ΩM ∧
        IsBoundedComplementRegion n N ΩN ∧
        riemannianHypersurfaceArea n g M = ENNReal.ofReal ℓ ∧
        riemannianHypersurfaceArea n g N = ENNReal.ofReal ℓ ∧
        riemannianVolume n g ΩM = ENNReal.ofReal A ∧
        riemannianVolume n g ΩN = ENNReal.ofReal A ∧
        ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
          IsCompactEmbeddedHypersurface n P →
          IsBoundedComplementRegion n P Ω →
          riemannianHypersurfaceArea n g P = ENNReal.ofReal ℓ →
          riemannianVolume n g Ω ≤ ENNReal.ofReal A := by
  sorry

end OMA.S_mo_477492
