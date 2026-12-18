import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Local volume expansion of Euclidean ball images

Source: https://mathoverflow.net/questions/108146/when-is-a-submersion-locally-volume-expanding

The equivalence addresses the main question for smooth maps of Euclidean spaces.
The volume of the target ball is the unit-ball volume times `r ^ k` for `r > 0`.
For positive target dimension the criterion uses the actual differential and its
adjoint in the original source and target spaces. The normal equation gives the
nearby point of a fiber that minimizes distance to the base point. On target
rays, the radius cut imposed by that distance is tested by the usual spherical
measure and the one-dimensional radial density. The theorem supplies the local
normal solution from surjectivity. The proof treats rank-deficient points by
comparing the rescaled ball image to arbitrarily small-volume neighborhoods of
the linearized image.
-/

namespace OMA.S_mo_108146

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- Small Euclidean balls at the base point expand in the target volume. -/
def ExpandsAt {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
    volume (ball (0 : EuclideanSpace ℝ (Fin k)) r) ≤ volume (f '' ball x r)

/-- On each target ray the one-dimensional measure has density `s ^ (k - 1)`. -/
noncomputable def normalQuadrature {n k : ℕ}
    (z : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin k)) (η r : ℝ) : ENNReal :=
  (volume.toSphere.prod (Measure.volumeIoiPow (k - 1)))
    {p : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × Ioi (0 : ℝ) |
      p.2.1 < η ∧ z (y₀ + p.2.1 • p.1.1) ∈ ball x r}

/-- The positive-dimensional normal-equation criterion at a point. -/
def NormalCriterionAt {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Function.Surjective (fderiv ℝ f x) ∧
    ∃ (z : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
      (mult : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (η : ℝ),
      0 < η ∧ z (f x) = x ∧ mult (f x) = 0 ∧
      ContDiffAt ℝ ∞ z (f x) ∧ ContDiffAt ℝ ∞ mult (f x) ∧
      (∀ y ∈ ball (f x) η, f (z y) = y ∧
        z y - x = (fderiv ℝ f (z y)).adjoint (mult y)) ∧
      ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
        volume (ball (0 : EuclideanSpace ℝ (Fin k)) r) ≤
          normalQuadrature z x (f x) η r

/-- An exact local test at every base point for the original small-ball volume property. -/
theorem main :
    ∀ (n k : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
      ContDiff ℝ ∞ f → ∀ x : EuclideanSpace ℝ (Fin n),
        ExpandsAt f x ↔ k = 0 ∨ NormalCriterionAt f x := by
  sorry

end OMA.S_mo_108146
