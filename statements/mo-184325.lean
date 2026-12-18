import Mathlib

namespace OMA.S_mo_184325

open MeasureTheory
open scoped ContDiff

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev H (n : ℕ) := Lp ℂ 2 (volume : Measure (X n))

/-- The maximal distributional graph of the j-th magnetic derivative. -/
def magneticGraph {n : ℕ} (j : Fin n) (A : X n → ℝ) (u v : H n) : Prop :=
  ∀ φ : X n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, v x * φ x) =
      Complex.I * (∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single j 1)) -
        ∫ x, (A x : ℂ) * u x * φ x

theorem main : ∀ (n : ℕ) (j : Fin n) (A : X n → ℝ),
    (∀ K : Set (X n), IsCompact K → MemLp A 2 (volume.restrict K)) →
    ∃ T : H n →ₗ.[ℂ] H n, IsSelfAdjoint T ∧
      ∀ u v : H n, (u, v) ∈ T.graph ↔ magneticGraph j A u v := by sorry

end OMA.S_mo_184325
