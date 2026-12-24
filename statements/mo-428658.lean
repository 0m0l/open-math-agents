import Mathlib

/-! Source: https://mathoverflow.net/questions/428658 -/

namespace OMA.S_mo_428658

open MeasureTheory

instance (n : ℕ) : TopologicalSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  TopologicalSpace.induced Subtype.val inferInstance

instance (n : ℕ) : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _

instance (n : ℕ) : BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨rfl⟩

def entrySum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

/-- Explicit bounds for the exponential trace integrated over real orthogonal matrices with normalized Haar measure. -/
theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ)) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure],
    Real.exp (-entrySum M) ≤
      (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.val * M)) ∂μ) ∧
    (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.val * M)) ∂μ) ≤
      Real.exp (entrySum M) := by sorry

end OMA.S_mo_428658
