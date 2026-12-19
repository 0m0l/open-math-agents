import Mathlib
/-! # Upper bound for the mean translated overlap of a convex body
https://mathoverflow.net/questions/361446 -/
namespace OMA.S_mo_361446
open MeasureTheory Set
open scoped ENNReal
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def omega (n : ℕ) : ℝ≥0∞ := volume (Metric.closedBall (0 : E n) 1)
noncomputable def tau {n : ℕ} (C : Set (E n)) : ℝ≥0∞ :=
  (∫⁻ x in Metric.closedBall (0 : E n) 1, volume (C ∩ ((x + ·) '' C)) / volume C) / omega n
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ C : Set (E n), Bornology.IsBounded C → Convex ℝ C →
    (interior C).Nonempty → IsClosed C → tau C ≤ min 1 (volume C / omega n) := by sorry
end OMA.S_mo_361446
