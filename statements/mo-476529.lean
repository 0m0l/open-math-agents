import Mathlib

open MeasureTheory

namespace OMA.S_mo_476529

/-- Even probability densities with convex `x ↦ log (p (sqrt x))` on
the nonnegative reals. Positivity gives a finite real logarithm. -/
private def InClass (p : ℝ → ℝ) : Prop :=
  Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧
    Function.Even p ∧ ConvexOn ℝ (Set.Ici 0) (fun x => Real.log (p (Real.sqrt x)))

/-- MathOverflow 476529 asks whether this class is closed under convolution. -/
theorem main :
    ∀ p q : ℝ → ℝ, InClass p → InClass q →
      InClass (fun x => ∫ y, p y * q (x - y)) := by
  sorry

end OMA.S_mo_476529
