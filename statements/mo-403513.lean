import Mathlib

/-! Source: https://mathoverflow.net/questions/403513 -/

namespace OMA.S_mo_403513

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

/-- Probability kernels on standard Borel spaces are the laws of jointly measurable random variables with an auxiliary uniform input. The laws do not determine how different variables are coupled. -/
theorem main : (∀ {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] [Nonempty X]
  [StandardBorelSpace X],
  ∀ κ : Kernel Y X, IsMarkovKernel κ ↔
    ∃ f : Y → I → X, Measurable f ∧ Measurable (uncurry f) ∧
      ∀ y, Measure.map (f y) volume = κ y) ∧
(∃ (μ : Measure Bool) (f g : Bool → Bool → ℝ),
  IsProbabilityMeasure μ ∧ Measurable (uncurry f) ∧ Measurable (uncurry g) ∧
  (∀ y, Measure.map (f y) μ = Measure.map (g y) μ) ∧
  Measure.map (fun x => (f false x, f true x)) μ ≠
    Measure.map (fun x => (g false x, g true x)) μ) := by sorry

end OMA.S_mo_403513
