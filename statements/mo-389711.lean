import Mathlib
/-! # Existence of uniformly bounded Darboux chart
https://mathoverflow.net/questions/389711

Counterexample on the standard unit-period flat Kähler two-torus. In dimension two the symplectic volume is area. A Darboux chart preserves the area of each measurable subset of its domain (change of variables). We rule out even such an area embedding, before imposing derivative bounds. -/
namespace OMA.S_mo_389711
open MeasureTheory Metric
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
theorem main : ∀ p : Torus, ¬ ∃ f : Plane → Torus,
    f 0 = p ∧ Set.InjOn f (ball 0 1) ∧
    ∀ s : Set Plane, MeasurableSet s → s ⊆ ball 0 1 → volume (f '' s) = volume s := by sorry
end OMA.S_mo_389711
