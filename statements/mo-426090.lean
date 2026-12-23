import Mathlib
/-! # A sufficient condition for convergence of expected occupation averages
https://mathoverflow.net/questions/426090

The holding condition is stated directly in terms of the one-time laws under the starting measure. Only positive times enter the assertion; the process on the real line may be extended constantly to negative times. -/
namespace OMA.S_mo_426090
open MeasureTheory Filter Set
open scoped Topology
 theorem main : ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ → Ω → E) (x : E), Measurable (Function.uncurry X) → Tendsto (fun s => P.real {ω | X s ω ≠ x}) (𝓝[>] 0) (𝓝 0) → ∀ (c : E → ℝ), Measurable c → (∃ C : ℝ, ∀ y, ‖c y‖ ≤ C) → Tendsto (fun t => (∫ ω, (∫ s in Ioc 0 t, c (X s ω)) ∂P) / t) (𝓝[>] 0) (𝓝 (c x)) := by sorry
end OMA.S_mo_426090
