import Mathlib
/-! # What dynamical properties should we expect from systems satisfying statistical ones?
https://mathoverflow.net/questions/426033

A nondegenerate Gaussian CLT rules out a common period for the dynamics.
-/
open MeasureTheory Filter Set Topology
namespace OMA.S_mo_426033
noncomputable def stat {X : Type*} (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) : ℝ := birkhoffSum T f n x / Real.sqrt n
theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (_ : MeasurePreserving T μ μ) (f : X → ℝ) (_ : Measurable f) (v : NNReal), v ≠ 0 → (∀ c : ℝ, Tendsto (fun n => μ.real {x | stat T f n x ≤ c}) atTop (𝓝 ((ProbabilityTheory.gaussianReal 0 v).real (Iic c)))) → ∀ p : ℕ, 0 < p → T^[p] ≠ id := by sorry
end OMA.S_mo_426033
