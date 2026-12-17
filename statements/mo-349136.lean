import Mathlib

/-!
# Uniform upper bound on contraction coefficient w.r.t total-variation metric, of a certain set of block-diagonal Markov kernels

Source: https://mathoverflow.net/questions/349136
Credit: @marcusbuffett
-/

namespace OMA.S_mo_349136

open scoped BigOperators

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Total variation distance between probability measures. -/
noncomputable def tv {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  ⨆ A : {s : Set X // MeasurableSet s}, |μ.real A - ν.real A|

/-- One kernel works for every input law. The two contraction inequalities
give bounds on the fixed-law and uniform coefficients and on the Dobrushin
coefficient. At zero error the kernel can be deterministic. -/
theorem main : ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [PolishSpace X] [Nonempty X] (ε δ : ℝ),
    0 < ε → 0 ≤ δ → δ < 1 →
    ∃ K : Kernel X X, IsMarkovKernel K ∧
      (∀ x, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) ∧
      (∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        tv (K ∘ₘ μ) (K ∘ₘ ν) ≤ (1 - δ) * tv μ ν) ∧
      (∀ x y, tv (K x) (K y) ≤ 1 - δ) ∧
      (δ = 0 → ∃ f : X → X, ∃ hf : Measurable f,
        K = Kernel.deterministic f hf ∧ ∀ x, dist (f x) x ≤ ε) := by
  sorry

end OMA.S_mo_349136
