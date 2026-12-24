import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak convergence of probability laws on distribution spaces

Source: https://mathoverflow.net/questions/202581
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The Lévy–Fernique criterion says that for tempered distributions
and for distributions, convergence in law of every real test-function
evaluation characterizes weak convergence of their probability laws
with the strong dual topology.
-/

namespace OMA.S_mo_202581

open Filter MeasureTheory
open scoped Distributions SchwartzMap Topology

noncomputable section

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev RealTemperedDistribution (d : ℕ) := 𝓢(Point d, ℝ) →L[ℝ] ℝ

def evaluationsDetermineConvergence (Test Dual : Type) [TopologicalSpace Dual]
    (eval : Test → Dual → ℝ) : Prop :=
  letI : MeasurableSpace Dual := borel Dual
  ∀ (laws : ℕ → ProbabilityMeasure Dual) (law : ProbabilityMeasure Dual),
    (∀ (φ : Test) (h : BoundedContinuousFunction ℝ ℝ),
      Tendsto (fun n => ∫ u, h (eval φ u) ∂(laws n : Measure Dual)) atTop
        (𝓝 (∫ u, h (eval φ u) ∂(law : Measure Dual)))) ↔
    (∀ h : BoundedContinuousFunction Dual ℝ,
      Tendsto (fun n => ∫ u, h u ∂(laws n : Measure Dual)) atTop
        (𝓝 (∫ u, h u ∂(law : Measure Dual))))

theorem main :
    ∀ d : ℕ,
      evaluationsDetermineConvergence (𝓢(Point d, ℝ)) (RealTemperedDistribution d)
        (fun φ u => u φ) ∧
      ∀ U : TopologicalSpace.Opens (Point d),
        evaluationsDetermineConvergence (𝓓(U, ℝ)) (𝓓'(U, ℝ))
          (fun φ u => u φ) := by
  sorry

end

end OMA.S_mo_202581
