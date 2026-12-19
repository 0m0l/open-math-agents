import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform mean-square error for a smooth density

Source: https://mathoverflow.net/questions/245300/uniform-mean-square-error-estimates

The original post asks about polynomial rates for the i.i.d. empirical mean,
uniformly over a class of bounded functions with bounded derivatives. This
counterexample addresses the assumptions in the question body. It treats the
version without a moment hypothesis, which the author later added in a comment.
-/

namespace OMA.S_mo_245300

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal

def uniformMSE (μ : Measure ℝ) (f : Finset ℕ → ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ, ⨆ s : Finset ℕ,
    ENNReal.ofReal (((∑ i, f s (x i)) / (n : ℝ) - ∫ y, f s y ∂μ) ^ 2)
    ∂Measure.pi (fun _ : Fin n => μ)

theorem main :
    ∃ (p : ℝ → ℝ) (f : Finset ℕ → ℝ → ℝ),
      ContDiff ℝ ∞ p ∧ (∀ x, 0 ≤ p x) ∧
      IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) ∧
      (∀ s, ContDiff ℝ ∞ (f s)) ∧ (∀ s x, f s x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ s x, |deriv (f s) x| ≤ M) ∧
      ∀ (a C : ℝ), 0 < a → 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (-a)) <
          uniformMSE (volume.withDensity (fun x => ENNReal.ofReal (p x))) f n := by
  sorry

end

end OMA.S_mo_245300
