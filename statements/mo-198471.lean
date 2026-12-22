import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Rectangular maximal Hilbert transforms in two variables

Source: https://mathoverflow.net/questions/198471
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The two formulas use a common cutoff or separate positive cutoffs.
Both are bounded on Lᵖ for 1 < p < ∞. The second estimate uses Cotlar's
inequality in one variable before taking the supremum in the other.
-/

namespace OMA.S_mo_198471

open MeasureTheory
open scoped ENNReal

noncomputable section

def truncated (f : ℝ × ℝ → ℂ) (δ ε : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∫ y in {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|},
    f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)

def commonCutoff (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ ε : {r : ℝ // 0 < r}, ENNReal.ofReal ‖truncated f ε.1 ε.1 x‖

def separateCutoffs (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ δ : {r : ℝ // 0 < r}, ⨆ ε : {r : ℝ // 0 < r},
    ENNReal.ofReal ‖truncated f δ.1 ε.1 x‖

theorem main :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ f : ℝ × ℝ → ℂ, MemLp f (ENNReal.ofReal p) volume →
        AEMeasurable (commonCutoff f) volume ∧ AEMeasurable (separateCutoffs f) volume ∧
        (∀ x, commonCutoff f x ≤ separateCutoffs f x) ∧
        (∫⁻ x, (commonCutoff f x) ^ p) ≤ C * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∧
        (∫⁻ x, (separateCutoffs f x) ^ p) ≤ C * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p := by
  sorry

end

end OMA.S_mo_198471
