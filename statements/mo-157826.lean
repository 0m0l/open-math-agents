import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The backward sign in an almost-monotone evolution equation

Source: https://mathoverflow.net/questions/157826
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

With the minus sign in u'−Au=f, even a linear coercive positive
operator can give an ill-posed evolution. Represent the energy space
V by square-summable coordinates after multiplying them by the square
root of the weight. The ambient pivot inclusion divides by the square root of the
weight, and A is the Riesz map in V.
-/

namespace OMA.S_mo_157826

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable abbrev Sequence := lp (fun _ : ℕ => ℝ) 2

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

def weakBackwardSolution (T : ℝ) (j : Sequence →L[ℝ] Sequence)
    (u₀ : Sequence) (U u : ℝ → Sequence) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
  MemLp u 2 (timeMeasure T) ∧
  (∀ᵐ t ∂timeMeasure T, U t = j (u t)) ∧
  ∀ (v : Sequence) (t : ℝ), t ∈ Icc 0 T →
    ⟪U t, j v⟫ = ⟪u₀, j v⟫ + ∫ r in 0..t, ⟪u r, v⟫

theorem main :
    ∃ (j : Sequence →L[ℝ] Sequence) (u₀ : Sequence),
      Function.Injective j ∧ DenseRange j ∧
      (∀ (v : Sequence) (n : ℕ), j v n = v n / Real.sqrt ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, u₀ n = (((n : ℝ) + 1) ^ 2)⁻¹) ∧
      u₀ ∈ range j ∧
      ∀ T : ℝ, 0 < T → ¬ ∃ U u : ℝ → Sequence, weakBackwardSolution T j u₀ U u := by
  sorry

end OMA.S_mo_157826
