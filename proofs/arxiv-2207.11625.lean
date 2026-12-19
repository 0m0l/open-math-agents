import OMAStatements.S_arxiv_2207_11625
import Mathlib

open MeasureTheory Metric OMA.S_arxiv_2207_11625
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  refine ⟨fun δ hδ0 hδ1 => ?_, fun h => ?_⟩
  · have hδt : δ ≠ ⊤ := (hδ1.trans ENNReal.one_lt_top).ne
    have hc : δ ^ (t - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hδt
    have hc0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 hδt).ne'
    unfold cutoffCost
    rw [← smul_eq_mul, ← smul_apply, OuterMeasure.smul_boundedBy hc]
    refine (OuterMeasure.le_boundedBy.2 fun U => (OuterMeasure.boundedBy_le U).trans ?_) A
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hU
    · rcases eq_or_ne (ediam U) 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]
        exact bot_le
      · have hUt : ediam U ≠ ⊤ := ((hU.trans hδ1).trans ENNReal.one_lt_top).ne
        have e : ediam U ^ t = ediam U ^ s * ediam U ^ (t - s) := by
          rw [← ENNReal.rpow_add _ _ h0 hUt]
          congr 1
          ring
        rw [e, mul_comm (δ ^ (t - s))]
        exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hU.le (by linarith))
    · rw [ENNReal.mul_top hc0]
  · rcases Measure.hausdorffMeasure_zero_or_top hst A with h' | h'
    · exact h'
    · exact absurd h' h
