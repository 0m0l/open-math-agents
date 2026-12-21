import OMAStatements.S_arxiv_2511_16208
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16208.main := by
  intro Ω _ μ Y hY a ha haFinite p hp
  have ha0 : a ≠ 0 := ha.ne'
  have hp0 : 0 < p := by linarith
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero ha0 haFinite)]
  refine lintegral_mono fun ω => ?_
  by_cases h : a ≤ Y ω
  · simp only [Set.indicator_of_mem (show ω ∈ {ω | a ≤ Y ω} from h)]
    by_cases htop : Y ω = ⊤
    · rw [htop, ENNReal.top_rpow_of_pos hp0,
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) haFinite).ne']
    · have hY0 : Y ω ≠ 0 := (ha.trans_le h).ne'
      calc Y ω = Y ω ^ (1 - p) * Y ω ^ p := by rw [← ENNReal.rpow_add _ _ hY0 htop]; simp
        _ ≤ a ^ (1 - p) * Y ω ^ p := by
          gcongr ?_ * _
          rw [show 1 - p = -(p - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by linarith))
  · simp only [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ Y ω} from h)]
    positivity
