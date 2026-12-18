import OMAReductions.R_erdos_589_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_589_R1.H1 := by
  intro h
  have h1 := h (1 / 12) (by norm_num)
  have h2 : (fun x : ℝ => x ^ ((5 : ℝ) / 6 + 1 / 12)) =o[atTop] (fun x : ℝ => x) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have ht := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 12 by norm_num)
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show -(1 / 12 : ℝ) = (5 / 6 + 1 / 12) - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
      exact absurd h0 hx.ne'
  exact h1.trans_isLittleO (h2.comp_tendsto tendsto_natCast_atTop_atTop)
