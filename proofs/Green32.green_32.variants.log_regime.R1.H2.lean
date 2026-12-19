import OMAReductions.R_Green32_green_32_variants_log_regime_R1
import Mathlib

-- From omega ~ 10 log p: 5 log p <= omega p <= 15 log p eventually; log p > 20 and 30 log p <= p eventually.

namespace OMA.P_G32lrR1H2

open Asymptotics Filter

theorem h : OMA.R_Green32_green_32_variants_log_regime_R1.H2 := by
  intro ω hω
  have h1 := hω.isLittleO.bound (by norm_num : (0:ℝ) < 1 / 2)
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (by norm_num : (0:ℝ) < 1 / 30)
  have h3 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 20
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with p hp1 hp2 hp3 hp4
  simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_apply, id] at hp1 hp2 hp3
  have hp4' : (1:ℝ) ≤ p := by exact_mod_cast hp4
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp4'
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 10 * Real.log p)] at hp1
  rw [abs_of_nonneg hl, abs_of_nonneg (by positivity : (0:ℝ) ≤ p)] at hp2
  have hab := abs_le.mp hp1
  constructor
  · linarith [hab.1]
  · linarith [hab.2]

end OMA.P_G32lrR1H2

theorem OMA.solution : OMA.R_Green32_green_32_variants_log_regime_R1.H2 := OMA.P_G32lrR1H2.h
