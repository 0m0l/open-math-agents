import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1
import Mathlib

open Asymptotics Filter

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1.H2 := by
  intro C ε hε
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop C hε).comp_tendsto hlog
  refine ((isBigO_refl _ atTop).mul hsmall.isBigO).congr' .rfl ?_
  filter_upwards [hlog.eventually_ge_atTop 0] with x hx
  simp only [Function.comp_apply, mul_assoc] at hx ⊢
  rw [Real.rpow_add' hx (by positivity : (2 : ℝ) + ε ≠ 0)]
