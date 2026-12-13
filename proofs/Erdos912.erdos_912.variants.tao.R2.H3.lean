import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2
import Mathlib

open Filter Asymptotics

namespace OMA.P_Erdos912TaoR2H3

theorem h3 : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 := by
  intro hup hlow
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hk : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [hup (c * Real.sqrt (2 * Real.pi)) (by positivity),
    hlow (c * Real.sqrt (2 * Real.pi)) (by positivity)] with n h1 h2
  have hs : 0 ≤ ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n)) _
  set s := ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hk.le hs), abs_le]
  constructor <;> nlinarith

end OMA.P_Erdos912TaoR2H3

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 :=
  OMA.P_Erdos912TaoR2H3.h3
