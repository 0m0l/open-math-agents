import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R1_H1_R1
import Mathlib

-- Step proof for Erdos824.erdos_824.variants.pollack_pomerance.R1.H1.R1.H2
-- Credit: @kingsznhone

open Filter

theorem OMA.solution :
    OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R1_H1_R1.H2 := by
  intro k c hc
  have hb := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).bound hc
  have hn := (tendsto_natCast_atTop_atTop :
    Tendsto (fun y : ℕ => (y : ℝ)) atTop atTop).eventually hb
  filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with y hy hyone
  have hyreal : (1 : ℝ) ≤ y := by exact_mod_cast hyone
  simpa [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hyreal)] using hy
