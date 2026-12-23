import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1.H2
  intro C
  -- A fixed real power of `log` is eventually dominated by any positive power of the argument.
  have hlit := isLittleO_log_rpow_rpow_atTop (C : ℝ)
    (show (0 : ℝ) < (1 : ℝ) / 1000000 by norm_num)
  have hle := hlit.eventuallyLE
  -- Assemble the real-variable inequality, then pull it back along `Nat.cast`.
  have key : ∀ᶠ r : ℝ in atTop,
      r ^ ((999999 : ℝ) / 1000000) ≤ r / (Real.log r) ^ C := by
    filter_upwards [hle, eventually_ge_atTop (2 : ℝ)] with r hr hr2
    have hr0 : (0 : ℝ) < r := by linarith
    have hlogpos : (0 : ℝ) < Real.log r := Real.log_pos (by linarith)
    have hlogC : (0 : ℝ) < (Real.log r) ^ C := pow_pos hlogpos C
    have hrpos : (0 : ℝ) < r ^ ((1 : ℝ) / 1000000) := Real.rpow_pos_of_pos hr0 _
    rw [Real.rpow_natCast] at hr
    simp only [Real.norm_eq_abs] at hr
    rw [abs_of_pos hlogC, abs_of_pos hrpos] at hr
    -- hr : (Real.log r) ^ C ≤ r ^ (1 / 1000000)
    rw [le_div_iff₀ hlogC]
    calc r ^ ((999999 : ℝ) / 1000000) * (Real.log r) ^ C
        ≤ r ^ ((999999 : ℝ) / 1000000) * r ^ ((1 : ℝ) / 1000000) :=
          mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hr0.le _)
      _ = r ^ (((999999 : ℝ) / 1000000) + ((1 : ℝ) / 1000000)) :=
          (Real.rpow_add hr0 _ _).symm
      _ = r ^ (1 : ℝ) := by
          rw [show (999999 : ℝ) / 1000000 + (1 : ℝ) / 1000000 = 1 by norm_num]
      _ = r := Real.rpow_one r
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually key
