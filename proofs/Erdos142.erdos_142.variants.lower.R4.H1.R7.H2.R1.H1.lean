import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1
import Mathlib
open Real

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H1:
-- hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H1 := by
  intro C ε hε
  have hlog : Filter.Tendsto (fun N : ℕ => log (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpower := (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp hlog
  filter_upwards [hpower.eventually (Filter.eventually_ge_atTop C),
    hlog.eventually (Filter.eventually_gt_atTop 0)] with N hC hL
  have hd : 0 < log (N : ℝ) ^ (1 + ε / 2) := rpow_pos_of_pos hL _
  have he : 0 < log (N : ℝ) ^ (ε / 2) := rpow_pos_of_pos hL _
  have split : log (N : ℝ) ^ (1 + ε) =
      log (N : ℝ) ^ (1 + ε / 2) * log (N : ℝ) ^ (ε / 2) := by
    rw [← rpow_add hL]
    congr 1
    ring
  rw [split]
  apply (div_le_div_iff₀ (mul_pos hd he) hd).mpr
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    C * (N : ℝ) * log (N : ℝ) ^ (1 + ε / 2) ≤
        log (N : ℝ) ^ (ε / 2) * (N : ℝ) *
          log (N : ℝ) ^ (1 + ε / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hN) hd.le
    _ = (N : ℝ) * (log (N : ℝ) ^ (1 + ε / 2) *
        log (N : ℝ) ^ (ε / 2)) := by ring
