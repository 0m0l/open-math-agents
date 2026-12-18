import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H2 := by
  intro C ε hC hε
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_rpow_atTop hε).comp hlog).eventually_ge_atTop (6 * C),
    hlog.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1] with N h6 hL hN1 p hp1 hp2
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpR : (p : ℝ) ≤ 6 * N := by exact_mod_cast (by omega : p ≤ 6 * N)
  have hLp := Real.log_le_log (by linarith) (by exact_mod_cast (by omega : N ≤ p) : (N : ℝ) ≤ p)
  simp only [Function.comp] at h6 hL
  generalize Real.log N = L at *
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (1 + 2 * ε) = L ^ (1 + ε) * L ^ ε := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hA : 0 < L ^ (1 + ε) := Real.rpow_pos_of_pos hL0 _
  have hB : 0 < L ^ ε := Real.rpow_pos_of_pos hL0 _
  have hden0 : 0 < L ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hL0 _
  calc C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤ C * (p : ℝ) / L ^ (1 + 2 * ε) :=
        div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg p)) hden0
          (Real.rpow_le_rpow hL0.le hLp (by linarith))
    _ ≤ C * (6 * (N : ℝ)) / L ^ (1 + 2 * ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpR hC.le) hden0.le
    _ ≤ (N : ℝ) / L ^ (1 + ε) := by
        rw [hsplit, div_le_div_iff₀ (mul_pos hA hB) hA]
        nlinarith [mul_le_mul_of_nonneg_left h6 (mul_nonneg (by linarith : (0 : ℝ) ≤ N) hA.le)]
