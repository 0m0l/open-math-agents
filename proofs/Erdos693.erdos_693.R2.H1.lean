import OMAReductions.R_Erdos693_erdos_693_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨2 * C, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := hC k hk
  rw [eventually_atTop]
  refine ⟨max N 8, fun n hn x y hxy => ?_⟩
  have hgap := hN n (le_trans (le_max_left _ _) hn) x y hxy
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hl2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln : 3 * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num; exact hn8)
  have hL : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  have hL2 : Real.log n / Real.log 2 ≤ Real.log n ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq]
    nlinarith
  calc (y : ℝ) - x = ((y - x : ℕ) : ℝ) := by rw [Nat.cast_sub hxy.2.2.1.le]
    _ ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ C := by exact_mod_cast hgap
    _ ≤ (Real.log n ^ 2) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) (hL.trans hL2) C
    _ = Real.log n ^ (2 * C) := by rw [← pow_mul]
