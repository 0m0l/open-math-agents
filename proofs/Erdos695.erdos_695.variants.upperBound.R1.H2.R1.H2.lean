import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1
import Mathlib

-- Induction: y n <= K^2 (n+1) log(n+2) with K = 4C+2, using log x <= x - 1.

namespace OMA.P_E695ubR1H2R1H2

open Filter Real

theorem one_lt_log_three : 1 < log 3 := by
  have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  have := log_lt_log (exp_pos 1) he
  rwa [log_exp] at this

theorem h2 : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H2 := by
  intro C hC y hy0 hpos hrec
  have hK2 : (2:ℝ) ≤ 4 * C + 2 := by linarith
  refine ⟨(4 * C + 2) ^ 2, by positivity, ?_⟩
  have hl2 := log_two_gt_d9
  have hl3 := one_lt_log_three
  have hKC : 2 * C * ((4 * C + 2) + 1) ≤ (4 * C + 2) ^ 2 := by nlinarith
  intro n
  induction n with
  | zero =>
    norm_num
    have h4 : (4:ℝ) ≤ (4 * C + 2) ^ 2 := by nlinarith
    have hl2' : (0:ℝ) ≤ log 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hl2']
  | succ n ih =>
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have c1 : ((n + 1 : ℕ) : ℝ) + 1 = (n:ℝ) + 2 := by push_cast; ring
    have c2 : ((n + 1 : ℕ) : ℝ) + 2 = (n:ℝ) + 3 := by push_cast; ring
    rw [c1, c2]
    have hlog2 : 0 < log ((n:ℝ) + 2) := log_pos (by linarith)
    have h1 : log (y n) ≤ log ((4 * C + 2) ^ 2 * ((n:ℝ) + 1) * log ((n:ℝ) + 2)) :=
      log_le_log (hpos n) ih
    have hA : (4 * C + 2) ^ 2 * ((n:ℝ) + 1) ≠ 0 := by positivity
    have hB : (4 * C + 2) ^ 2 ≠ 0 := by positivity
    have hN : (n:ℝ) + 1 ≠ 0 := by positivity
    have h2 : log ((4 * C + 2) ^ 2 * ((n:ℝ) + 1) * log ((n:ℝ) + 2)) =
        2 * log (4 * C + 2) + log ((n:ℝ) + 1) + log (log ((n:ℝ) + 2)) := by
      rw [log_mul hA hlog2.ne', log_mul hB hN, log_pow]
      push_cast
      ring
    have hK1 : log (4 * C + 2) ≤ (4 * C + 2) - 1 := log_le_sub_one_of_pos (by linarith)
    have hL : 1 ≤ log ((n:ℝ) + 3) :=
      le_trans hl3.le (log_le_log (by norm_num) (by linarith))
    have hn1 : log ((n:ℝ) + 1) ≤ log ((n:ℝ) + 3) := log_le_log (by positivity) (by linarith)
    have hll : log (log ((n:ℝ) + 2)) ≤ log ((n:ℝ) + 2) - 1 := log_le_sub_one_of_pos hlog2
    have hn2 : log ((n:ℝ) + 2) ≤ log ((n:ℝ) + 3) := log_le_log (by positivity) (by linarith)
    have hmono : ((n:ℝ) + 1) * log ((n:ℝ) + 2) ≤ ((n:ℝ) + 1) * log ((n:ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    have hr := hrec n
    have hClog : C * log (y n) ≤ C * (2 * ((4 * C + 2) - 1) + 2 * log ((n:ℝ) + 3)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [h2] at h1
      linarith
    have hstep : (4 * C + 2) ^ 2 * ((n:ℝ) + 1) * log ((n:ℝ) + 2) +
        (4 * C + 2) ^ 2 * log ((n:ℝ) + 3) ≤ (4 * C + 2) ^ 2 * ((n:ℝ) + 2) * log ((n:ℝ) + 3) := by
      have := mul_le_mul_of_nonneg_left hmono (sq_nonneg (4 * C + 2))
      nlinarith
    have hfin : C * (2 * ((4 * C + 2) - 1) + 2 * log ((n:ℝ) + 3)) ≤
        (4 * C + 2) ^ 2 * log ((n:ℝ) + 3) := by
      nlinarith [mul_nonneg (mul_nonneg hC (by linarith : (0:ℝ) ≤ 4 * C + 2))
          (by linarith : (0:ℝ) ≤ log ((n:ℝ) + 3) - 1),
        mul_nonneg (by linarith : (0:ℝ) ≤ (4 * C + 2) ^ 2 - 2 * C * ((4 * C + 2) + 1))
          (by linarith : (0:ℝ) ≤ log ((n:ℝ) + 3))]
    linarith

end OMA.P_E695ubR1H2R1H2

theorem OMA.solution : OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1.H2 := OMA.P_E695ubR1H2R1H2.h2
