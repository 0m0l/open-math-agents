import OMAReductions.R_arxiv_2110_10294_R1
import Mathlib

open Real Finset

private theorem ninelog : (4.4998:ℝ) ≤ log 90 := by
  have h := Real.sum_range_le_log_div (x := (13:ℝ)/77) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at h
  have e : log 90 = 6 * log 2 + log (45/32) := by
    conv => lhs; rw [show (90:ℝ) = 2^6 * (45/32) by norm_num]
    rw [log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

theorem OMA.solution : OMA.R_arxiv_2110_10294_R1.H1 := by
  intro n hn
  let y := (n:ℝ) / 628
  have h1 : 1 ≤ y := by
    unfold y
    have h : (628:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp : 0 < y := by linarith
  have hc : 1 < 90*y := by linarith
  have hl := log_nonneg h1
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hinv
  have hm := mul_le_mul_of_nonneg_left hinv hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hm
  have hi : 1 / (90*y) ≤ 0.02 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨90*y,hc,?_⟩
  change _ < 2*(n:ℝ) / (7.02056 + log y)
  rw [div_lt_div_iff₀ (log_pos hc) (by positivity),log_mul (by norm_num) hp.ne']
  have en : (n:ℝ) = 628*y := by unfold y; ring
  rw [en]
  have hw := mul_le_mul_of_nonneg_right hi (show 0 ≤ 7.02056 + log y by positivity)
  linarith only [hm, hw, h1, hl, mul_le_mul_of_nonneg_left ninelog hp.le]
