import OMAStatements.S_arxiv_2205_14416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hd
  let a : ℂ := (q : ℂ) + z
  let b : ℂ := (q : ℂ) + w
  have ha : a.re = q + z.re := by simp [a]
  have hb : b.re = q + w.re := by simp [b]
  have hr := Complex.re_le_norm (z - w)
  rw [Complex.sub_re] at hr
  have h1 : a.re ≤ 2 * b.re := by linarith
  have hq' : q ≤ ‖a‖ := by linarith [Complex.re_le_norm a]
  have ht : ‖b‖ ≤ ‖a‖ + ‖z - w‖ := by
    calc
      ‖b‖ = ‖a - (z-w)‖ := by congr 1; dsimp [a,b]; abel
      _ ≤ _ := norm_sub_le _ _
  have hn : ‖b‖ ≤ 2 * ‖a‖ := by linarith
  have h2 : Complex.normSq b ≤ 4 * Complex.normSq a := by
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    nlinarith [mul_self_le_mul_self (norm_nonneg b) hn]
  have hap : 0 < ‖a‖ := hq.trans_le hq'
  have hpa : 0 < Complex.normSq a := by rw [← Complex.sq_norm]; positivity
  have hpb : 0 < Complex.normSq b := by
    have : 0 < ‖b‖ := by linarith [Complex.re_le_norm b]
    rw [← Complex.sq_norm]; positivity
  change (1/a).re ≤ 8 * (1/b).re
  simp only [one_div, Complex.inv_re]
  field_simp [ne_of_gt hpa, ne_of_gt hpb]
  nlinarith [mul_le_mul_of_nonneg_right h1 hpb.le, mul_le_mul_of_nonneg_left h2 (show 0 ≤ b.re by linarith)]
