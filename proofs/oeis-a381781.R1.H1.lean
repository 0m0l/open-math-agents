import OMAReductions.R_oeis_a381781_R1

-- Step oeis-a381781.R1.H1
-- Credit: @Deldor14
-- Basin lemma from the reduction by @KHudali17, with a cubic error estimate.

open OMA.S_oeis_a381781 Real Filter

private theorem cubic_pos {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    |t - tan t| ≤ t ^ 3 := by
  have ht2 : t^2 ≤ 1 := pow_le_one₀ ht h
  have hcos : 1 - t^2 / 2 ≤ cos t := one_sub_sq_div_two_le_cos
  have hc : 0 < cos t := by linarith
  have hlo : t ≤ tan t := le_tan ht (by linarith [pi_gt_three])
  rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub, sub_le_iff_le_add, tan_eq_sin_div_cos,
    div_le_iff₀ hc]
  calc
    sin t ≤ t := sin_le ht
    _ ≤ (t^3 + t) * (1 - t^2/2) := by
      nlinarith only [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht2)]
    _ ≤ (t^3 + t) * cos t := mul_le_mul_of_nonneg_left hcos (by positivity)

private theorem cubic {t : ℝ} (h : |t| ≤ 1) :
    |t - tan t| ≤ |t| ^ 3 := by
  rcases le_total 0 t with hp | hn
  · rw [abs_of_nonneg hp] at h ⊢
    exact cubic_pos hp h
  · rw [abs_of_nonpos hn] at h ⊢
    have d := cubic_pos (neg_nonneg.mpr hn) h
    rw [tan_neg, ← neg_sub', abs_neg] at d
    exact d

theorem OMA.solution : OMA.R_oeis_a381781_R1.H1 := by
  intro x k hx
  let c := (k:ℝ) * π
  let r := |x - c|
  have hr : r < 1 := hx
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr2 : r^2 < 1 := by nlinarith
  have step (y : ℝ) (hy : |y - c| ≤ r) : |newton y - c| ≤ |y - c| * r^2 := by
    have per : tan (y - c) = tan y := tan_sub_int_mul_pi _ _
    rw [newton, sub_right_comm, ← per]
    calc
      _ ≤ |y - c| ^ 3 := cubic (hy.trans hr.le)
      _ = |y - c| * |y - c| ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy 2) (abs_nonneg _)
  have bound (j : ℕ) : |newton^[j] x - c| ≤ r * (r^2)^j := by
    induction j with
    | zero => simp [r]
    | succ j ih =>
      have h := ih.trans (mul_le_of_le_one_right hr0 (pow_le_one₀ (sq_nonneg r) hr2.le))
      rw [Function.iterate_succ_apply', pow_succ (r^2), ← mul_assoc]
      exact (step _ h).trans (mul_le_mul_of_nonneg_right ih (sq_nonneg r))
  have lim : Tendsto (fun j : ℕ => r * (r^2)^j) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2).const_mul r
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => dist_nonneg) (fun j => by rw [Real.dist_eq]; exact bound j)
