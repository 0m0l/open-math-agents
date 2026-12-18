import OMAStatements.S_mo_365521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h
  set v := a - c with hv
  set w := b - c with hw
  have hm : ‖c - midpoint ℝ a b‖ = ‖v + w‖ / 2 := by
    have : c - midpoint ℝ a b = -((1/2:ℝ) • (v + w)) := by
      rw [midpoint_eq_smul_add]; simp only [hv, hw, invOf_eq_inv]; module
    rw [this, norm_neg, norm_smul]; norm_num; ring
  have hab : ‖a - b‖ = ‖v - w‖ := by
    congr 1; simp only [hv, hw]; abel
  clear_value v w
  have hk : inner ℝ v w < 0 := by
    have h2 := pow_lt_pow_left₀ h dist_nonneg two_ne_zero
    rw [dist_eq_norm, dist_eq_norm, hm, hab, div_pow, div_pow, norm_add_sq_real,
      norm_sub_sq_real] at h2
    linarith
  intro s hs t ht hst
  simp only
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  have e : ∀ x : ℝ, b - AffineMap.lineMap c a x = w - x • v := by
    intro x
    rw [AffineMap.lineMap_apply]
    rw [hv, hw]
    simp only [vsub_eq_sub, vadd_eq_add]
    abel
  rw [e, e, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right, norm_smul,
    norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_comm v w]
  nlinarith [mul_pos (sub_pos.2 hst) (neg_pos.2 hk),
    mul_nonneg (mul_nonneg (sub_pos.2 hst).le (add_nonneg hs.1 ht.1)) (sq_nonneg ‖v‖)]
