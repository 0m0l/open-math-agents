import OMAStatements.S_mo_260077

-- Take a₃ = -1/9, a₅ = 0. With x = 2πt, sin x - sin(3x)/9 = sin x (2/3 + 4/9 sin² x) has the
-- sign of sin x, so both absolute values can be removed on [0, 1/2] and [1/2, 1]. The integrals
-- are then 2/π - 2/(27π) and 2/π.

open Real intervalIntegral

namespace OMA.P_mo_260077

lemma int_sin (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, sin (c * t) = (cos (c * a) - cos (c * b)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hc, integral_sin]
  field_simp
  simp [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma sign_lo {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ sin (2 * π * t) := by
  apply sin_nonneg_of_nonneg_of_le_pi
  · nlinarith [pi_pos, ht.1]
  · nlinarith [pi_pos, ht.2]

lemma sign_hi {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : sin (2 * π * t) ≤ 0 := by
  have h : sin (2 * π * t - π) = - sin (2 * π * t) := sin_sub_pi _
  have : 0 ≤ sin (2 * π * t - π) := by
    apply sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [pi_pos, ht.1]
    · nlinarith [pi_pos, ht.2]
  linarith

lemma factor (t : ℝ) :
    sin (2 * π * t) + -1 / 9 * sin (6 * π * t) + 0 * sin (10 * π * t) =
      sin (2 * π * t) * (2 / 3 + 4 / 9 * sin (2 * π * t) ^ 2) := by
  have : sin (6 * π * t) = sin (3 * (2 * π * t)) := by ring_nf
  rw [this, sin_three_mul]
  ring

end OMA.P_mo_260077

open OMA.P_mo_260077 in
theorem OMA.solution : type_of% @OMA.S_mo_260077.main := by
  refine ⟨-1 / 9, 0, ?_⟩
  have hπ : (0 : ℝ) < π := pi_pos
  have c1 : Continuous fun t : ℝ =>
      |sin (2 * π * t) + -1 / 9 * sin (6 * π * t) + 0 * sin (10 * π * t)| := by fun_prop
  have c2 : Continuous fun t : ℝ => |sin (2 * π * t)| := by fun_prop
  rw [← integral_add_adjacent_intervals (c1.intervalIntegrable 0 (1 / 2))
      (c1.intervalIntegrable (1 / 2) 1),
    ← integral_add_adjacent_intervals (c2.intervalIntegrable 0 (1 / 2))
      (c2.intervalIntegrable (1 / 2) 1)]
  have e1 : ∫ t in (0 : ℝ)..1 / 2,
      |sin (2 * π * t) + -1 / 9 * sin (6 * π * t) + 0 * sin (10 * π * t)| =
      ∫ t in (0 : ℝ)..1 / 2, (sin (2 * π * t) + -1 / 9 * sin (6 * π * t)) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hs := sign_lo ht
    simp only
    rw [factor, abs_of_nonneg (mul_nonneg hs (by positivity))]
    rw [← factor]; ring
  have e2 : ∫ t in (1 / 2 : ℝ)..1,
      |sin (2 * π * t) + -1 / 9 * sin (6 * π * t) + 0 * sin (10 * π * t)| =
      ∫ t in (1 / 2 : ℝ)..1, -(sin (2 * π * t) + -1 / 9 * sin (6 * π * t)) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hs := sign_hi ht
    simp only
    rw [factor, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs (by positivity))]
    rw [← neg_inj, neg_neg, ← factor]; ring
  have e3 : ∫ t in (0 : ℝ)..1 / 2, |sin (2 * π * t)| = ∫ t in (0 : ℝ)..1 / 2, sin (2 * π * t) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact abs_of_nonneg (sign_lo ht)
  have e4 : ∫ t in (1 / 2 : ℝ)..1, |sin (2 * π * t)| =
      ∫ t in (1 / 2 : ℝ)..1, -sin (2 * π * t) := by
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact abs_of_nonpos (sign_hi ht)
  rw [e1, e2, e3, e4, intervalIntegral.integral_neg, intervalIntegral.integral_neg,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_sin (2 * π) 0 (1 / 2) (by positivity), int_sin (6 * π) 0 (1 / 2) (by positivity),
    int_sin (2 * π) (1 / 2) 1 (by positivity), int_sin (6 * π) (1 / 2) 1 (by positivity)]
  have k1 : cos (2 * π * 0) = 1 := by simp
  have k2 : cos (2 * π * (1 / 2)) = -1 := by rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
  have k3 : cos (2 * π * 1) = 1 := by rw [mul_one, cos_two_pi]
  have k4 : cos (6 * π * 0) = 1 := by simp
  have k5 : cos (6 * π * (1 / 2)) = -1 := by
    rw [show 6 * π * (1 / 2) = π + 2 * π by ring, cos_add_two_pi, cos_pi]
  have k6 : cos (6 * π * 1) = 1 := by
    rw [show 6 * π * 1 = ((3 : ℕ) : ℝ) * (2 * π) by push_cast; ring, cos_nat_mul_two_pi]
  rw [k1, k2, k3, k4, k5, k6]
  field_simp
  norm_num
