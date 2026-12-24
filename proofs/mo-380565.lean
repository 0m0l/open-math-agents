import OMAStatements.S_mo_380565
open OMA.S_mo_380565
open Complex

theorem OMA.solution : type_of% @OMA.S_mo_380565.main := by
  intro a r f hr hra hf hn
  let b : ℂ := a - (r : ℂ)^2 / (starRingEnd ℂ) a
  let g : ℂ → ℂ := fun z => (z - a) * f z / (starRingEnd ℂ) a
  have ha : a ≠ 0 := by
    intro h
    subst a
    simp at hra
    linarith
  have hac : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 ha
  have hba : b - a = -((r : ℂ)^2 / (starRingEnd ℂ) a) := by
    dsimp [b]
    ring
  have hb : b ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, hba, norm_neg, norm_div, norm_pow, Complex.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_lt_iff₀ (lt_trans hr hra)).2 (by nlinarith [mul_lt_mul_of_pos_left hra hr])
  have hg : DifferentiableOn ℂ g (Metric.closedBall a r) := by
    intro z hz
    exact (((differentiableAt_id.sub_const a).mul (hf z hz)).div_const _).differentiableWithinAt
  have heq : (∮ z in C(a, r), f z / (starRingEnd ℂ) z) =
      (∮ z in C(a, r), (z - b)⁻¹ • g z) := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnorm : ‖z - a‖ = r := by simp_all
    have hzb : z - b ≠ 0 := by
      intro h
      have h' := sub_eq_zero.mp h
      subst z
      rw [Metric.mem_ball, dist_eq_norm, hnorm] at hb
      exact (lt_irrefl _ hb)
    have hmul := Complex.mul_conj (z - a)
    rw [← Complex.sq_norm, hnorm, ofReal_pow, map_sub] at hmul
    have hid : (z - a) * (starRingEnd ℂ) z = (starRingEnd ℂ) a * (z - b) := by grind
    have hzc : (starRingEnd ℂ) z ≠ 0 := by grind
    change f z / (starRingEnd ℂ) z = (z - b)⁻¹ * ((z - a) * f z / (starRingEnd ℂ) a)
    field_simp [hzc, hzb, hac]
    linear_combination -f z * hid
  have hg_ne : g b ≠ 0 := by aesop
  rw [heq, hg.circleIntegral_sub_inv_smul hb, smul_eq_mul]
  simp_all
