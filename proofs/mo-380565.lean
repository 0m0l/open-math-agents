import OMAStatements.S_mo_380565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380565.main := by
  intro a r f hr hra hf hfp
  set p : ℂ := a - (r : ℂ)^2 / (starRingEnd ℂ) a with hp
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at hra; linarith
  have hca : (starRingEnd ℂ) a ≠ 0 := by
    rw [map_ne_zero]; exact ha0
  have hnca : ‖(starRingEnd ℂ) a‖ = ‖a‖ := Complex.norm_conj a
  set g : ℂ → ℂ := fun z => f z * (z - a) / (starRingEnd ℂ) a with hg
  have hgd : DifferentiableOn ℂ g (Metric.closedBall a r) := by
    intro z hz
    exact ((hf z hz).mul ((differentiableAt_id.sub (differentiableAt_const a)))).div_const _
      |>.differentiableWithinAt
  have hpb : p ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, hp]
    have : a - (r : ℂ)^2 / (starRingEnd ℂ) a - a = -((r : ℂ)^2 / (starRingEnd ℂ) a) := by ring
    rw [this, norm_neg, norm_div, hnca, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_lt_iff₀ (by linarith)]
    nlinarith
  have hcongr : (∮ z in C(a, r), f z / (starRingEnd ℂ) z) = ∮ z in C(a, r), (z - p)⁻¹ • g z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hza : z - a ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    have hz0 : z ≠ 0 := by
      intro h; rw [h, zero_sub, norm_neg] at hz; linarith
    have hcz : (starRingEnd ℂ) z ≠ 0 := by rw [map_ne_zero]; exact hz0
    have key : (z - a) * ((starRingEnd ℂ) z - (starRingEnd ℂ) a) = (r : ℂ)^2 := by
      rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      push_cast; ring
    have hzp : z - p = (z - a) * (starRingEnd ℂ) z / (starRingEnd ℂ) a := by
      rw [hp, ← key]; field_simp; ring
    simp only [hg, smul_eq_mul]
    rw [hzp]
    field_simp
  rw [hcongr, hgd.circleIntegral_sub_inv_smul hpb, smul_eq_mul]
  have hpa : p - a ≠ 0 := by
    rw [hp]
    have : a - (r : ℂ)^2 / (starRingEnd ℂ) a - a = -((r : ℂ)^2 / (starRingEnd ℂ) a) := by ring
    rw [this, neg_ne_zero]
    exact div_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')) hca
  simp only [hg]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) ?_
  exact div_ne_zero (mul_ne_zero hfp hpa) hca
