import OMAStatements.S_mo_242558
import Mathlib
theorem MAIN242 : ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 3) = Real.pi / (3 * Real.sqrt 3) + 1 / 3 * Real.log 2 := by
  have hs : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let F : ℝ → ℝ := fun t => 1/3 * Real.log (1 + t) - 1/6 * Real.log (t^2 - t + 1)
    + 1 / Real.sqrt 3 * Real.arctan ((2*t - 1) / Real.sqrt 3)
  have hq : ∀ t : ℝ, 0 < t^2 - t + 1 := fun t => by nlinarith [sq_nonneg (t - 1/2)]
  have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt F (1 / (1 + x ^ 3)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 := ((hasDerivAt_id x).const_add 1).log hx1.ne'
    have h2 := (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const 1).log (hq x).ne'
    have h3 := ((((hasDerivAt_id x).const_mul 2).sub_const 1).div_const (Real.sqrt 3)).arctan
    have h := ((h1.const_mul (1/3)).sub (h2.const_mul (1/6))).add (h3.const_mul (1 / Real.sqrt 3))
    refine h.congr_deriv ?_
    have hx3 : 0 < 1 + x^3 := by have := pow_nonneg hx.1 3; linarith
    have hqx := (hq x).ne'
    have hqx' : 1 - x + x ^ 2 ≠ 0 := by have := hq x; intro h; linarith
    simp only [id, Pi.sub_apply]
    field_simp
    rw [hs2]
    ring_nf
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 3)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := pow_nonneg hx.1 3; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  norm_num
  rw [neg_div, Real.arctan_neg, show (1:ℝ) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ from one_div _,
    Real.arctan_inv_sqrt_three]
  field_simp
  ring
theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  exact MAIN242
