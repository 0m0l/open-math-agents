import OMAStatements.S_mo_481600

/-! Exact incoming Gaussian densities for the Euler proposal at the origin.
Source: https://mathoverflow.net/questions/481600
Proof credit: thomasharvey94. -/

open MeasureTheory Real OMA.S_mo_481600

private theorem integrate_pair (c p q : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, c * exp (-p * x^2) * exp (-q * y^2)) =
      c * (√(π/p) * √(π/q)) := by
  simp_rw [integral_const_mul, integral_gaussian]
  rw [integral_mul_const, integral_const_mul, integral_gaussian]
  ring

private theorem normalized (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, ∫ y : ℝ, density a (x,y)) = 1 := by
  have rearrange (x y : ℝ) : density a (x,y) =
      (1/(2*π)) * exp (-(a/2)*x^2) * exp (-(a⁻¹/2)*y^2) := by
    unfold density
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [rearrange]
  rw [integrate_pair, ← Real.sqrt_mul (by positivity)]
  have hrad : π / (a / 2) * (π / (a⁻¹ / 2)) = (2*π)^2 := by
    field_simp
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp

private noncomputable def factor (h a : ℝ) := 1 + (h*a/2)^2

private theorem factor_pos (h a : ℝ) : 0 < factor h a := by
  unfold factor
  positivity

private theorem adjoint_formula (h a : ℝ) (hh : 0 < h) (ha : 0 < a) :
    adjoint0 h a = (1/(2*π))*((√(inflation h a))⁻¹ - 1) := by
  have rearrange (x y : ℝ) :
      density a (x,y) * kernel0 h a x * kernel0 h a⁻¹ y =
      (1/(2*π) * ((√(2*π*h))⁻¹*(√(2*π*h))⁻¹)) *
        exp (-(factor h a/(2*h))*x^2) * exp (-(factor h a⁻¹/(2*h))*y^2) := by
    unfold density kernel0
    dsimp only
    have hexp :
        exp (-(a*x^2+a⁻¹*y^2)/2) * exp (-((1-h*a/2)*x)^2/(2*h)) *
          exp (-((1-h*a⁻¹/2)*y)^2/(2*h)) =
        exp (-(factor h a/(2*h))*x^2) * exp (-(factor h a⁻¹/(2*h))*y^2) := by
      simp only [← exp_add]
      congr 1
      unfold factor
      field_simp
      ring
    linear_combination (1/(2*π)*(√(2*π*h))⁻¹^2)*hexp
  unfold adjoint0
  simp_rw [rearrange]
  rw [integrate_pair]
  have hp := factor_pos h a
  have hq := factor_pos h a⁻¹
  have hz : 0 < 2*π*h := by positivity
  have rad : π / (factor h a / (2*h)) * (π / (factor h a⁻¹ / (2*h))) =
      (2*π*h)^2 / (factor h a * factor h a⁻¹) := by
    field_simp
  rw [← Real.sqrt_mul (by positivity), rad, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hz.le, ← mul_inv, ← sq, Real.sq_sqrt hz.le]
  change _ - density a (0,0) = (1/(2*π))*((√(factor h a * factor h a⁻¹))⁻¹ - 1)
  simp only [density, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero,
    zero_div, exp_zero, mul_one]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_481600.main := by
  intro h hh
  have hd : density 1 (0,0) = density 2 (0,0) := by simp [density]
  have hs : score 1 (0,0) = score 2 (0,0) := by simp [score]
  have hpos (a : ℝ) : 0 < inflation h a := mul_pos (factor_pos h a) (factor_pos h a⁻¹)
  have infl : inflation h 1 < inflation h 2 := by
    unfold inflation
    norm_num
    nlinarith only [sq_pos_of_pos hh]
  have strict : adjoint0 h 2 < adjoint0 h 1 := by
    rw [adjoint_formula h 2 hh (by norm_num), adjoint_formula h 1 hh (by norm_num)]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply sub_lt_sub_right
    exact (inv_lt_inv₀ (Real.sqrt_pos.mpr (hpos 2)) (Real.sqrt_pos.mpr (hpos 1))).mpr
      (Real.sqrt_lt_sqrt (hpos 1).le infl)
  refine ⟨fun a ha ↦ ⟨normalized a ha, adjoint_formula h a hh ha⟩, hd, hs, strict, ?_⟩
  intro E
  rw [← hd, ← hs]
  set estimate := E (density 1 (0,0)) (score 1 (0,0))
  have lower := neg_le_abs (estimate - adjoint0 h 1)
  have upper := le_abs_self (estimate - adjoint0 h 2)
  have left := le_max_left |estimate - adjoint0 h 1| |estimate - adjoint0 h 2|
  have right := le_max_right |estimate - adjoint0 h 1| |estimate - adjoint0 h 2|
  linarith
