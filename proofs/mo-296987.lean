import OMAStatements.S_mo_296987
import Mathlib

/-!
With `L = log z`, `F z = -(e²/2) (2/(z L) + 1/(z L²))` has derivative `z ρ z ≥ 0` on `[e, ∞)` and
tends to `0`, so the first integral is `0 - F e = 3e/2`. For the second claim,
`G z = (e²/2) (2 log L - 3/L - 1/L²)` has derivative `z² ρ z` on `(e, ∞)` and tends to `+∞`; if
`z² ρ z` were integrable there, `G` would have a finite limit.
-/

open Filter MeasureTheory OMA.S_mo_296987 in
theorem OMA.solution : type_of% @OMA.S_mo_296987.main := by
  have hF : ∀ x ∈ Set.Ici (Real.exp 1), HasDerivAt (fun y => -(Real.exp 1 ^ 2 / 2) *
      (2 * (y * Real.log y)⁻¹ + (y * (Real.log y * Real.log y))⁻¹)) (x * ρ x) x := by
    intro x hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
    have hx' : x ≠ 0 := hx0.ne'
    have hL : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at h
    have hL0 : Real.log x ≠ 0 := (by linarith : (0 : ℝ) < Real.log x).ne'
    have hlog := Real.hasDerivAt_log hx'
    have d1 := ((hasDerivAt_id' x).mul hlog).inv (mul_ne_zero hx' hL0)
    have d2 := ((hasDerivAt_id' x).mul (hlog.mul hlog)).inv (mul_ne_zero hx' (mul_ne_zero hL0 hL0))
    have h := ((d1.const_mul 2).add d2).const_mul (-(Real.exp 1 ^ 2 / 2))
    refine h.congr_deriv ?_
    rw [ρ]
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hpos : ∀ x ∈ Set.Ioi (Real.exp 1), 0 ≤ x * ρ x := by
    intro x hx
    have hx0 : 0 < x := (Real.exp_pos 1).trans hx
    have hL : 1 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt hx)
      rwa [Real.log_exp] at h
    have hL0 : 0 < Real.log x := by linarith
    rw [ρ]
    exact mul_nonneg hx0.le (mul_nonneg (by positivity)
      (div_nonneg (by nlinarith) (mul_pos (pow_pos hx0 3) (pow_pos hL0 3)).le))
  have hlim : Tendsto (fun y => -(Real.exp 1 ^ 2 / 2) *
      (2 * (y * Real.log y)⁻¹ + (y * (Real.log y * Real.log y))⁻¹)) atTop (nhds 0) := by
    have h1 : Tendsto (fun y => y * Real.log y) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
    have h2 : Tendsto (fun y => y * (Real.log y * Real.log y)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop)
    have h3 := (((tendsto_inv_atTop_zero.comp h1).const_mul 2).add
      (tendsto_inv_atTop_zero.comp h2)).const_mul (-(Real.exp 1 ^ 2 / 2))
    rw [mul_zero, zero_add, mul_zero] at h3
    exact h3
  refine ⟨?_, ?_⟩
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF hpos hlim]
    simp only [Real.log_exp]
    have hinv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
    linear_combination (3 / 2 * Real.exp 1) * hinv
  · intro hI
    have hG : ∀ x ∈ Set.Ioi (Real.exp 1), HasDerivAt (fun y => Real.exp 1 ^ 2 / 2 *
        (2 * Real.log (Real.log y) + (-3 * (Real.log y)⁻¹ - (Real.log y * Real.log y)⁻¹)))
        (x ^ 2 * ρ x) x := by
      intro x hx
      have hx0 : 0 < x := (Real.exp_pos 1).trans hx
      have hx' : x ≠ 0 := hx0.ne'
      have hL : 1 ≤ Real.log x := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt hx)
        rwa [Real.log_exp] at h
      have hL0 : Real.log x ≠ 0 := (by linarith : (0 : ℝ) < Real.log x).ne'
      have hlog := Real.hasDerivAt_log hx'
      have h := (((hlog.log hL0).const_mul 2).add (((hlog.inv hL0).const_mul (-3)).sub
        ((hlog.mul hlog).inv (mul_ne_zero hL0 hL0)))).const_mul (Real.exp 1 ^ 2 / 2)
      refine h.congr_deriv ?_
      rw [ρ]
      simp only [Pi.mul_apply]
      field_simp
      ring
    have k1 : Tendsto (fun y => 2 * Real.log (Real.log y)) atTop atTop :=
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop two_pos
    have k2 : Tendsto (fun y => -3 * (Real.log y)⁻¹ - (Real.log y * Real.log y)⁻¹) atTop
        (nhds (-3 * 0 - 0)) :=
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (-3)).sub
        (tendsto_inv_atTop_zero.comp
          (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop))
    have hGtop := (k1.atTop_add k2).const_mul_atTop (by positivity : (0 : ℝ) < Real.exp 1 ^ 2 / 2)
    exact not_tendsto_nhds_of_tendsto_atTop hGtop _
      (tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hG hI)
