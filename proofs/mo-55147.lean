import OMAStatements.S_mo_55147

/-! Evaluate the density integral by differentiating an explicit antiderivative. -/

open Real ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_55147.main := by
  have ftc (L : ℝ) :
      (∫ u in (0:ℝ)..1, u * sin (π * u) * exp (L * u)) =
        π * (exp L * ((L ^ 2 + π ^ 2) - 2 * L) - 2 * L) / (L ^ 2 + π ^ 2) ^ 2 := by
    have hD : L ^ 2 + π ^ 2 ≠ 0 := by positivity
    set D := L ^ 2 + π ^ 2 with hDdef
    let F : ℝ → ℝ := fun u => exp (L * u) *
      (u * (L * sin (π * u) - π * cos (π * u)) / D -
        ((L ^ 2 - π ^ 2) * sin (π * u) - 2 * L * π * cos (π * u)) / D ^ 2)
    have hderiv : ∀ u : ℝ, HasDerivAt F (u * sin (π * u) * exp (L * u)) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => π * u) π u := by
        simpa using (hasDerivAt_id u).const_mul π
      have h2 : HasDerivAt (fun u : ℝ => L * u) L u := by
        simpa using (hasDerivAt_id u).const_mul L
      have hs := h1.sin
      have hc := h1.cos
      have he := h2.exp
      have hG := ((((hasDerivAt_id u).mul ((hs.const_mul L).sub (hc.const_mul π))).div_const D).sub
        ((((hs.const_mul (L ^ 2 - π ^ 2)).sub (hc.const_mul (2 * L * π)))).div_const (D ^ 2)))
      refine (he.mul hG).congr_deriv ?_
      simp only [id, Pi.sub_apply, Pi.mul_apply]
      field_simp
      rw [hDdef]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)]
    · simp only [F, mul_zero, mul_one, exp_zero, sin_zero, cos_zero, sin_pi,
        cos_pi, zero_mul, one_mul]
      field_simp
      ring
    · apply Continuous.intervalIntegrable
      fun_prop

  have pointwise (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      betaPDFReal u (1-u) x * betaPDFReal 2 1 u =
        2 / (π * x) * (u * sin (π * u) * exp ((log x - log (1 - x)) * u)) := by
    obtain ⟨hx0, hx1⟩ := hx
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      simp [betaPDFReal, beta, Gamma_zero]
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · subst h1
      simp [betaPDFReal, beta, Gamma_zero]
    have hb21 : beta 2 1 = 1 / 2 := by
      have h3 : Gamma (2 + 1) = 2 * Gamma 2 := Gamma_add_one (by norm_num)
      simp only [beta, Gamma_two, Gamma_one, h3]
      norm_num
    have hbu : beta u (1 - u) = π / sin (π * u) := by
      simp only [beta, Gamma_mul_Gamma_one_sub, add_sub_cancel, Gamma_one, div_one]
    have hsin : 0 < sin (π * u) := by
      apply sin_pos_of_pos_of_lt_pi
      · positivity
      · nlinarith [pi_pos]
    have hpdf2 : betaPDFReal 2 1 u = 2 * u := by
      simp only [betaPDFReal, h0, h1, and_self, if_true, hb21]
      norm_num
    have hx1' : 0 < 1 - x := by linarith
    have hpdfu : betaPDFReal u (1 - u) x =
        sin (π * u) / π * (exp (log x * (u - 1)) *
          exp (log (1 - x) * (1 - u - 1))) := by
      simp only [betaPDFReal, hx0, hx1, and_self, if_true, hbu,
        rpow_def_of_pos hx0, rpow_def_of_pos hx1']
      field_simp
    have hexp : exp ((log x - log (1 - x)) * u) =
        exp (log x * (u - 1)) * exp (log (1 - x) * (1 - u - 1)) *
          exp (log x) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [exp_log hx0] at hexp
    rw [hpdfu, hpdf2, hexp]
    have : (0:ℝ) < π := pi_pos
    field_simp
  intro x hx
  have hL : log (x / (1 - x)) = log x - log (1 - x) :=
    log_div hx.1.ne' (by linarith [hx.2])
  rw [intervalIntegral.integral_congr (g := fun u => 2 / (π * x) *
      (u * sin (π * u) * exp ((log x - log (1 - x)) * u)))]
  · rw [intervalIntegral.integral_const_mul, ftc, hL]
    have : (0:ℝ) < π := pi_pos
    have hx0 : x ≠ 0 := hx.1.ne'
    have hD : (log x - log (1 - x)) ^ 2 + π ^ 2 ≠ 0 := by positivity
    field_simp
  · intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact pointwise x hx u hu
