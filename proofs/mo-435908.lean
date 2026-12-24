import OMAStatements.S_mo_435908
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_435908.main := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (4/5 : ℂ) * cexp ((3/5 : ℂ) * (t : ℂ) * I))
      ((4/5 : ℂ) * cexp ((3/5 : ℂ) * (t : ℂ) * I) * ((3/5 : ℂ) * I)) t := by
    intro t
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => (3/5 : ℂ) * (t : ℂ) * I) ((3/5 : ℂ) * I) t := by
      simpa using (h0.const_mul (3/5 : ℂ)).mul_const I
    have h2 := (h1.cexp).const_mul (4/5 : ℂ)
    rw [mul_assoc]
    exact h2
  have hderiv1 : deriv (fun t : ℝ => (4/5 : ℂ) * cexp ((3/5 : ℂ) * (t : ℂ) * I))
      = fun t : ℝ => (4/5 : ℂ) * cexp ((3/5 : ℂ) * (t : ℂ) * I) * ((3/5 : ℂ) * I) :=
    funext fun t => (hd1 t).deriv
  have hnorm : ∀ x : ℝ, ‖(4/5 : ℂ) * cexp ((3/5 : ℂ) * (x : ℂ) * I)‖ = 4/5 := by
    intro x
    have : (3/5 : ℂ) * (x : ℂ) * I = ((3/5 * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I]
    norm_num
  refine ⟨fun p => (4/5 : ℂ) * cexp ((3/5 : ℂ) * (p.1 : ℂ) * I), ⟨?_, ?_⟩, ?_⟩
  · have hc : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact contDiff_const.mul ((contDiff_const.mul hc).mul contDiff_const).cexp
  · intro x y
    simp only [hnorm]
    rw [hderiv1]
    have h3 : deriv (fun t : ℝ => (4/5 : ℂ) * cexp ((3/5 : ℂ) * (t : ℂ) * I) * ((3/5 : ℂ) * I)) x
        = (4/5 : ℂ) * cexp ((3/5 : ℂ) * (x : ℂ) * I) * ((3/5 : ℂ) * I) * ((3/5 : ℂ) * I) :=
      ((hd1 x).mul_const _).deriv
    rw [h3]
    simp only [deriv_const']
    have hI : I * I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (-(4/5 : ℂ) * cexp ((3/5 : ℂ) * (x : ℂ) * I) * (9/25)) * hI
  · rintro ⟨c, d, f, h⟩
    have hne : ∀ x : ℝ, (4/5 : ℂ) * cexp ((3/5 : ℂ) * (x : ℂ) * I) ≠ 0 := fun x =>
      mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have h00 := h 0 0 le_rfl
    simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      at h00
    have hd : d = 0 := by
      by_contra hd
      have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      have h0p := h 0 (Real.pi / d) le_rfl
      have he : (d : ℂ) * ((Real.pi / d : ℝ) : ℂ) * I = (Real.pi : ℂ) * I := by
        push_cast; field_simp
      simp only [zero_mul, add_zero] at h0p
      rw [he, Complex.exp_pi_mul_I, ← h00] at h0p
      have : (2 : ℂ) * ((4/5 : ℂ) * cexp ((3/5 : ℂ) * (c.1 : ℂ) * I)) = 0 := by
        linear_combination h0p
      exact hne c.1 (by simp at this)
    subst hd
    have hr : (0 : ℝ) ≤ 5 * Real.pi / 6 := by positivity
    have ha := h (5 * Real.pi / 6) 0 hr
    have hb := h (5 * Real.pi / 6) Real.pi hr
    simp only [Real.cos_zero, Real.cos_pi, mul_one, Int.cast_zero, zero_mul,
      Complex.exp_zero] at ha hb
    have e1 : (3/5 : ℂ) * ((c.1 + 5 * Real.pi / 6 : ℝ) : ℂ) * I
        = (3/5 : ℂ) * (c.1 : ℂ) * I + (Real.pi : ℂ) / 2 * I := by push_cast; ring
    have e2 : (3/5 : ℂ) * ((c.1 + 5 * Real.pi / 6 * -1 : ℝ) : ℂ) * I
        = (3/5 : ℂ) * (c.1 : ℂ) * I + -((Real.pi : ℂ) / 2 * I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_pi_div_two_mul_I] at ha
    rw [e2, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I] at hb
    have : (4/5 : ℂ) * cexp ((3/5 : ℂ) * (c.1 : ℂ) * I) * (2 * I) = 0 := by
      linear_combination ha - hb
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact hne c.1 ((mul_eq_zero.mp this).resolve_right h2I)
