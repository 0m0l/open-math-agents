import OMAStatements.S_mo_345869

open OMA.S_mo_345869

private lemma denom_eq_re_im (a p k : ℝ) :
    denom a p k =
      ((2 * p * k * Real.cos (k * a) : ℝ) : ℂ) +
      ((-( (p ^ 2 + k ^ 2) * Real.sin (k * a)) : ℝ) : ℂ) * Complex.I := by
  unfold denom
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma denom_norm_sq (a p k : ℝ) :
    ‖denom a p k‖ ^ 2 =
      4 * p ^ 2 * k ^ 2 + (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 := by
  rw [denom_eq_re_im, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hsc := Real.sin_sq_add_cos_sq (k * a)
  linear_combination 4 * p ^ 2 * k ^ 2 * hsc

private lemma denom_ne_zero {a p k : ℝ} (hp : p > 0) (hk : k ≠ 0) :
    denom a p k ≠ 0 := by
  intro h
  have hsq := denom_norm_sq a p k
  rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
  have h1 : 4 * p ^ 2 * k ^ 2 > 0 := by positivity
  have h2 : (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 ≥ 0 := by positivity
  linarith

private lemma exp_pos_eq (a k : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) =
      Complex.cos ((k * a : ℝ) : ℂ) + Complex.I * Complex.sin ((k * a : ℝ) : ℂ) := by
  have h : Complex.I * (k : ℂ) * (a : ℂ) = ((k * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  ring

private lemma exp_neg_eq (a k : ℝ) :
    Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
      Complex.cos ((k * a : ℝ) : ℂ) - Complex.I * Complex.sin ((k * a : ℝ) : ℂ) := by
  have h : -Complex.I * (k : ℂ) * (a : ℂ) = (-((k * a : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma exp_mul_inv (a k : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h : Complex.I * (k : ℂ) * (a : ℂ) + -Complex.I * (k : ℂ) * (a : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_345869.main := by
  intro a p k hp hk
  have hd : denom a p k ≠ 0 := denom_ne_zero hp hk
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hep : Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) *
      Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h : -Complex.I * (p : ℂ) * (a : ℂ) + Complex.I * (p : ℂ) * (a : ℂ) = 0 := by ring
    rw [h, Complex.exp_zero]
  have hpos := exp_pos_eq a k
  have hneg := exp_neg_eq a k
  have hmul := exp_mul_inv a k
  refine ⟨?_, ?_, ?_⟩
  · -- Existence
    refine ⟨(((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
        Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)),
      (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
        Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1 + B = C + D
      unfold transCoeff reflCoeff
      rw [hpos, hneg]
      have hAe : 2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) / denom a p k *
          Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) = 2 * (p : ℂ) * (k : ℂ) / denom a p k := by
        calc 2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) / denom a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))
            = 2 * (p : ℂ) * (k : ℂ) * (Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))) / denom a p k := by ring
          _ = 2 * (p : ℂ) * (k : ℂ) / denom a p k := by rw [hep, mul_one]
      rw [mul_assoc (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))),
          mul_assoc (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))),
          hAe]
      field_simp [hd, hkC]
      unfold denom
      ring
    · -- p * (1 - B) = k * (C - D)
      unfold transCoeff reflCoeff
      rw [hpos, hneg]
      have hAe : 2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) / denom a p k *
          Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) = 2 * (p : ℂ) * (k : ℂ) / denom a p k := by
        calc 2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) / denom a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))
            = 2 * (p : ℂ) * (k : ℂ) * (Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))) / denom a p k := by ring
          _ = 2 * (p : ℂ) * (k : ℂ) / denom a p k := by rw [hep, mul_one]
      rw [mul_assoc (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))),
          mul_assoc (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))),
          hAe]
      field_simp [hd, hkC]
      unfold denom
      ring
    · -- C e^{ika} + D e^{-ika} = A e^{ipa}
      have hmul' : Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) = 1 := by
        rw [mul_comm]; exact hmul
      calc (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
            Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) +
          (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
            Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))
          = (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              (Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (a : ℂ))) +
            (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) := by ring
        _ = (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ)) + ((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) *
              (transCoeff a p k * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))) := by
            rw [hmul, hmul']; ring
        _ = transCoeff a p k * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) := by
            field_simp [hkC]; ring
    · -- k * (C e^{ika} - D e^{-ika}) = p * A e^{ipa}
      have hmul' : Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) = 1 := by
        rw [mul_comm]; exact hmul
      calc (k : ℂ) * ((((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) -
            (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)))
          = (k : ℂ) * ((((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              (Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * (a : ℂ))) -
            (((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) * transCoeff a p k *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)))) := by ring
        _ = (k : ℂ) * (((k : ℂ) + (p : ℂ)) / (2 * (k : ℂ)) - ((k : ℂ) - (p : ℂ)) / (2 * (k : ℂ))) *
              (transCoeff a p k * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))) := by
            rw [hmul, hmul']; ring
        _ = (p : ℂ) * transCoeff a p k * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) := by
            field_simp [hkC]; ring
  · -- Uniqueness
    intro A B C D ⟨h1, h2, h3, h4⟩
    have hC : 2 * (k : ℂ) * C =
        ((k : ℂ) + (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) := by
      have hadd : 2 * (k : ℂ) * C * Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) =
          ((k : ℂ) + (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) := by
        linear_combination (k : ℂ) * h3 + h4
      calc 2 * (k : ℂ) * C
          = 2 * (k : ℂ) * C * (Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) := by rw [hmul, mul_one]
        _ = (2 * (k : ℂ) * C * Complex.exp (Complex.I * (k : ℂ) * (a : ℂ))) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) := by ring
        _ = ((k : ℂ) + (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) := by rw [hadd]
    have hD : 2 * (k : ℂ) * D =
        ((k : ℂ) - (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) := by
      have hsub : 2 * (k : ℂ) * D * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ)) =
          ((k : ℂ) - (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) := by
        linear_combination (k : ℂ) * h3 - h4
      calc 2 * (k : ℂ) * D
          = 2 * (k : ℂ) * D * (Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) := by rw [hmul, mul_one]
        _ = (2 * (k : ℂ) * D * Complex.exp (-Complex.I * (k : ℂ) * (a : ℂ))) *
              Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) := by ring
        _ = ((k : ℂ) - (p : ℂ)) * A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (k : ℂ) * (a : ℂ)) := by rw [hsub]
    have hA_eq : A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) * denom a p k =
        2 * (p : ℂ) * (k : ℂ) := by
      have hsum : 4 * (p : ℂ) * (k : ℂ) =
          ((p : ℂ) + (k : ℂ)) * (2 * (k : ℂ) * C) + ((p : ℂ) - (k : ℂ)) * (2 * (k : ℂ) * D) := by
        linear_combination 2 * (k : ℂ) * (p : ℂ) * h1 + 2 * (k : ℂ) * h2
      rw [hC, hD, hpos, hneg] at hsum
      unfold denom
      linear_combination -(hsum) / 2
    have hA : A = transCoeff a p k := by
      unfold transCoeff
      rw [eq_div_iff hd]
      calc A * denom a p k
          = A * (Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * (a : ℂ))) * denom a p k := by rw [hep, mul_one]
        _ = (A * Complex.exp (Complex.I * (p : ℂ) * (a : ℂ)) * denom a p k) *
              Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) := by ring
        _ = 2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ)) := by
            rw [hA_eq]
    have hB : B = reflCoeff a p k := by
      unfold reflCoeff
      rw [eq_div_iff hd]
      have hdiff : 4 * (p : ℂ) * (k : ℂ) * B =
          ((p : ℂ) - (k : ℂ)) * (2 * (k : ℂ) * C) + ((p : ℂ) + (k : ℂ)) * (2 * (k : ℂ) * D) := by
        linear_combination 2 * (k : ℂ) * (p : ℂ) * h1 - 2 * (k : ℂ) * h2
      rw [hC, hD, hpos, hneg] at hdiff
      have hB_scaled : 4 * (p : ℂ) * (k : ℂ) * (B * denom a p k) =
          4 * (p : ℂ) * (k : ℂ) *
            (-Complex.I * ((p : ℂ) ^ 2 - (k : ℂ) ^ 2) * Complex.sin ((k * a : ℝ) : ℂ)) := by
        linear_combination denom a p k * hdiff -
          2 * Complex.I * ((p : ℂ) ^ 2 - (k : ℂ) ^ 2) * Complex.sin ((k * a : ℝ) : ℂ) * hA_eq
      have h4pk : (4 * (p : ℂ) * (k : ℂ)) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) hpC
        · exact hkC
      exact mul_left_cancel₀ h4pk hB_scaled
    exact ⟨hA, hB⟩
  · -- Unitarity
    unfold transCoeff reflCoeff
    rw [norm_div, norm_div, div_pow, div_pow, ← add_div]
    have hnorm_exp : ‖Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ))‖ = 1 := by
      have h : -Complex.I * (p : ℂ) * (a : ℂ) = ((-(p * a) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖2 * (p : ℂ) * (k : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (a : ℂ))‖ ^ 2 =
        4 * p ^ 2 * k ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, hnorm_exp, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have h2 : ‖-Complex.I * ((p : ℂ) ^ 2 - (k : ℂ) ^ 2) * Complex.sin ((k * a : ℝ) : ℂ)‖ ^ 2 =
        (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 := by
      rw [← Complex.ofReal_sin]
      have hcast : ((p : ℂ) ^ 2 - (k : ℂ) ^ 2) = ((p ^ 2 - k ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, sq_abs, sq_abs]
    rw [h1, h2, denom_norm_sq]
    have hpos_d : 4 * p ^ 2 * k ^ 2 + (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 > 0 := by
      have ha : 4 * p ^ 2 * k ^ 2 > 0 := by positivity
      have hb : (p ^ 2 - k ^ 2) ^ 2 * Real.sin (k * a) ^ 2 ≥ 0 := by positivity
      linarith
    exact div_self (ne_of_gt hpos_d)
