import OMAStatements.S_arxiv_2010_01458

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hI0 : (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) ≠ 0 := by
    intro h0
    apply hF
    unfold OMA.S_arxiv_2010_01458.activationFourier
    rw [h0, mul_zero]
  have hact : (2 * (Real.pi : ℂ) * OMA.S_arxiv_2010_01458.activationFourier σ a) =
      ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) := by
    unfold OMA.S_arxiv_2010_01458.activationFourier
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  have hshift :
      (∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I)) =
        ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * (t - a⁻¹ * ξ) * Complex.I) := by
    have h1 := MeasureTheory.integral_add_left_eq_self
      (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * (t - a⁻¹ * ξ) * Complex.I))
      (μ := MeasureTheory.volume) (a⁻¹ * ξ)
    convert h1 using 2
    ext b
    simp [add_sub_cancel_left]
  have hmul :
      (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * (t - a⁻¹ * ξ) * Complex.I)) =
        Complex.exp ((ξ : ℂ) * Complex.I) *
          ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext t
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hexp : Complex.exp (-(a : ℂ) * ((t : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((ξ : ℂ) * Complex.I) * Complex.exp (-(a : ℂ) * t * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [haC]
      ring
    have hexp' : Complex.exp (-(a : ℂ) * (↑t - ↑a⁻¹ * ↑ξ) * Complex.I) =
        Complex.exp ((ξ : ℂ) * Complex.I) * Complex.exp (-(a : ℂ) * t * Complex.I) := by
      simpa using hexp
    rw [hexp']
    ring
  rw [hact, hshift, hmul, mul_left_comm, inv_mul_cancel₀ hI0, mul_one]
