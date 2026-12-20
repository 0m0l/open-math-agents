import OMAStatements.S_arxiv_2010_01458

open OMA.S_arxiv_2010_01458 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hfour
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hdenom : 2 * (Real.pi : ℂ) * activationFourier σ a =
      ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * (t : ℂ) * Complex.I) := by
    rw [activationFourier, ← mul_assoc, mul_inv_cancel₀ hpiC, one_mul]
  have hfactor : ∀ b : ℝ,
      σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * (b : ℂ) * Complex.I) =
        Complex.exp ((ξ : ℂ) * Complex.I) *
          (σ (a⁻¹ * ξ + b) *
            Complex.exp (-(a : ℂ) * ((a⁻¹ * ξ + b : ℝ) : ℂ) * Complex.I)) := by
    intro b
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [haC]
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_add_left_eq_self
    (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * (t : ℂ) * Complex.I)) (a⁻¹ * ξ),
    ← hdenom, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero hpiC hfour), mul_one]
