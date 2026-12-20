import OMAStatements.S_arxiv_2010_01458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  set K := ∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I) with hK
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hFK : 2 * (Real.pi : ℂ) * OMA.S_arxiv_2010_01458.activationFourier σ a = K := by
    unfold OMA.S_arxiv_2010_01458.activationFourier
    rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  have hK0 : K ≠ 0 := by
    intro h0; apply hF
    have := hFK; rw [h0] at this
    exact (mul_eq_zero.1 this).resolve_left h2pi
  have hJ : (∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I)) =
      K * Complex.exp ((ξ : ℂ) * Complex.I) := by
    have := MeasureTheory.integral_add_left_eq_self
      (μ := MeasureTheory.volume)
      (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * ((t - a⁻¹ * ξ : ℝ) : ℂ) * Complex.I)) (a⁻¹ * ξ)
    simp only [add_sub_cancel_left] at this
    rw [this, hK, ← MeasureTheory.integral_mul_const]
    congr 1
    ext t
    rw [mul_assoc (σ t) (Complex.exp (-(a : ℂ) * t * Complex.I)), ← Complex.exp_add]
    congr 2
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    push_cast
    field_simp
    ring
  rw [hJ, hFK, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
