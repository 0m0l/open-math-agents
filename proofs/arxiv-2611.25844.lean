import OMAStatements.S_arxiv_2611_25844
import Mathlib

open OMA.S_arxiv_2611_25844 Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hR : 0 < radius x := by unfold radius; positivity
  have hzR : z / Real.sqrt (1 - x ^ 2) = z * radius x := by unfold radius; ring
  rw [hzR]
  set R := radius x
  have e : ∀ ξ : ℝ, Complex.exp (((z * ξ : ℝ) : ℂ) * I) = Complex.exp (((z : ℂ) * I) * ξ) := by
    intro ξ
    push_cast
    ring_nf
  simp_rw [e]
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.sinc_zero]
    field_simp
    ring
  · have hz' : (z : ℂ) ≠ 0 := ofReal_ne_zero.2 hz
    have hc : (z : ℂ) * I ≠ 0 := mul_ne_zero hz' I_ne_zero
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero hz hR.ne')]
    have h1 : Complex.exp ((z : ℂ) * I * (R : ℂ)) =
        Complex.cos ((z : ℂ) * R) + Complex.sin ((z : ℂ) * R) * I := by
      rw [← Complex.exp_mul_I]
      ring_nf
    have h2 : Complex.exp ((z : ℂ) * I * ((-R : ℝ) : ℂ)) =
        Complex.cos ((z : ℂ) * R) - Complex.sin ((z : ℂ) * R) * I := by
      rw [show (z : ℂ) * I * ((-R : ℝ) : ℂ) = (-((z : ℂ) * R)) * I by push_cast; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h1, h2]
    push_cast
    field_simp
    ring
