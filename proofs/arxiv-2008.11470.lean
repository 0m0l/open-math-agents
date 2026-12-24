import OMAStatements.S_arxiv_2008_11470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  split_ifs with hz
  · subst hz; simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 := by
      simp [hz, hpi, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc, Complex.sin, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_one]
    have e1 : Complex.I * ↑Real.pi * z * 1 = ↑Real.pi * z * Complex.I := by ring
    have e2 : Complex.I * ↑Real.pi * z * (-1) = -(↑Real.pi * z) * Complex.I := by ring
    rw [e1, e2]
    generalize Complex.exp (↑Real.pi * z * Complex.I) = B
    generalize Complex.exp (-(↑Real.pi * z) * Complex.I) = A
    have h3 : (B - A) / (Complex.I * ↑Real.pi * z) = (B - A) * Complex.I⁻¹ / (↑Real.pi * z) := by
      field_simp
    rw [h3, Complex.inv_I]
    field_simp
    ring
