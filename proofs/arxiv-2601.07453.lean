import OMAStatements.S_arxiv_2601_07453
import Mathlib

open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_07453.main := by
  intro d a ha ξ
  have hb : 0 < ((a : ℂ) * (Real.pi : ℂ)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    positivity
  have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin d)) hb ξ
  have hf : (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) =
      (fun v : EuclideanSpace ℝ (Fin d) => Complex.exp (-((a : ℂ) * (Real.pi : ℂ)) * (‖v‖ : ℂ) ^ 2)) := by
    funext x
    ring_nf
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hf, h, finrank_euclideanSpace_fin]
  congr 1
  · rw [show (Real.pi : ℂ) / ((a : ℂ) * (Real.pi : ℂ)) = (a : ℂ)⁻¹ by field_simp,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm),
      one_div]
  · congr 1
    field_simp
