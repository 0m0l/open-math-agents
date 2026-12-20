import OMAStatements.S_mo_404475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  norm_num [Finset.sum_Icc_succ_top]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) = (Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp
