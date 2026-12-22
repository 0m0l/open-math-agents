import OMAStatements.S_mo_338869

open OMA.S_mo_338869

namespace OMA.P_mo_338869

private lemma root_prop {z : ℂ} (hz : z ^ 2 + (1 / 2 : ℂ) = 0) :
    z.im ≠ 0 ∧ ‖z‖ < 1 := by
  have hz2 : z ^ 2 = -(1 / 2 : ℂ) := by linear_combination hz
  constructor
  · intro him
    have hre := congr_arg Complex.re hz2
    simp [sq, him] at hre
    linarith [mul_self_nonneg z.re]
  · have hnorm2 : ‖z‖ ^ 2 = 1 / 2 := by
      rw [← norm_pow, hz2]
      norm_num
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith

end OMA.P_mo_338869

theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  refine ⟨!![(0 : ℝ), 2; -(1 / 4), 0], !![(0 : ℝ), -(1 / 4); 2, 0], ?_, ?_, ?_⟩
  · intro z hz
    rw [Matrix.charpoly_fin_two] at hz
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    have hz' : z ^ 2 + (1 / 2 : ℂ) = 0 := by
      norm_num at hz
      linear_combination hz
    exact OMA.P_mo_338869.root_prop hz'
  · intro z hz
    rw [Matrix.charpoly_fin_two] at hz
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    have hz' : z ^ 2 + (1 / 2 : ℂ) = 0 := by
      norm_num at hz
      linear_combination hz
    exact OMA.P_mo_338869.root_prop hz'
  · intro x hx
    have hAB : (!![(0 : ℝ), 2; -(1 / 4), 0] * !![(0 : ℝ), -(1 / 4); 2, 0]) =
        Matrix.diagonal ![(4 : ℝ), 1 / 16] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpow : ∀ n : ℕ,
        |Matrix.mulVec ((!![(0 : ℝ), 2; -(1 / 4), 0] * !![(0 : ℝ), -(1 / 4); 2, 0]) ^ n) x 0| =
        (4 : ℝ) ^ n * |x 0| := by
      intro n
      rw [hAB, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
      simp [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n)]
    simp_rw [hpow]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_mul_const
      (abs_pos.mpr hx)
