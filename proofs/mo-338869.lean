import OMAStatements.S_mo_338869

namespace OMA.P_mo_338869

lemma roots_ok (z : ℂ) (h : z ^ 2 + 1 / 2 = 0) : z.im ≠ 0 ∧ ‖z‖ < 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hmul : z.re * z.im = 0 := by linarith
  have hr : z.re = 0 := by
    rcases mul_eq_zero.mp hmul with h1 | h1
    · exact h1
    · rw [h1] at hre; nlinarith [sq_nonneg z.re]
  rw [hr] at hre
  have him2 : z.im * z.im = 1 / 2 := by linarith
  refine ⟨fun h0 => by rw [h0] at him2; norm_num at him2, ?_⟩
  have hn : ‖z‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hr]
    linarith
  nlinarith [norm_nonneg z]

end OMA.P_mo_338869

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  refine ⟨!![0, -4; 1/8, 0], !![0, 1/2; -1, 0], ?_, ?_, ?_⟩
  · intro z hz
    apply OMA.P_mo_338869.roots_ok
    rw [Matrix.charpoly_fin_two] at hz
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    linear_combination hz
  · intro z hz
    apply OMA.P_mo_338869.roots_ok
    rw [Matrix.charpoly_fin_two] at hz
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    linear_combination hz
  · intro x hx
    have hAB : (!![0, -4; 1/8, 0] * !![0, 1/2; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![4, 1/16] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpow : ∀ n : ℕ, |((Matrix.diagonal ![(4 : ℝ), 1/16]) ^ n *ᵥ x) 0| = 4 ^ n * |x 0| := by
      intro n
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal]
      simp [abs_mul]
    simp_rw [hAB, hpow]
    exact Filter.Tendsto.atTop_mul_const (abs_pos.mpr hx)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
