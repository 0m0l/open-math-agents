import OMAStatements.S_arxiv_2405_09349

open OMA.S_arxiv_2405_09349

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09349.main := by
  intro m r a b hm hr
  dsimp only
  let e := energy m r
  have hpos : 0 < r ^ 2 + m ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg m)
  have he : e ≠ 0 := by
    dsimp only [e, energy]
    exact_mod_cast (Real.sqrt_pos_of_pos hpos).ne'
  have he2 : e ^ 2 = (r : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    dsimp only [e, energy]
    exact_mod_cast Real.sq_sqrt hpos.le
  have hn : (energy m r)⁻¹ ^ 2 * ((r : ℂ) ^ 2 + (m : ℂ) ^ 2) = 1 := by
    rw [← he2, ← mul_pow, inv_mul_cancel₀ he, one_pow]
  simp only [div_eq_mul_inv, ← inv_pow]
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [weights, symbol, sigma1, sigma3, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul] <;>
    first
    | solve | ring
    | solve | linear_combination (a : ℂ) * hn
    | linear_combination (b : ℂ) * hn
