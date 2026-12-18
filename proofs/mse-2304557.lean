import OMAStatements.S_mse_2304557

-- @Genbox gave the original eigenvector proof. This normalization is due to @MMexicann.
open OMA.S_mse_2304557

theorem OMA.solution : type_of% @OMA.S_mse_2304557.main := by
  intro x hx
  have h : x ^ 2 = x + 1 := by
    rcases hx with rfl | rfl
    · exact Real.goldenRatio_sq
    · exact Real.goldenConj_sq
  let v : Fin 8 → ℝ := ![-x, x, 0, 1, x-1, 1, 0, -1-x]
  refine ⟨v, fun hv => one_ne_zero (show (1 : ℝ) = 0 from congrFun hv 3), ?_⟩
  funext i
  fin_cases i <;>
    simp +decide [v, matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, entry, Pi.smul_apply] <;>
    nlinarith only [h]
