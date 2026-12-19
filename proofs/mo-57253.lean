import OMAStatements.S_mo_57253

-- Original proof: @Masquer (PR #42780).
open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_57253.main := by
  intro t d
  let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; d, 1, 0; 1, -t - 1 - d, 1]
  refine ⟨Lᴴ * L, PosDef.conjTranspose_mul_self L (mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det L).mpr (by simp [L, det_fin_three]))), ?_⟩
  simp [charpoly_fin_two, trace, det_fin_two, Fin.sum_univ_two, submatrix_apply,
    Matrix.mul_apply, Fin.sum_univ_three, L, cons_val]
