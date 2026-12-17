import OMAStatements.S_mo_368623

/-!
MO 368623: nonnegative matrices with large norm ratio (claim is true)

Idea: with t = exp (C^3) > C^3 take A = [[0, t, 0, 0], [1/t, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]].
Then A^2 = I and A^3 = A, so ||A^2|| = 1 and ||A^3|| >= t (max row sum); simp computes it all.
-/

open Real Matrix

theorem OMA.solution : type_of% @OMA.S_mo_368623.main := fun C hC => by
  refine ⟨!![0, rexp (C^3), 0, 0; (rexp (C^3))⁻¹, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], ?_, ?_, ?_⟩ <;>
    simp [Fin.forall_fin_succ, exp_nonneg, pow_succ, lt_rpow_inv_iff_of_pos hC.le,
      linfty_opNorm_def, Fin.univ_succ, (lt_add_one _).trans_le (add_one_le_exp _)]
