import OMAStatements.S_mo_180406

open Matrix
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_180406.main := by
  intro n k S hn _ hS _ R
  have hright : S * R = 1 := by
    simp only [R, ← Matrix.mul_assoc]
    refine Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_surjective_iff_isUnit.1 ?_))
    change Function.Surjective (S * Sᵀ).mulVecLin
    exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, Module.finrank_pi] using (Matrix.rank_self_mul_transpose S).trans hS))
  have hp : 0 < ‖R‖ := norm_pos_iff.2 fun h => by simpa [h] using congrFun₂ hright ⟨0, hn⟩ ⟨0, hn⟩
  refine ⟨inv_pos.2 hp, fun m A _ _ => ⟨?_, by simpa only [mul_comm ‖S‖] using Matrix.frobenius_norm_mul A S⟩⟩
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp]
  simpa only [Matrix.mul_assoc, hright, Matrix.mul_one] using Matrix.frobenius_norm_mul (A * S) R
