import OMAStatements.S_mo_218087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218087.main := by
  refine ⟨fun V _ _ l d => ⟨fun h => by simp [← h, smul_smul], fun h => by simp [h, smul_smul]⟩,
    fun P _ L L' d h h' => by rw [smul_sub, h', h, sub_self], fun k => by simp, fun N => ?_⟩
  simp [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
