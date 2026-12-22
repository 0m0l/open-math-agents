import OMAStatements.S_mo_81417
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN D Dinv
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN']
  · ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN']
  · intro a b c d g h hg
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, g, h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp <;> ring
    · have h1 : g.det = h.det := by
        simp only [g, h, Matrix.det_fin_two_of]; ring
      rw [← h1, hg]
    · exact ⟨c, by simp [h]⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hN'] <;> field_simp
