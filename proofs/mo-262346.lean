import OMAStatements.S_mo_262346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.one.submatrix block
  · have h : ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block)
        = ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id) *
          ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [h]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    exact (Matrix.rank_le_card_width _).trans (by simp)
  · intro i
    simp [Matrix.one_apply]
  · intro i j hij
    simp [Matrix.one_apply, hij]
