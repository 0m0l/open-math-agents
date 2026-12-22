import OMAStatements.S_mo_230847
import Mathlib

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have h : (Q z w).det = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    simp [Q, Matrix.det_fin_two, Complex.mul_conj, Complex.ofReal_add]
  refine ⟨h, ?_⟩
  intro hw
  rw [h, ne_eq, Complex.ofReal_eq_zero]
  rcases hw with hz | hw
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg w))
  · exact ne_of_gt (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr hw))
