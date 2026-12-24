import OMAStatements.S_arxiv_2512_12418
import Mathlib

open OMA.S_arxiv_2512_12418

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_12418.main := by
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · simp [A, Matrix.det_fin_three]
  · have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    have hb : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 - 1/2), sq_nonneg (x 1 + 1/2), sq_nonneg (x 1), sq_nonneg (x 1 ^ 2 - 1)]
    have hc : x 2 = 0 := by rw [← h1, hb]; norm_num
    rcases mul_eq_zero.1 (show x 0 * (x 0 - 1) = 0 by nlinarith) with h | h
    · left; funext i; fin_cases i <;> simp [h, hb, hc]
    · right; funext i; fin_cases i <;> simp [hb, hc] <;> linarith
  · rintro (rfl | rfl) <;> intro i <;> fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
