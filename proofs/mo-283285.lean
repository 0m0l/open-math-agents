import OMAStatements.S_mo_283285
import Mathlib

namespace OMA.W215

open OMA.S_mo_283285

lemma esymm : ∀ i : Fin (2 + 2), finSumFinEquiv.symm i =
    ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] i := by decide

lemma detC (x : ℝ) : detAt (block (1 : Square 2) !![1,1;1,1] !![3,1;1,3]) x =
    (x - 1) * (x - 2) * (x ^ 2 - 5 * x + 8) := by
  unfold detAt block
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, esymm, Matrix.one_apply, Fin.succAbove]
  ring

lemma detD (x : ℝ) : detAt (block (1 : Square 2) !![1,1;1,1] !![3,-1;-1,3]) x =
    (x - 1) * (x - 4) * (x ^ 2 - 3 * x + 6) := by
  unfold detAt block
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, esymm, Matrix.one_apply, Fin.succAbove]
  ring

lemma toep (d u : ℝ) : TridiagonalToeplitz (!![d,u;u,d] : Square 2) := by
  refine ⟨d, u, u, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp

end OMA.W215

open OMA.S_mo_283285 in
theorem OMA.solution : type_of% @OMA.S_mo_283285.main := by
  refine ⟨2, 1, !![1,1;1,1], !![3,1;1,3], !![3,-1;-1,3], 2, 4, ?_, OMA.W215.toep 1 1,
    OMA.W215.toep 3 1, OMA.W215.toep 3 (-1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : Square 2) = !![1,0;0,1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]; exact OMA.W215.toep 1 0
  · simp
  · exact Commute.one_left _
  · exact Commute.one_left _
  · show _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · exact Commute.one_left _
  · show _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro x
    simp [detAt, Matrix.det_fin_two]
  · constructor
    · show detAt _ 2 = 0
      rw [OMA.W215.detC]; ring
    · intro x hx
      have hx' : detAt _ x = 0 := hx
      rw [OMA.W215.detC] at hx'
      by_contra h
      rw [not_le] at h
      have h1 : 0 < (x - 1) * (x - 2) := by nlinarith
      have h2 : 0 < x ^ 2 - 5 * x + 8 := by nlinarith [sq_nonneg (x - 5/2)]
      have := mul_pos h1 h2
      linarith
  · constructor
    · show detAt _ 4 = 0
      rw [OMA.W215.detD]; ring
    · intro x hx
      have hx' : detAt _ x = 0 := hx
      rw [OMA.W215.detD] at hx'
      by_contra h
      rw [not_le] at h
      have h1 : 0 < (x - 1) * (x - 4) := by nlinarith
      have h2 : 0 < x ^ 2 - 3 * x + 6 := by nlinarith [sq_nonneg (x - 3/2)]
      have := mul_pos h1 h2
      linarith
  · norm_num
