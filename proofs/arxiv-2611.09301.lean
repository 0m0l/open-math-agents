import OMAStatements.S_arxiv_2611_09301
import Mathlib
open Matrix OMA.S_arxiv_2611_09301

private lemma tailB (V : ℝ → ℂ) (N : ℕ) (a : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N a E (k+1)).submatrix Fin.succ Fin.succ = energyBlock V N a E k := by
  ext i j
  simp only [submatrix_apply, energyBlock, Fin.val_succ]
  grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N a E _ _ _
  refine ⟨by simp, by simp [det_fin_one, energyBlock], ?_⟩
  intro k _
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, Fin.zero_succAbove, tailB]
  let M := energyBlock V N a E (k+2)
  have hzero (i : Fin k) : M 0 i.succ.succ = 0 := by simp [M, energyBlock, Fin.val_succ] <;> omega
  change _ + (_ + ∑ i : Fin k, _ * M 0 i.succ.succ * _) = _
  simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  let B := M.submatrix Fin.succ (0 : Fin (k+1)).succ.succAbove
  have hb : B.det = -(a : ℂ) * (energyBlock V N a E k).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hz (i : Fin k) : B i.succ 0 = 0 := by simp [B, M, submatrix_apply, Fin.succAbove, energyBlock, Fin.val_succ] <;> omega
    have he : B.submatrix Fin.succ Fin.succ = energyBlock V N a E k := by
      change _ = _
      rw [← tailB V N a E k, ← tailB V N a E (k+1)]
      ext i j
      simp [B,M,submatrix_apply,Fin.succAbove]
    simp [hz, Fin.zero_succAbove, he, B, M, submatrix_apply, Fin.succAbove, energyBlock]
    tauto
  change _ + (_ * _ * B.det) = _
  rw [hb]
  simp [energyBlock, Fin.val_succ] <;> ring
