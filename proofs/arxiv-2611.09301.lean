import OMAStatements.S_arxiv_2611_09301
import Mathlib

-- Credit: @Oceanswave
-- In descending site order, deleting row and column zero removes the last
-- potential value. The other nonzero cofactor in row zero has only one
-- nonzero entry in its first column, leaving the block two orders smaller.
open OMA.S_arxiv_2611_09301 Matrix
namespace DirichletBlock
variable (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ)
private noncomputable abbrev block := energyBlock V N α E

private lemma trim (k : ℕ) :
    (block V N α E (k+1)).submatrix Fin.succ Fin.succ = block V N α E k := by
  ext i j
  have sub : k+1-1-(i.val+1)=k-1-i.val := by omega
  simp only [block,energyBlock,submatrix_apply,Fin.val_succ,sub,Nat.add_right_cancel_iff]

private lemma recurrence (k : ℕ) :
    (block V N α E (k+2)).det = (E-V ((k+1:ℕ)/(N:ℝ)))*(block V N α E (k+1)).det -
       (α:ℂ)^2*(block V N α E k).det := by
  let A := block V N α E (k+2)
  let z : Fin (k+1) := 0
  let B := A.submatrix Fin.succ z.succ.succAbove
  have c0 : z.succ.succAbove 0 = 0 := by rw [Fin.succAbove_succ_of_le _ _ (by exact le_rfl)];rfl
  have cs (j : Fin k) : z.succ.succAbove j.succ=j.succ.succ :=
    Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos _)
  have tail : B.submatrix Fin.succ Fin.succ = block V N α E k := by
    calc
      _ = (A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
        ext i j;simp only [B,submatrix_apply,cs]
      _ = _ := by rw [show A.submatrix Fin.succ Fin.succ = _ from trim V N α E (k+1),trim]
  have B00 : B 0 0 = -(α:ℂ) := by simp [B,A,c0,block,energyBlock]
  have Bcol (i : Fin k) : B i.succ 0 = 0 := by
    simp [B,A,c0,block,energyBlock,Fin.val_succ]
  have bdet : B.det = -(α:ℂ)*(block V N α E k).det := by
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    simp [B00,Bcol,tail]
  have A00 : A 0 0 = E - V ((k+1:ℕ)/(N:ℝ)) := by simp [A,block,energyBlock]
  have A01 : A 0 z.succ = -(α:ℂ) := by simp [A,block,energyBlock,z]
  have Arow (j : Fin k) : A 0 j.succ.succ = 0 := by simp [A,block,energyBlock,Fin.val_succ]
  change A.det = _
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Arow,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  change (-1:ℂ)^0 * A 0 0 * (A.submatrix Fin.succ (0 : Fin (k+2)).succAbove).det +
    (-1:ℂ)^1*A 0 z.succ * B.det = _
  rw [Fin.succAbove_zero,show A.submatrix Fin.succ Fin.succ = _ from trim V N α E (k+1),
    A00,A01,bdet]
  ring
end DirichletBlock
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨by simp,fun _ => ?_,fun k _ => DirichletBlock.recurrence V N α E k⟩
  simp [energyBlock]
