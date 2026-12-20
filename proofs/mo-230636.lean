import OMAStatements.S_mo_230636
import Mathlib

open OMA.S_mo_230636 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230636.main) := by
  intro h
  have := (h 0 0 0 1 (identity 0 0) (mem_connectedComponent)).1
  simp only [extend, identity] at this
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg] at this
  simp at this
  norm_num at this
