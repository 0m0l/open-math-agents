import OMAStatements.S_mo_230636
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230636.main) := by
  intro h
  have := (h 0 0 0 1 (OMA.S_mo_230636.identity 0 0) mem_connectedComponent).1
  simp [OMA.S_mo_230636.extend, OMA.S_mo_230636.identity, Matrix.det_fromBlocks_zero₂₁] at this
  norm_num at this
