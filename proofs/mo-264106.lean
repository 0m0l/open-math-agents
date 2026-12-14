import OMAStatements.S_mo_264106
import Mathlib

open OMA.S_mo_264106

theorem OMA.solution : type_of% @OMA.S_mo_264106.main := by
  refine ⟨fun A _ a b c => (mul_assoc a b c).symm, ?_⟩
  intro A _ h0 ⟨x, hx⟩ hinj
  apply hx
  apply hinj
  apply Subtype.ext
  ext b
  simp [h0]
