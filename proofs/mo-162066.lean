import OMAStatements.S_mo_162066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  rintro p q P Q ⟨A, B, rfl, rfl⟩
  exact Matrix.trace_mul_comm A B
