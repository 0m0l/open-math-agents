import OMAStatements.S_mo_216166
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  intro bracket
  simp only [bracket]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.derivative_X_pow] <;> ring
