import OMAStatements.S_mo_252909
import Mathlib

namespace OMA.MO252909

open OMA.S_mo_252909

open OMA.S_mo_252909

theorem main' : 
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    (A * B).trace = (B * A).trace ∧ (A * B).det = A.det * B.det ∧
      (∀ d : Fin n → ℂ, (Matrix.diagonal d).trace = ∑ i, d i ∧
        (Matrix.diagonal d).det = ∏ i, d i)
    := by
  intro n A B
  exact ⟨Matrix.trace_mul_comm A B, Matrix.det_mul A B, fun d => ⟨Matrix.trace_diagonal d, Matrix.det_diagonal⟩⟩

end OMA.MO252909

theorem OMA.solution : type_of% @OMA.S_mo_252909.main := by
  exact OMA.MO252909.main'
