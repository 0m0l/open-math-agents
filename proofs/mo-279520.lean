import OMAStatements.S_mo_279520
import Mathlib

open Polynomial OMA.S_mo_279520

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  unfold P₄ P₃ P₂ P₁
  simp [derivative_mul, derivative_X_pow]
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have hh := congrArg (Polynomial.eval (0 : ℤ)) h
  norm_num at hh
