import OMAStatements.S_mo_444650
import Mathlib

open OMA.S_mo_444650 in
theorem OMA.solution : type_of% @OMA.S_mo_444650.main := by
  intro g t x y
  simp only [plq, pl, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul]
  ring
