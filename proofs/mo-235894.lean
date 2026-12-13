import OMAStatements.S_mo_235894
import Mathlib

/-!
Evaluation is additive and multiplicative, and T_k evaluated at cos θ is cos (k θ)
(Polynomial.Chebyshev.T_real_cos), so the two sums agree term by term.
-/

open Polynomial Polynomial.Chebyshev in
theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [eval_mul, eval_C, T_real_cos, Int.cast_natCast]
