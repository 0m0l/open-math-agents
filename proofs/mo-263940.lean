import OMAStatements.S_mo_263940
import Mathlib

/-!
This is Mathlib's convergence theorem for the continued fraction expansion
(GenContFract.of_convergence), specialised to the real numbers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263940.main := by
  intro v
  exact GenContFract.of_convergence v
