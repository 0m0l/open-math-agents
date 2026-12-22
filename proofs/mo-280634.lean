import OMAStatements.S_mo_280634
import Mathlib

/-!
Direct computation: expand the derivatives with the product rule and evaluate at 1.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [OMA.S_mo_280634.f, derivative_sq] <;> ring
