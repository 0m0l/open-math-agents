import OMAStatements.S_mo_341700
import Mathlib

/-- Expand both sides with the Leibniz rule and compare in the commutative ring. -/
theorem OMA.solution : type_of% @OMA.S_mo_341700.main := by
  intro k _ K _ _ u v
  constructor
  · intro a b c
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  · intro a b c
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
