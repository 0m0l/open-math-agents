import OMAStatements.S_mo_423730
import Mathlib

/-!
Since D c = E c = 0, the Leibniz rule pulls c out of every derivative. Expanding all brackets with
the Leibniz rule and rewriting each E (D x) as D (E x) (the derivations commute), the identity becomes
a polynomial identity in the first and second derivatives, which ring checks.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [OMA.S_mo_423730.bracket, Derivation.leibniz, map_sub, smul_eq_mul, hcD, hcE, hcomm,
    mul_zero, add_zero]
  ring
