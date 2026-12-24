import OMAStatements.S_mo_371427
import Mathlib

/-! The map is the inverse of Mathlib's `MvPolynomial.mkDerivationEquiv`. -/

theorem OMA.solution : type_of% @OMA.S_mo_371427.main :=
  (MvPolynomial.mkDerivationEquiv ℚ).symm.bijective
