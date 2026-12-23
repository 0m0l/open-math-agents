import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Finiteness

namespace OMA.S_mo_112241

/-- Main theorem for `mo-112241` (Nagao's theorem and its multivariable extension):
    For any field `F` and any `m ≥ 1`, the general linear group
    `GL₂(F[x₁, ..., xₘ])` over the multivariable polynomial ring `MvPolynomial (Fin m) F`
    is not finitely generated (`¬ Group.FG`), and in particular fails finiteness property `FP₁`. -/
theorem main :
    ∀ (F : Type) [Field F] (m : Nat), 1 ≤ m →
      ¬ Group.FG (Matrix.GeneralLinearGroup (Fin 2) (MvPolynomial (Fin m) F)) := by
  sorry

end OMA.S_mo_112241
