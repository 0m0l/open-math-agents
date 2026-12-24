import OMAStatements.S_mo_491660
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_491660.main := by
  refine ⟨?_, ⟨fun e => ?_⟩⟩
  · let _ := Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure (RatFunc ℚ))
    exact Language.Theory.IsComplete.models_elementarily_equivalent
      (Field.ACF_isComplete (Or.inr rfl)) _ _
  · let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    let f := e.symm.toRatAlgEquiv.toAlgHom.comp
      (IsScalarTower.toAlgHom ℚ (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)))
    have h := (isAlgebraic_algHom_iff f f.injective).mp
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (f RatFunc.X))
    exact RatFunc.transcendental_X (by convert h using 1 <;> exact Subsingleton.elim _ _)
