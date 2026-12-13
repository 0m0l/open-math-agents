import OMAStatements.S_mo_491660
import Mathlib

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_491660.main := by
  refine ⟨?_, ⟨fun e => ?_⟩⟩
  · let _ := Ring.compatibleRingOfRing (AlgebraicClosure ℚ)
    let _ := Ring.compatibleRingOfRing (AlgebraicClosure (RatFunc ℚ))
    exact Language.Theory.IsComplete.models_elementarily_equivalent
      (Field.ACF_isComplete (Or.inr rfl)) _ _
  · set X : AlgebraicClosure (RatFunc ℚ) := algebraMap (RatFunc ℚ) _ RatFunc.X
    have hy : IsAlgebraic ℚ (e.symm X) := by
      have := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic (e.symm X)
      convert this using 1 <;> first | rfl | exact Subsingleton.elim _ _
    have hX : IsAlgebraic ℚ X := by
      have := hy.algHom (RingHom.toRatAlgHom e.toRingHom)
      simpa using this
    have h2 : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
      (isAlgebraic_algebraMap_iff (algebraMap (RatFunc ℚ) _).injective).1 hX
    exact RatFunc.transcendental_X (by convert h2 using 1 <;> first | rfl | exact Subsingleton.elim _ _)
