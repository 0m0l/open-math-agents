import OMAStatements.S_mo_219455
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_219455.main := by
  refine ⟨0, (Functor.const _).obj (GrpCat.of PUnit), fun ⟨e⟩ => ?_, fun f => ⟨show (0 : Polynomial ℚ).Gal ≃* PUnit from .ofUnique⟩⟩
  exact not_subsingleton (ULift (Multiplicative ℤ)) (Function.Injective.subsingleton (β := PUnit) (e.app (GrpCat.of (ULift (Multiplicative ℤ)))).groupIsoToMulEquiv.symm.injective)
