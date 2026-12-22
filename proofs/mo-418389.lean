import OMAStatements.S_mo_418389
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hconn hη _
  haveI : IsConnected (AsSmall.{u_1} WalkingParallelPair) :=
    isConnected_of_equivalent AsSmall.equiv
  haveI : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv (AsSmall.equiv.{0, 0, u_1}).symm _
  haveI : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) :=
    preservesLimitsOfShape_of_natIso (Iso.refl _ : T.toFunctor ≅ T.free ⋙ T.forget)
  haveI : PreservesLimitsOfShape WalkingParallelPair T.free :=
    preservesLimitsOfShape_of_reflects_of_preserves T.free T.forget
  haveI : T.free.ReflectsIsomorphisms := by
    constructor
    intro A B f hf
    have h1 : IsIso (T.map f) := by
      have : IsIso (T.forget.map (T.free.map f)) := inferInstance
      exact this
    exact (hη f).isIso_fst_of_isIso
  haveI : Comonad.PreservesLimitOfIsCoreflexivePair T.free := by
    first | (constructor; intros; infer_instance) | (intros; infer_instance)
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv
