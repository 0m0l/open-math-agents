import OMAStatements.S_mo_265071
import Mathlib

-- Problem: mo-265071
-- Upstream: https://mathoverflow.net/questions/265071
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


theorem OMA.solution : type_of% @OMA.S_mo_265071.main := by
  intro k _ C _ _ _ shift tau _ _ finiteHom serre
  let e : ∀ Y X : C, (Y ⟶ X) ≃ₗ[k] (shift.functor.obj Y ⟶ shift.functor.obj X) :=
    fun Y X => LinearEquiv.ofBijective (Functor.mapLinearMap k shift.functor)
      ⟨fun _ _ h => shift.functor.map_injective h, fun g => shift.functor.map_surjective g⟩
  refine ⟨⟨fun X Y => (serre.pairing X (shift.functor.obj Y)).trans
    (LinearEquiv.dualMap (e Y (tau.functor.obj X))), ?_⟩, ?_⟩
  · intro X X' Y Y' a b f g
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [serre.natural]
    congr 1
    simp [e, Functor.mapLinearMap]
  · intro X Y
    have :=finiteHom Y (tau.functor.obj X)
    exact ⟨((serre.pairing X (shift.functor.obj Y)).trans
      (LinearEquiv.dualMap (e Y (tau.functor.obj X)))).trans
      (LinearEquiv.ofFinrankEq _ _ (Subspace.dual_finrank_eq))⟩
