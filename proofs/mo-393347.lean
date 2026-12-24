-- Upstream: statements/mo-393347.lean (declaration OMA.S_mo_393347.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_393347
import Mathlib

open OMA.S_mo_393347 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_393347.main := by
  refine ⟨fun M _ => ⟨SingleObj.toEnd M⟩, fun C _ _ => ?_⟩
  let F : SingleObj (End (default : C)) ⥤ C :=
    { obj := fun _ => default
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have : F.Full := ⟨fun f => ⟨f, rfl⟩⟩
  have : F.Faithful := ⟨fun h => h⟩
  have : F.EssSurj := ⟨fun Y => ⟨SingleObj.star _, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence⟩
