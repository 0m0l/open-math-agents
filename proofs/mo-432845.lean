import OMAStatements.S_mo_432845
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_432845

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432845.main) := by
  intro h
  have hT := h (Type _)
    { covers := fun _ => Set.univ
      iso_mem := fun _ _ => trivial
      pullback_mem := fun 𝒰 _ g => ⟨fun i => pullback (𝒰.hom i) g, fun i => pullback.fst _ _,
          fun i => pullback.snd _ _, fun i => IsPullback.of_hasPullback _ _, trivial⟩
      comp_mem := fun _ _ _ _ => trivial }
  obtain ⟨𝒱, ⟨𝒰', _, rfl⟩, hr⟩ := hT.1 PUnit
    ⟨PEmpty, PEmpty.elim, fun i => i.elim⟩ trivial
  obtain ⟨i, _⟩ := hr PUnit.unit
  exact i.elim
