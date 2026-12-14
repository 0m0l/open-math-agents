import OMAStatements.S_mo_74725
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_74725.main := by
  intro X S f s x
  have hs : Function.Surjective ((f.fiberι s).stalkMap x) := (f.fiberι s).stalkMap_surjective x
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨RingHom.injective _, ?_⟩
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨b, rfl⟩ := hs a
  exact ⟨IsLocalRing.residue _ b, IsLocalRing.ResidueField.map_residue _ b⟩
