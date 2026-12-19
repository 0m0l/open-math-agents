import OMAStatements.S_mo_351384
open CategoryTheory
-- Both directions are Mathlib lemmas: Adjunction.map_injective and
-- Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects.
theorem OMA.solution : type_of% @OMA.S_mo_351384.main := fun G => ⟨fun ⟨_, A, _⟩ I _ => A.map_injective I ‹_›, fun h => have : G.PreservesInjectiveObjects := ⟨fun _ => h _⟩; ⟨_, .ofIsRightAdjoint G, Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects (.ofIsRightAdjoint G)⟩⟩
