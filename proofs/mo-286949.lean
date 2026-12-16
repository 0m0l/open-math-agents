import OMAStatements.S_mo_286949
import Mathlib.Topology.Sets.Opens

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  constructor
  · intro X _ U ι V
    ext x
    simp only [Opens.coe_inf, Opens.coe_iSup, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨hxU, i, hxV⟩ => ⟨i, hxU, hxV⟩, fun ⟨i, hxU, hxV⟩ => ⟨hxU, i, hxV⟩⟩
  · intro X Y _ _ f hf
    refine ⟨fun U => ⟨f ⁻¹' U, U.isOpen.preimage hf⟩, ?_, ?_, ?_, ?_⟩
    · ext x; simp
    · ext x; simp
    · intro U V; ext x; simp
    · intro ι V; ext x; simp
