import OMAStatements.S_mo_382750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382750.main := by
  intro M _ U h e he
  refine ⟨fun x => e ⟨x.val, h x.property⟩, ?_, ?_⟩
  · exact he.comp (Topology.IsEmbedding.inclusion h)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.val, h x.property⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x.val‖ = 1 := hx
      refine ⟨⟨x.val, by simp [hx']⟩, hx', rfl⟩
