import OMAStatements.S_mo_491711

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨fun X U => ⟨id, by simp⟩, ?_, ?_, ?_⟩
  · rintro X Y Z U V W ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f ∘ g, by simp⟩
  · intro X Y x V
    refine ⟨fun _ => x, Ultrafilter.coe_injective ?_⟩
    rw [Ultrafilter.coe_map, Ultrafilter.coe_pure, Filter.map_const]
  · rintro X Y U y ⟨f, rfl⟩
    exact ⟨f y, by simp⟩
