import OMAStatements.S_mo_224650

namespace OMA.P_mo_224650

theorem any_type (X : Type*) : OMA.S_mo_224650.HasBanachManifoldTopology X := by
  refine ⟨⊥, Unit, inferInstance, ?_⟩
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  exact ⟨⟨inferInstance⟩, inferInstance, inferInstance, ⟨ChartedSpace.ofDiscreteTopology⟩⟩

end OMA.P_mo_224650

/-- Any type with the discrete topology is a (zero-dimensional) Banach manifold modelled on the trivial space `Unit`, via the constant charts of `ChartedSpace.ofDiscreteTopology`. -/
theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H _ I M _ _ _ _ _
  exact OMA.P_mo_224650.any_type _
