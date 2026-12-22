import OMAStatements.S_mo_512481

open OMA.S_mo_512481
open Set Topology Function

theorem OMA.solution : type_of% @OMA.S_mo_512481.main := by
  intro E _ _
  classical
  have hp : ParacompactSpace (Σ _ : Set E, E) := by
    letI : MetricSpace (Σ _ : Set E, E) := Metric.Sigma.metricSpace
    exact inferInstance
  refine ⟨Σ _ : Set E, E, instTopologicalSpaceSigma, inferInstance, hp, ?_, ?_⟩
  · intro x
    refine ⟨range (@Sigma.mk (Set E) (fun _ => E) x.1), ?_, ?_, ?_⟩
    · exact @isOpen_range_sigmaMk (Set E) (fun _ => E) _ x.1
    · exact ⟨x.2, by cases x; rfl⟩
    · exact ⟨(@IsEmbedding.sigmaMk (Set E) (fun _ => E) _ x.1).toHomeomorph.symm⟩
  · rintro ⟨U, _, ⟨h⟩⟩
    let f : Set E → E := fun s => (h ⟨s, 0⟩ : E)
    apply cantor_injective f
    intro s t hst
    have hh : h ⟨s, 0⟩ = h ⟨t, 0⟩ := Subtype.val_injective hst
    exact congrArg Sigma.fst (h.injective hh)
