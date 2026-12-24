import OMAStatements.S_mo_307916
import Mathlib.Topology.DiscreteSubset

theorem OMA.solution : type_of% @OMA.S_mo_307916.main := by
  intro X Y _ _ _ D hD f hf hnc
  rw [Set.preimage_iUnion, isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨Set.range (fun n => f ⁻¹' D n), ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [isNowhereDense_iff_disjoint, Set.disjoint_left]
    intro y hy hi
    obtain ⟨V, hV, heq⟩ := discreteTopology_subtype_iff'.mp (hD n) (f y) hy
    have hyV : f y ∈ V := by
      have h : f y ∈ V ∩ D n := heq.symm ▸ Set.mem_singleton (f y)
      exact h.1
    let U := interior (closure (f ⁻¹' D n)) ∩ f ⁻¹' V
    have hU : IsOpen U := isOpen_interior.inter (hV.preimage hf)
    have hconst : ∀ z ∈ U, f z = f y := by
      intro z hz
      by_contra hne
      have ho : IsOpen (V \ {f y}) := hV.sdiff isClosed_singleton
      obtain ⟨w, hw, hwD⟩ := mem_closure_iff.mp (interior_subset hz.1)
        (f ⁻¹' (V \ {f y})) (ho.preimage hf) ⟨hz.2, hne⟩
      exact hw.2 (heq ▸ (show f w ∈ V ∩ D n from ⟨hw.1, hwD⟩))
    obtain ⟨a, ha, b, hb, hab⟩ := hnc U hU ⟨y, hi, hyV⟩
    exact hab ((hconst a ha).trans (hconst b hb).symm)
  · rw [Set.sUnion_range]
