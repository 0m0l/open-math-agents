import OMAStatements.S_mo_511322

open OMA.S_mo_511322

theorem OMA.solution : type_of% @OMA.S_mo_511322.main := by
  intro M Riem _ _ _ _ _ D hd
  let V : Set D.Riemc := Subtype.val ⁻¹' D.U
  have hV : IsOpen V := D.U_open.preimage continuous_subtype_val
  have hne : V.Nonempty := ⟨⟨D.g0, D.g0_mem_Riemc⟩, D.g0_mem_U⟩
  obtain ⟨g, hg, hdisc⟩ := hd.inter_open_nonempty V hV hne
  obtain ⟨φ, hφ⟩ := D.transport g.1 hg
  letI : DiscreteTopology (D.crit g.1) := hdisc
  have he : Topology.IsEmbedding (φ ∘ (Subtype.val : D.S → M)) :=
    φ.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hm (x : D.S) : (φ ∘ (Subtype.val : D.S → M)) x ∈ D.crit g.1 :=
    hφ ⟨x.1, x.2, rfl⟩
  exact D.S_nondiscrete (he.codRestrict (D.crit g.1) hm).discreteTopology
