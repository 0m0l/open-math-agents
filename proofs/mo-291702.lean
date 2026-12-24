import OMAStatements.S_mo_291702

open OMA.S_mo_291702

theorem OMA.solution : type_of% @OMA.S_mo_291702.main := by
  intro k _ AM AR _ _ _ _ Ext1 Ext2 _ _ _ _ _ _
    TM TR OM OR _ _ _ _ _ _ _ _ _ _ _ _ D
  refine ⟨ringKrullDim_eq_of_ringEquiv D.localIso.toRingEquiv, ?_⟩
  obtain ⟨tm⟩ := D.tangentM_eq
  obtain ⟨tr⟩ := D.tangentR_eq
  obtain ⟨om⟩ := D.obstructionM_eq
  obtain ⟨orr⟩ := D.obstructionR_eq
  simp only [expectedDimM, expectedDimR, tm.finrank_eq, tr.finrank_eq,
    om.finrank_eq, orr.finrank_eq, and_self]
