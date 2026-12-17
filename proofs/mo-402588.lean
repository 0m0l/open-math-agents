import OMAStatements.S_mo_402588

theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  intro G A _ _ a ha
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : G × G => a ⁻¹' {a p})
    (fun p => ha.isOpen_fiber (a p))
    (fun p _ => Set.mem_iUnion.mpr ⟨p, rfl⟩)
  refine (t.finite_toSet.image a).subset ?_
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ ⋃ q ∈ t, a ⁻¹' {a q} := ht (Set.mem_univ p)
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hp
  obtain ⟨q, hqt, hqp⟩ := hp
  exact ⟨q, hqt, hqp.symm⟩
