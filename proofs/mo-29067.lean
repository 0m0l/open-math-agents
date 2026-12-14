import OMAStatements.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  have hab : a ≠ b := fun h => by
    subst h
    omega
  have hopen : IsOpen ({a} : Set X) := by
    have : f ⁻¹' {0} = {a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hx => hinj (hx.trans ha.symm), fun hx => hx ▸ ha⟩
    rw [← this]
    exact (isOpen_discrete _).preimage hf
  have hn : ({a} : Set X) ∈ nhds a := hopen.mem_nhds rfl
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨u, hau, hsub⟩ := exists_Ico_subset_of_mem_nhds hn ⟨b, h⟩
    obtain ⟨c, hac, hcu⟩ := exists_between hau
    exact (ne_of_gt hac) (hsub ⟨hac.le, hcu⟩)
  · obtain ⟨l, hla, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn ⟨b, h⟩
    obtain ⟨c, hlc, hca⟩ := exists_between hla
    exact (ne_of_lt hca) (hsub ⟨hlc, hca.le⟩)
