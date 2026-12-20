import OMAStatements.S_mo_508014

open Set OMA.S_mo_508014

theorem OMA.solution : type_of% @OMA.S_mo_508014.main := by
  intro G _ _ _ _ t ht hdense
  have ht1 : t ≠ 1 := by simpa using ht 1 zero_lt_one
  obtain ⟨A, B, ha, hb, hta, htb, hd⟩ := t2_separation (mt left_eq_mul.mp ht1 : t ≠ t * t)
  have hopen := ha.inter (hb.preimage (continuous_mul_const t))
  obtain ⟨C, hc, hclosed, hsub⟩ :=
    exists_mem_nhds_isClosed_subset (hopen.mem_nhds (show t ∈ _ from ⟨hta, htb⟩))
  have hEq : localClass t Cᶜ = localClass t univ := by
    refine Subset.antisymm (image_mono (subset_univ _)) ?_
    rintro _ ⟨h, -, rfl⟩
    by_cases hh : h ∈ C
    · refine ⟨h * t, ?_, by group⟩
      intro hht
      exact disjoint_left.mp hd (hsub hht).1 (hsub hh).2
    · exact ⟨h, hh, rfl⟩
  refine ⟨Cᶜ, hclosed.isOpen_compl, ?_, ?_, hEq, by rw [hEq, hdense.closure_eq]⟩
  · exact fun h => disjoint_left.mp hd hta (by simpa using (hsub h).2)
  · simpa using mem_interior_iff_mem_nhds.mpr hc
