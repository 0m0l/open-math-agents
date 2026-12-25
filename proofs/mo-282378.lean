import OMAStatements.S_mo_282378

open OMA.S_mo_282378

theorem OMA.solution : type_of% @OMA.S_mo_282378.main := by
  intro A _ _ _ D hreg
  let r : ℤ := (D.deg : ℤ) - D.codim + 1
  have hgen : ∀ q, 1 ≤ q → q ≤ D.N → D.vanish q r ⊥ := (D.reg_le_iff ⊥ r).mp hreg
  choose f hf_ne hf_iff using fun q => D.baseChangeOpen q r
  refine ⟨∏ q ∈ Finset.Icc 1 D.N, f q, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun q _ => hf_ne q
  · intro m hm hnotmem
    refine (D.reg_le_iff m r).mpr ?_
    intro q hq1 hqN
    have hq_mem : q ∈ Finset.Icc 1 D.N := Finset.mem_Icc.mpr ⟨hq1, hqN⟩
    have hf_notmem : f q ∉ m := fun hmem =>
      hnotmem (m.mem_of_dvd (Finset.dvd_prod_of_mem f hq_mem) hmem)
    exact (hf_iff q m hm.isPrime hf_notmem).mpr (hgen q hq1 hqN)
