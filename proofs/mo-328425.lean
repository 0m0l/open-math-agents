import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsur
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro q
    refine QuotientGroup.induction_on q ?_
    intro g hg
    apply (QuotientGroup.eq_one_iff g).2
    rw [h]
    exact (QuotientGroup.eq_one_iff (f g)).1 hg
  · intro y
    obtain ⟨g, hg⟩ := hsur y
    exact ⟨QuotientGroup.mk g, hg⟩
