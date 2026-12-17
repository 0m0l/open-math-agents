import OMAStatements.S_oeis_a316589

open OMA.S_oeis_a316589

theorem OMA.solution : type_of% @OMA.S_oeis_a316589.main := by
  refine ⟨by norm_num, by decide, by norm_num, ?_, by decide, by decide,
    by norm_num, by norm_num, by norm_num, by decide⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    interval_cases x <;> first | (norm_num; done) | norm_num at hp
  · rintro (rfl | rfl) <;> norm_num
