import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1

theorem OMA.solution : OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H1 := by
  intro p hp ho h
  interval_cases p <;> revert hp ho <;> norm_num
  exacts [⟨6, by decide⟩, ⟨5, by decide⟩, ⟨105, by decide⟩, ⟨11, by decide⟩, ⟨117, by decide⟩]
