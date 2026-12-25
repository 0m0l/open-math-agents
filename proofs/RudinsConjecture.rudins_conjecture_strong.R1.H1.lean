import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R1.H1 := by
  intro N _
  unfold RudinsConjecture.Qmax
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨q, a, _, rfl⟩
    exact (Set.ncard_le_ncard (fun n hn => Finset.mem_range.mpr hn.1)
      (Finset.range N).finite_toSet).trans_eq (by simp)
  · exact ⟨24, 1, RudinsConjecture.isNontrivial_24_1, rfl⟩
