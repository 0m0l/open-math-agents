import OMAStatements.S_mo_434831
theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) ⟨0, Finset.mem_univ _⟩
    rcases le_total 0 (v i) with h | h
    · refine ⟨i, 1, Or.inl rfl, ?_, ?_, ?_⟩
      · simpa using h
      · simpa [abs_of_nonneg h] using hv i
      · intro j; simpa [abs_of_nonneg h] using hi j (Finset.mem_univ _)
    · refine ⟨i, -1, Or.inr rfl, ?_, ?_, ?_⟩
      · simpa using h
      · simpa [abs_of_nonpos h] using hv i
      · intro j; simpa [abs_of_nonpos h] using hi j (Finset.mem_univ _)
  · intro i j hi hj
    by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith
