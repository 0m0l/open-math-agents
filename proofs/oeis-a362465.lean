import OMAStatements.S_oeis_a362465

-- 2 is the least element of the set (signs -1, 1 at the consecutive primes), so sInf is 2.
theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := fun _ _ _ ⟨i, hi⟩ =>
  IsLeast.csInf_eq ⟨⟨le_rfl, i, ![-1, 1], by decide, by simp [hi]⟩, fun _ h => h.1⟩
