import OMAStatements.S_oeis_a332067

-- Nat.le_induction from t; a new move containing the cell would have at most d digits,
-- so its value was already used before t, contradicting injectivity.
theorem OMA.solution : type_of% @OMA.S_oeis_a332067.main := by
  intro m f c t d p i u j hup e b
  refine Nat.le_induction e fun s hs ih => ?_
  rw [hup]
  rintro (h | h)
  · exact ih h
  have ⟨_, _, q⟩ := u _ (p s) ((Nat.digits_length_le_iff (by omega) _).1 (b _ _ _ h ((j s).mono_left (monotone_nat_of_le_succ (by simp [hup]) hs))))
  cases i q
  omega
