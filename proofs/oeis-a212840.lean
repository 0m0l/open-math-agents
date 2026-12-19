import OMAStatements.S_oeis_a212840

/-!
simp unrolls the seven steps of words (lengths only) into the polynomial qP. For the generating
series, simp expands (1-X)^8 and reads off coefficients; for n = m+9 the eight differences of the
degree-seven polynomial vanish, and the first nine coefficients give the numerator.
-/

open OMA.S_oeis_a212840 PowerSeries

theorem qP (m : ℕ) : a (m+1) = m^7 + 14*m^6 + 72*m^5 + 170*m^4 + 192*m^3 + 102*m^2 + 24*m + 2 := by
  simp [a, words, choices, Function.comp_def]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212840.main := by
  refine ⟨fun m => ?_, fun m => ?_, ?_⟩
  iterate 2 (push_cast [qP]; ring)
  ext n
  rcases n with _|_|_|_|_|_|_|_|_|m <;> simp [pow_succ', mul_assoc, sub_mul, numerator, qP, a.eq_1]
  ring
