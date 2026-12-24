import OMAStatements.S_mo_191179

open OMA.S_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  refine ⟨?_, fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, by ring, ?_⟩
  · unfold u; fun_prop
  · have := ((hasDerivAt_pow 2 x).const_mul C).sub_const (A * y ^ 2)
    unfold u
    exact this.congr_deriv (by simp; ring)
  · have := ((hasDerivAt_pow 2 y).const_mul A).const_sub (C * x ^ 2)
    unfold u
    exact this.congr_deriv (by simp; ring)
  · simpa using (hasDerivAt_id x).const_mul (2 * C)
  · exact hasDerivAt_const y _
  · simpa using (hasDerivAt_id y).const_mul (-2 * A)
  · unfold u
    intro h
    apply hA
    nlinarith
