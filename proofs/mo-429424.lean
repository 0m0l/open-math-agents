import OMAStatements.S_mo_429424

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  simp only
  refine ⟨{ toFun := fun p => ⟨(p.val.1, p.val.1 * p.val.2 + 1), p.2.1, p.2.2.2, ?_⟩
            invFun := fun q => ⟨(q.val.1, (q.val.2 - 1) / q.val.1), q.2.1, ?_, ?_⟩
            left_inv := ?_, right_inv := ?_ }, fun p => rfl⟩
  · intro h
    have := p.2.2.1
    apply this
    have h2 : p.val.1 * p.val.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 p.2.1
    · exact h3
  · intro h
    rcases div_eq_zero_iff.mp h with h1 | h1
    · exact q.2.2.2 (by linear_combination h1)
    · exact q.2.1 h1
  · have h1 := q.2.1
    field_simp
    have := q.2.2.1
    simpa using this
  · intro p
    apply Subtype.ext
    have h1 := p.2.1
    simp only
    ext
    · rfl
    · field_simp; ring
  · intro q
    apply Subtype.ext
    have h1 := q.2.1
    simp only
    ext
    · rfl
    · field_simp; ring
