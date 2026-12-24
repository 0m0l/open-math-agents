import OMAStatements.S_oeis_a193282

theorem OMA.solution : type_of% @OMA.S_oeis_a193282.main := by
  intro n hn
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2*i+4 ∨ n = 2*i+5 := ⟨(n-4)/2, by omega⟩ <;>
  simp [OMA.S_oeis_a193282.a, show ∀ c, (2*i+c)/2 = i + c/2 by omega,
    show ∀ c, (2*i+1+c)/2 = i + (c+1)/2 by omega, Nat.factorial_succ] <;>
  field_simp <;> ring
