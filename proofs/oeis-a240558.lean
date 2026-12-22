import OMAStatements.S_oeis_a240558

-- Following #30116, split n-2 by parity. One division identity handles both cases.
theorem OMA.solution : type_of% @OMA.S_oeis_a240558.main := by
  rintro (_ | _ | k) h <;> try omega
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;>
    simp [S_oeis_a240558.a, add_assoc, Nat.mul_add_div, Nat.factorial_succ, pow_succ] <;>
    field_simp <;> ring
