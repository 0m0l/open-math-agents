import OMAStatements.S_oeis_a262768

-- At n = 3 the last term involves 0.choose 1. For n = k + 4 all
-- binomial coefficients are in range and a single subtraction rule suffices.
theorem OMA.solution : type_of% @OMA.S_oeis_a262768.main := by
  rintro (_ | _ | _ | _ | k) h <;> try omega
  · decide
  rw [← Int.cast_inj (α := ℚ)]
  simp (disch := omega) [S_oeis_a262768.a, mul_add, add_assoc, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, Nat.factorial_succ]
  field_simp
  ring
