import OMAStatements.S_mo_457613

theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  constructor
  · intro n hn H hH
    interval_cases n <;> interval_cases H <;> decide
  · have h0 : ∀ n : ℕ, (OMA.S_mo_457613.gamma 0 n : ℚ) = 1 := by
      intro n
      induction n with
      | zero => norm_num [OMA.S_mo_457613.gamma]
      | succ n ih => simp [OMA.S_mo_457613.gamma, ih]
    intro n
    induction n with
    | zero =>
      norm_num [OMA.S_mo_457613.gamma]
    | succ n ih =>
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [OMA.S_mo_457613.gamma, show 1 / 2 + 1 = 1 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1]
        ring
      · simp only [OMA.S_mo_457613.gamma, show 2 / 2 + 1 = 2 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2]
        push_cast; ring
      · simp only [OMA.S_mo_457613.gamma, show 3 / 2 + 1 = 2 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3]
        push_cast; ring
      · simp only [OMA.S_mo_457613.gamma, show 4 / 2 + 1 = 3 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3, h4]
        push_cast; ring
      · simp only [OMA.S_mo_457613.gamma, show 5 / 2 + 1 = 3 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3, h4, h5]
        push_cast; ring
      · simp only [OMA.S_mo_457613.gamma, show 6 / 2 + 1 = 4 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3, h4, h5, h6]
        push_cast; ring
      · simp only [OMA.S_mo_457613.gamma, show 7 / 2 + 1 = 4 from rfl,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_add, Nat.cast_mul, h0, h1, h2, h3, h4, h5, h6, h7]
        push_cast; ring
