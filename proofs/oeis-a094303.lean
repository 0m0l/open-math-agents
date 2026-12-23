import OMAStatements.S_oeis_a094303

open OMA.S_oeis_a094303 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094303.main := by
  have hs k : companion (k + 2) = (state (k + 1)).swap := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [companion, ih, state.eq_2 (k+1)]
      simp [Nat.mul_comm]
  rintro (_|_|_|k) hn <;> try omega
  simp [a, u, companion.eq_2 (k + 2), hs]
