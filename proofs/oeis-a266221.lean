import OMAStatements.S_oeis_a266221

open OMA.S_oeis_a266221 PowerSeries

lemma S t i : state t i ↔ t = 0 ∧ i = 0 ∨ t = 1 ∧ i ≠ 1 ∨ 1 < t ∧ t % 2 = 1 := by
  induction t generalizing i <;> simp [state, show ∀ l c r, eca 7 l c r ↔ ¬(l ∨ c ∧ r) by decide, *] <;> omega

lemma B n (h : 0 < n) : 2 * (a (n + 1) : ℤ) = 2 * a n + (2 * n + 3) * (1 - (-1) ^ (n + 1)) := by
  rw [neg_one_pow_eq_pow_mod_two]
  cases (n + 1).mod_two_eq_zero_or_one <;> simp [a, Finset.sum_range_succ, black, S, h.ne', *] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a266221.main := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    show (1 + 2 * X - 2 * X ^ 2 + 3 * X ^ 3 + X ^ 4 - X ^ 5 : ℤ⟦X⟧) =
      1 + X + X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring]
  refine ⟨fun n hn => Nat.le_induction (by decide) (fun n h ih => by push_cast; linear_combination ih + B n h) n hn,
    fun n _ => ?_, ext fun n => ?_⟩ <;> rcases n with _|_|_|_|_|_|n <;>
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X] <;>
    first | omega | (have := B (n + 1); have := B (n + 3); have := B (n + 5); simp [pow_add, add_assoc] at *; linarith) | decide
