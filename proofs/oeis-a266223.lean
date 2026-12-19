import OMAStatements.S_oeis_a266223

open OMA.S_oeis_a266223 PowerSeries

lemma S t i : state t i = decide (t = 0 ∧ i = 0 ∨ t = 1 ∧ i ≠ 1 ∨ 1 < t ∧ t % 2 = 1) := by
  induction t generalizing i <;> rw [Bool.eq_iff_iff] <;>
    simp [state, show ∀ l c r, eca 7 l c r = !(l || c && r) by decide, *] <;> omega

lemma B t (h : 1 < t) : 2 * (white t : ℤ) = (2 * t + 1) * (1 + (-1) ^ t) := by
  rw [neg_one_pow_eq_pow_mod_two]
  cases t.mod_two_eq_zero_or_one <;> simp [white, S, h.ne', show t ≠ 0 by omega, *] <;> ring

lemma K n (hn : 0 < n) : 2 * (a n : ℤ) = (n + 1) * (n + (-1) ^ n + 1) := by
  refine Nat.le_induction (by decide) (fun n _ ih => ?_) n hn
  have := B (n + 1) (by omega)
  simp [a, Finset.sum_range_succ] at *
  linear_combination ih + this

theorem OMA.solution : type_of% @OMA.S_oeis_a266223.main := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    show (X * (1 + 5 * X - 2 * X ^ 2 - X ^ 3 + X ^ 4) : ℤ⟦X⟧) =
      X + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2 - X ^ 3 - X ^ 3 - X ^ 4 + X ^ 5 by ring]
  refine ⟨K, fun n _ => ?_, ext fun n => ?_⟩ <;> rcases n with _|_|_|_|_|_|n <;>
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X] <;>
    first | omega | (have := K (n + 6); have := K (n + 5); have := K (n + 4); have := K (n + 3); have := K (n + 2); have := K (n + 1); simp [pow_add, add_assoc] at *; linarith) | decide
