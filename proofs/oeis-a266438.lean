import OMAStatements.S_oeis_a266438

open OMA.S_oeis_a266438 PowerSeries Finset

lemma S t i : state t i = decide (t = 0 ∧ i = 0 ∨ t % 2 = 1) := by
  induction t generalizing i <;> rw [Bool.eq_iff_iff] <;>
    simp [state, show ∀ l c r, eca 23 l c r = (!l && !c || !l && !r || !c && !r) by decide, *] <;> omega

lemma B t (h : 0 < t) : 2 * (black t : ℤ) = (2 * t + 1) * (1 - (-1) ^ t) := by
  rw [neg_one_pow_eq_pow_mod_two]
  cases t.mod_two_eq_zero_or_one <;> simp [black, S, h.ne', *] <;> ring

lemma K n : 2 * (a n : ℤ) = n ^ 2 + 2 * n - (-1) ^ n * (n + 1) + 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := B (n + 1) (by omega)
    simp [a, sum_range_succ] at *
    linear_combination ih + this

theorem OMA.solution : type_of% @OMA.S_oeis_a266438.main := by
  rw [show ((1 + X) ^ 2 * (1 - X) ^ 3 : ℤ⟦X⟧) = 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    show (1 + 3 * X - 2 * X ^ 2 + X ^ 3 + X ^ 4 : ℤ⟦X⟧) = 1 + X + X + X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 4 by ring]
  refine ⟨ext fun n => ?_, K, fun n _ => ?_⟩ <;> rcases n with _|_|_|_|_|_|n <;>
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X] <;>
    first | omega | (have := K (n + 6); have := K (n + 5); have := K (n + 4); have := K (n + 3); have := K (n + 2); have := K (n + 1); simp [pow_add, add_assoc] at *; linarith) | decide
