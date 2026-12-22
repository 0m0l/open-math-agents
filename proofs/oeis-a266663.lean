import OMAStatements.S_oeis_a266663

open OMA.S_oeis_a266663 PowerSeries Finset

lemma S t i : state t i = decide (t = 0 ∧ i = 0 ∨ t = 1 ∧ i ≠ 1 ∨ 1 < t ∧ (t % 2 = 0 ∧ (i = t - 1 ∨ i = t) ∨ t % 2 = 1 ∧ i ≠ t - 1 ∧ i ≠ t)) := by
  induction t generalizing i <;> rw [Bool.eq_iff_iff] <;>
    simp [state, show ∀ l c r, eca 47 l c r = (!c && r || !l) by decide, *] <;> omega

lemma B t (h : 1 < t) : 2 * (black t : ℤ) = 2 * t + 1 - (-1) ^ t * (2 * t - 3) := by
  rw [neg_one_pow_eq_pow_mod_two, black]
  simp only [S]
  rcases t.mod_two_eq_zero_or_one with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = {2 * t - 1, 2 * t} by ext k; simp; omega, card_pair (by omega), h2]
    ring
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t - 1) by ext k; simp; omega, h2]
    simp
    omega

lemma K n (hn : 0 < n) : 2 * (a n : ℤ) = n ^ 2 - (-1) ^ n * n + 2 * n + (-1) ^ n + 3 := by
  refine Nat.le_induction (by decide) (fun n _ ih => ?_) n hn
  have := B (n + 1) (by omega)
  simp [a, sum_range_succ] at *
  linear_combination ih + this

theorem OMA.solution : type_of% @OMA.S_oeis_a266663.main := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    show (1 + 2 * X + X ^ 3 - X ^ 4 + X ^ 5 : ℤ⟦X⟧) = 1 + X + X + X ^ 3 - X ^ 4 + X ^ 5 by ring]
  refine ⟨K, fun n _ => ?_, ext fun n => ?_⟩ <;> rcases n with _|_|_|_|_|_|n <;>
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X] <;>
    first | omega | (have := K (n + 6); have := K (n + 5); have := K (n + 4); have := K (n + 3); have := K (n + 2); have := K (n + 1); simp [pow_add, add_assoc] at *; linarith) | decide
