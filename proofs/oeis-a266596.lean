import OMAStatements.S_oeis_a266596

open OMA.S_oeis_a266596 PowerSeries Finset

lemma S t i : state t i = decide (t = 0 ∧ i = 0 ∨ t = 1 ∧ i ≠ -1 ∧ i ≠ 1 ∨
    1 < t ∧ t % 2 = 0 ∧ -1 ≤ i ∧ i ≤ 1 ∨ 2 < t ∧ t % 2 = 1 ∧ (i ≤ -3 ∨ 3 ≤ i)) := by
  induction t generalizing i <;> rw [Bool.eq_iff_iff] <;>
    simp [state, show ∀ l c r, eca 37 l c r = (!l && !r || l && !c && r) by decide, *] <;> omega

lemma B t (h : 1 < t) : 2 * (white t : ℤ) = 2 * t + 3 + (-1) ^ t * (2 * t - 7) := by
  rw [neg_one_pow_eq_pow_mod_two, white]
  simp only [S]
  rcases t.mod_two_eq_zero_or_one with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) \ Ico (t - 1) (t + 2) by ext k; simp; omega,
      card_sdiff_of_subset (by intro k; simp; omega), h2]
    simp
    omega
  · rw [show (range (2 * t + 1)).filter _ = Ico (t - 2) (t + 3) by ext k; simp; omega, h2]
    simp
    omega

lemma K n (hn : 0 < n) : 2 * (a n : ℤ) = n ^ 2 + 4 * n + (-1) ^ n * (n - 3) - 3 := by
  refine Nat.le_induction (by decide) (fun n _ ih => ?_) n hn
  have := B (n + 1) (by omega)
  simp [a, sum_range_succ] at *
  linear_combination ih + this

theorem OMA.solution : type_of% @OMA.S_oeis_a266596.main := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 : ℤ⟦X⟧) = 1 - X - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 by ring,
    show (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : ℤ⟦X⟧) =
      X + X + X ^ 2 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 4 - X ^ 5 - X ^ 5 - X ^ 5 by ring]
  refine ⟨K, fun n _ => ?_, ext fun n => ?_⟩ <;> rcases n with _|_|_|_|_|_|n <;>
    simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X] <;>
    first | omega | (have := K (n + 6); have := K (n + 5); have := K (n + 4); have := K (n + 3); have := K (n + 2); have := K (n + 1); simp [pow_add, add_assoc] at *; linarith) | decide
