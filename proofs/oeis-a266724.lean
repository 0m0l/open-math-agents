import OMAStatements.S_oeis_a266724

open OMA.S_oeis_a266724 PowerSeries Finset

lemma S t x : state 59 t x = decide (t = 0 ∧ x = 0 ∨ t % 2 = 1 ∧ 2 * x + 1 ≠ t ∨ 0 < t ∧ t % 2 = 0 ∧ (2 * x + 2 = t ∨ 2 * x = t)) := by
  induction t generalizing x <;> rw [Bool.eq_iff_iff] <;>
    simp [state, step, show ∀ l c r : Bool, Nat.testBit 59 (4 * l.toNat + 2 * c.toNat + r.toNat) = (!c || !l && r) by decide, *] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266724.main := by
  have v : ∀ k, a (2 * k + 1) = 1 ∧ a (2 * k + 2) = 4 * k + 3 := fun k => by
    simp only [a, offCount, S]
    constructor
    · rw [card_eq_one]; exact ⟨k + 1, by ext i; simp; omega⟩
    · rw [show (range (2 * (2 * k + 2) + 1)).filter _ = ((range (4 * k + 5)).erase (k + 1)).erase (k + 2) by ext i; simp; omega]
      rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega)]; simp
  have cf : ∀ n, 0 < n → (a n : ℤ) = (-1) ^ n * ((n : ℤ) - 1) + n := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩ <;>
      simp [v, pow_succ, pow_mul] <;> ring
  have hz : ∀ n, 0 < n → (a n : ℚ) = (-1) ^ n * ((n : ℚ) - 1) + n := fun n h => by exact_mod_cast cf n h
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [Nat.reduceSubDiff]
    rw [cf _ (by omega), cf _ (by omega), cf _ (by omega)]
    push_cast; ring
  · rw [A, eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) ^ 2 * (1 + X) ^ 2 : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 2 + X ^ 4 by ring,
      show (X * (1 + 3 * X - X ^ 2 + X ^ 3) : ℚ⟦X⟧) = X + X ^ 2 + X ^ 2 + X ^ 2 - X ^ 3 + X ^ 4 by ring]
    ext k
    rcases k with _|_|_|_|_|k <;> simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X, hz, show a 0 = 0 by simp [a, offCount, S]] <;> ring
