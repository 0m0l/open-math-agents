import OMAStatements.S_oeis_a053828

/-!
Original solution: @agchua. Shorter version of the same argument: a(n) = n % 7 + a(n / 7), so by
induction on m, a(7^m + j) = 1 + a(j) for j < 7^m. Take K = n, since n < 7^n.
-/

open OMA.S_oeis_a053828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053828.main := by
  have s (n : ℕ) : a n = n % 7 + a (n / 7) := by
    rcases n.eq_zero_or_pos with rfl | h
    · rfl
    simp [a, Nat.digits_def' (by norm_num : 1 < 7) h]
  have t (m : ℕ) : ∀ j < 7 ^ m, a (7 ^ m + j) = 1 + a j := by
    induction m with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              simp [a]
    | succ m ih =>
      intro j hj
      rw [pow_succ] at *
      rw [s, s j, show (7 ^ m * 7 + j) / 7 = 7 ^ m + j / 7 by omega, ih _ (by omega)]
      omega
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have := (Nat.lt_pow_self (by norm_num : 1 < 7) : n < 7 ^ n).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  exact ⟨by omega, t k _ (by omega)⟩
