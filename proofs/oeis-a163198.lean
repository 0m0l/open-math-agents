import OMAStatements.S_oeis_a163198

open OMA.S_oeis_a163198 in
theorem OMA.solution : type_of% @OMA.S_oeis_a163198.main := by
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2*n+2 : ℕ) : ℤ)
    have he : Even (2*n+2) := ⟨n+1, by omega⟩
    rw [Int.natAbs_natCast, he.neg_one_pow, ← Nat.cast_add_one,
      show ((2*n+2 : ℕ) : ℤ)-1 = ((2*n+1 : ℕ) : ℤ) by push_cast; ring,
      Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Nat.fib_add_two] at h
    have c : ((Nat.fib (2*n+1) : ℚ) + Nat.fib (2*n+2)) * Nat.fib (2*n+1) -
        (Nat.fib (2*n+2) : ℚ)^2 = 1 := by exact_mod_cast h
    unfold a at *
    rw [Finset.sum_Icc_succ_top (by omega)]
    have he' : 2*(n+1)+1 = (2*n+1)+2 := by omega
    rw [he', Nat.fib_add_two, show 2*(n+1)=2*n+2 by omega]
    push_cast at ih ⊢
    rw [ih]
    linear_combination (-3 * (Nat.fib (2*n+2) : ℚ) / 4) * c
