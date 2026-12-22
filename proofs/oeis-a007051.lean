import OMAStatements.S_oeis_a007051

/-! The Möbius recurrence becomes linear after clearing its pole at one.
The substitution using powers of three is also used in the original proof. -/
open OMA.S_oeis_a007051

theorem OMA.solution : type_of% @OMA.S_oeis_a007051.main := by
  intro s h₁ h n hn
  have pos (k : ℕ) (hk : k ≠ 0) : (1 : ℚ) < 3 ^ k := one_lt_pow₀ (by decide) hk
  have I : s n * (3 ^ n - 1) = 3 ^ n + 1 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [h₁]
    | succ k hk ih =>
      have := pos k (by omega)
      rw [h _ (by omega), Nat.add_sub_cancel, pow_succ, div_mul_eq_mul_div,
        div_eq_iff (by intro hz; rw [show s k = -2 by linarith] at ih; linarith)]
      linear_combination 3 * ih
  have := pos n (by omega)
  rw [a, Nat.cast_div (Odd.pow (by decide : Odd 3) : Odd (3^n)).add_one.two_dvd two_ne_zero]
  push_cast
  apply (eq_div_iff (by linarith)).2
  linarith
