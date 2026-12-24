import OMAStatements.S_mo_83962

open OMA.S_mo_83962

theorem OMA.solution : type_of% @OMA.S_mo_83962.main := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h : k = 0 := by omega
    subst k
    simp [P]
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      rw [P]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one,
        if_pos rfl, mul_zero, inv_one, one_mul, zero_add]
      rw [ih 0 (by omega)]
      simp
      split <;> simp_all <;> norm_num
    | succ k =>
      rw [P]
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, one_mul, inv_one]
      rw [Nat.choose_succ_succ]
      push_cast
      rw [ih k (by omega)]
      by_cases h : 2 * (k + 1) + 2 ≤ n + 1
      · rw [if_pos (by omega), ih (k + 1) (by omega)]
      · rw [if_neg (by omega)]
        by_cases h' : 2 * (k + 1) + 1 = n + 1
        · rw [if_pos (by omega), ih (k + 1) (by omega)]
          ring
        · rw [if_neg (by omega), if_pos (by omega)]
          have he : n = k + (k + 1) := by omega
          rw [← Nat.choose_symm_of_eq_add he]
          ring
