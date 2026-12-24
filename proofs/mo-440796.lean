import OMAStatements.S_mo_440796
open OMA.S_mo_440796 Nat
theorem OMA.solution : type_of% @OMA.S_mo_440796.main := by
  have e (n k : ℕ) : N n k = n.choose k * (n + 1).choose k / (k + 1) := by
    unfold N; split_ifs; rfl; simp [choose_eq_zero_of_lt (by omega : n < k)]
  have s (n k : ℕ) : (n.choose (k + 1) : ℚ) = n.choose k * (n - k) / (k + 1) := by
    rcases le_or_gt k n with h | h
    · have := congr_arg ((↑) : ℕ → ℚ) (choose_succ_right_eq n k)
      rw [cast_mul, cast_mul, cast_sub h] at this; push_cast at this; field_simp; linarith
    · simp [choose_eq_zero_of_lt h, choose_eq_zero_of_lt (by omega : n < k + 1)]
  have a (n k : ℕ) : ((n + 1).choose (k + 1) : ℚ) = (n + 1) * n.choose k / (k + 1) := by
    have := congr_arg ((↑) : ℕ → ℚ) (add_one_mul_choose_eq n k)
    push_cast at this; field_simp; linarith
  refine ⟨fun k => by cases k <;> simp [N], fun n k => ?_⟩
  rcases k with _ | j
  · simp [e, cast_choose_two]; ring
  rw [if_neg j.succ_ne_zero, succ_sub_one]
  by_cases h : j ≤ n
  · have hn : (n : ℚ) + 1 - j ≠ 0 := by have : (j : ℚ) ≤ n := cast_le.2 h; linarith
    have b : ((n + 1).choose j : ℚ) = (n + 1) * n.choose j / (n + 1 - j) := by
      have := congr_arg ((↑) : ℕ → ℚ) ((choose_succ_right_eq (n + 1) j).symm.trans (add_one_mul_choose_eq n j).symm)
      rw [cast_mul, cast_sub (by omega)] at this; push_cast at this; field_simp; linarith
    simp only [e, cast_choose_two]
    rw [show ((2 * (n + 1) + 2 - (j + 1) : ℕ) : ℚ) = 2 * n + 3 - j by
      rw [cast_sub (by omega)]; push_cast; ring]
    simp only [a, s, b]; push_cast; field_simp; ring
  · simp only [N]; repeat rw [if_neg (by omega)]
    ring
