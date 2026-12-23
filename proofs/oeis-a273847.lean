import OMAStatements.S_oeis_a273847

open OMA.S_oeis_a273847 PowerSeries

theorem OMA.h : ∀ n x y, (x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y ∨ 3 < n) → state 969 (n + 1) (x, y)
  | 0, x, y, g => by
    simp (disch := omega) [state, step, decide_eq_false]
  | n + 1, x, y, g => by
    obtain g | g | g | g | g | ⟨_, _, _, _, rfl⟩ : x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y ∨ 3 < n ∨ -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ n = 3 := by omega
    iterate 5
      rw [state, step]
      simp (disch := omega) only [h n]
      try generalize state _ _ _ = b
      decide +revert
    interval_cases x <;> interval_cases y <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a273847.main := by
  have ha n (_ : 4 < n) : a n = (1 + 2 * n) ^ 2 := by
    obtain _ | n := n
    · omega
    have g p : state 969 (n + 1) p := h _ _ _ (by omega)
    simp [a, count, g]
    grind
  have : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 21 ∧ a 3 = 45 ∧ a 4 = 76 := by decide +kernel
  refine ⟨ha, by rintro (_ | _ | _ | n) <;> grind, ?_⟩
  rw [A, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|_|_|_|_|k) <;> simp [← map_ofNat C, pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_X, coeff_one, *] <;> ring
