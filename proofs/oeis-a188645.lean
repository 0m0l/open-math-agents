import OMAStatements.S_oeis_a188645

open OMA.S_oeis_a188645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188645.main := by
  intro x y hx hy n
  have hy2 : (y : ℝ) ^ 2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hss : √((x : ℝ) ^ 2 + y) ^ 2 = x ^ 2 + y :=
    Real.sq_sqrt (by rcases hy with rfl | rfl <;> push_cast <;> nlinarith [(by exact_mod_cast hx : (1 : ℝ) ≤ x)])
  rw [k, zpow_neg, zpow_natCast, ← inv_pow]
  generalize √((x : ℝ) ^ 2 + y) = s at hss ⊢
  have hsum : (s + x) ^ 2 + (s - x) ^ 2 = 2 * (2 * (x : ℝ) ^ 2 + y) := by linear_combination 2 * hss
  have hKL : (s + x) ^ 2 * (s - x) ^ 2 = 1 := by linear_combination (s ^ 2 - x ^ 2 + y) * hss + hy2
  rw [inv_eq_of_mul_eq_one_right hKL]
  generalize (s + x) ^ 2 = K at *
  generalize (s - x) ^ 2 = L at *
  have key : ∀ n : ℕ, (∃ m : ℤ, (K ^ n + L ^ n) / 2 = m) ∧ ∃ m : ℤ, (K ^ (n + 1) + L ^ (n + 1)) / 2 = m := by
    intro n
    induction n with
    | zero => exact ⟨⟨1, by norm_num⟩, 2 * x ^ 2 + y, by push_cast; linear_combination hsum / 2⟩
    | succ n ih =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := ih
      exact ⟨⟨b, hb⟩, 2 * (2 * x ^ 2 + y) * b - a, by push_cast; linear_combination (K ^ (n + 1) + L ^ (n + 1)) / 2 * hsum + 2 * (2 * (x : ℝ) ^ 2 + y) * hb - (K ^ n + L ^ n) / 2 * hKL - ha⟩
  exact (key n).1
