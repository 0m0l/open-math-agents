import OMAStatements.S_oeis_a267775

open OMA.S_oeis_a267775 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a267775.main := by
  have k : ∀ l c r, eca 207 l c r = (!l || c) := by decide
  have S t : ∀ x, state (t + 1) x = decide (x ≠ 1) := by
    induction t <;> grind [state]
  have F n : 9 * (a (n + 1) + 10 ^ n : ℤ) + 1 = 10 ^ (n + 2 + n + 1) := by
    have h : a (n + 1) + ∑ k ∈ range (n + 2 + n + 1), (if k = n + 2 then 10 ^ n else 0) = ∑ k ∈ range (n + 2 + n + 1), 10 ^ k := by
      rw [← sum_flip fun i => 10 ^ i, a, show 2 * (n + 1) = n + 2 + n by omega, ← sum_add_distrib]
      exact sum_congr rfl (by grind)
    have := geom_sum_mul_add 9 (n + 2 + n + 1)
    simp at h this
    linarith
  have z : a 0 = 1 := by decide
  use by rintro (_|_|_|_|n) _ <;> grind
  rw [show (10 : ℤ⟦X⟧) = C 10 by simp, show (100 : ℤ⟦X⟧) = C 100 by simp]
  ext (_|_|_|_|n) <;> simp [-eq_intCast, mul_sub, sub_mul, ← mul_assoc, coeff_X, coeff_X_pow, coeff_one] <;> grind
