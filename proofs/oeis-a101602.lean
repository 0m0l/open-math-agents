import OMAStatements.S_oeis_a101602

open Nat OMA.S_oeis_a101602 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a101602.main := by
  have : X * c ^ 2 = c - 1 := by
    ext (_ | n) <;> simp [c, sq, ↓coeff_succ_X_mul, coeff_mul, catalan_succ']
  have h n : a n = 3 ^ n * (catalan (n + 3) - 2 * catalan (n + 2)) := by
    rw [a, ← map_pow, coeff_rescale, ← coeff_X_pow_mul _ 3, (by grind : X ^ 3 * c ^ 4 = c - 1 - X * (c + c - 1))]
    simp [c, coeff_succ_X_mul, coeff_one]
    ring
  have r (k : ℕ) : (k + 2 : ℤ) * catalan (k + 1) = (4 * k + 2) * catalan k :=
    mod_cast mul_left_cancel₀ k.succ_ne_zero (by grind [succ_mul_catalan_eq_centralBinom, succ_mul_centralBinom_succ])
  exact fun | m + 2, _ => by
                linear_combination (norm := (simp [h]; ring)) 3 ^ m * 9 * (r (m + 4) - 4 * r (m + 3) + 4 * r (m + 2))
