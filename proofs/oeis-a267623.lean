import OMAStatements.S_oeis_a267623

open OMA.S_oeis_a267623 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a267623.main := by
  have L (n) : ∀ x, state (n + 1) x = (x + n != 0) := by
    induction n <;> intro x <;> simp only [state, step, show ∀ l c r, rule l c r = (!c || r) by decide, initial] at * <;>
      rw [Bool.eq_iff_iff] <;> simp [*] <;> omega
  have h (m) : a (m + 2) = 10 * a (m + 1) + 1 := by simp [a, column, L, bit]; omega
  constructor
  rintro (_ | _ | _ | m) <;> simp_all; omega
  trans series - X * (11 • series - X * (10 • series))
  ring
  ext (_ | _ | _ | m) <;> simp only [map_sub, map_nsmul, coeff_succ_X_mul] <;>
    simp [series, coeff_X, h, show a 0 = 1 ∧ a 1 = 10 by decide]; omega
