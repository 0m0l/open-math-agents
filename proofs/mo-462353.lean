import OMAStatements.S_mo_462353

-- Credit: @bigdegenenergy

open OMA.S_mo_462353

private theorem periodCoeff_formula (n : ℕ) :
    periodCoeff n = 1 / ((n.factorial : ℚ) ^ 2) := by
  have hsub : 2 * n - n = n := by omega
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hq : (Nat.centralBinom n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
      ((2 * n).factorial : ℚ) := by exact_mod_cast h
  have hn (m : ℕ) : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  unfold periodCoeff
  apply (div_eq_div_iff (hn (2 * n)) (pow_ne_zero 2 (hn n))).2
  rw [one_mul, pow_two, ← mul_assoc, hq]

theorem OMA.solution : type_of% @OMA.S_mo_462353.main := by
  refine ⟨periodCoeff_formula, ?_⟩
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [theta, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    simp only [theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      period, PowerSeries.coeff_mk, periodCoeff_formula, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hs : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
