import OMAStatements.S_mo_238554

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := (m : ℝ)) (by positivity) hm'
  have hp : (1 / (m : ℝ)) ^ ((n : ℝ) + 1) = 1 / (m : ℝ) ^ (n + 1) := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    simp [div_pow]
  rw [hp, Real.Gamma_nat_eq_factorial] at h
  simpa [Real.rpow_natCast, ← Real.exp_nat_mul, div_eq_mul_inv, mul_comm] using h