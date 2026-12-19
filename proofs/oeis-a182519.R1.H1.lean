import OMAReductions.R_oeis_a182519_R1

theorem OMA.solution : OMA.R_oeis_a182519_R1.H1 := fun n p q hp hpq h => by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have := Real.log_le_sub_one_of_pos (div_pos q0 p0)
  rw [Real.log_div q0.ne' p0.ne', div_sub_one p0.ne', le_div_iff₀ p0] at this
  have := mul_le_mul_of_nonneg_left this n.cast_nonneg
  have : (q : ℝ) ^ n < p ^ (n + 1) := (Real.log_lt_log_iff (pow_pos q0 n) (pow_pos p0 _)).1 (by rw [Real.log_pow, Real.log_pow]; push_cast; nlinarith)
  exact_mod_cast this
