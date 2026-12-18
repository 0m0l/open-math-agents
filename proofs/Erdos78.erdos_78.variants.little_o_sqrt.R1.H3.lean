import OMAReductions.R_Erdos78_erdos_78_variants_little_o_sqrt_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_little_o_sqrt_R1.H3 := by
  refine ⟨fun n => 4 * 3 ^ Nat.log 16 n, ((((isLittleO_pow_pow_of_lt_left (by norm_num) (by norm_num : (3:ℝ) < 4)).comp_tendsto (tendsto_atTop_atTop.2 fun b => ⟨16^b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩)).const_mul_left 4).trans_isBigO (IsBigO.of_bound 1 ?_)), .of_forall fun n => ⟨Nat.log 16 n + 1, (Nat.lt_pow_succ_log_self (by norm_num) n).le, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), one_mul, abs_pow, abs_of_pos (four_pos : (0:ℝ) < 4)]
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_log_le_self 16 (by omega)
  · dsimp only
    rw [show (4 * 3 ^ Nat.log 16 n : ℝ) = ((4 * 3 ^ Nat.log 16 n : ℕ) : ℝ) by simp, Nat.ceil_natCast, pow_succ]
    have : 0 < 3 ^ Nat.log 16 n := by positivity
    omega
