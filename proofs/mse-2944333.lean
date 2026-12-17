import OMAStatements.S_mse_2944333

open OMA.S_mse_2944333

-- Following Genbox and indexasuna's geometric-sum approach, cancel the
-- same power difference in both constant-exponent cases.
theorem OMA.solution : type_of% @OMA.S_mse_2944333.main := by
  intro k hk
  constructor <;> unfold constantQuotient <;> simp_rw [pow_mul]
  all_goals rw [geom₂_sum (by norm_num), div_right_comm, div_self] <;>
    first | apply sub_ne_zero.mpr | norm_num
  · exact (pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne').ne
  · exact (pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne').ne'
