import OMAReductions.R_erdos_451_R2

open Filter

theorem OMA.solution : OMA.R_erdos_451_R2.H1 := by
  rintro ⟨f, hlg, hub, hlb⟩
  refine ⟨f, hlg, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / ε)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : 0 < m := by exact_mod_cast lt_trans (div_pos hlog2_pos hε) hm
    have hlog_le : Real.log 2 ≤ ε * m := by linarith [(div_le_iff₀ hε).mp hm.le]
    filter_upwards [hub m hm_pos] with k hk
    have h2_le : (2 : ℝ) ^ k ≤ (Real.exp (ε * k)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact lt_of_pow_lt_pow_left₀ m (Real.exp_nonneg _) (lt_of_lt_of_le (by exact_mod_cast hk) h2_le)
  · intro d _hd
    obtain ⟨n, hn⟩ := exists_nat_ge d
    filter_upwards [hlb n, eventually_ge_atTop 1] with k hk hk1
    have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hpow_le : (k : ℝ) ^ d ≤ (k : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hk1_real hn
    rw [Real.rpow_natCast] at hpow_le
    exact lt_of_le_of_lt hpow_le (by exact_mod_cast hk)

