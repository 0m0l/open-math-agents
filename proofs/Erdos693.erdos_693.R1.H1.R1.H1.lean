import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hn h1
  obtain ⟨B, hB, hW, hGrid⟩ := hn
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hpw : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (show n ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ Nat.log 3 n) hpw
  rw [Real.log_pow] at hlog
  have hlogn : (Nat.log 3 n : ℝ) ≤ Real.log n := by
    calc
      (Nat.log 3 n : ℝ) ≤ (Nat.log 3 n : ℝ) * Real.log 3 := by
        simpa using mul_le_mul_of_nonneg_left hlog3 (by positivity : (0 : ℝ) ≤ Nat.log 3 n)
      _ ≤ _ := hlog
  refine ⟨B, hB, (show (B : ℝ) ≤ (Nat.log 3 n : ℝ) ^ C by exact_mod_cast hW).trans
    (pow_le_pow_left₀ (by positivity) hlogn _), ?_⟩
  rintro m ⟨t, rfl⟩ hm hM
  have hin : (B+1)*(n+1) ≤ B*t := (Nat.le_div_iff_mul_le (by omega)).1 (by omega)
  obtain ⟨q, d, hq, hqn, hnd, hd, hlo, hhi⟩ := hGrid t hin hM
  refine ⟨q, hq, hqn, ?_⟩
  have hleft : B * t / q < d := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [mul_comm] using hlo)
  have hright : d ≤ (B*t+B)/q := (Nat.le_div_iff_mul_le hq).2 (by simpa [mul_comm] using hhi)
  omega
