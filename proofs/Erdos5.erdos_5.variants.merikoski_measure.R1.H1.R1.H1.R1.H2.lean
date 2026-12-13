import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1

open Filter Real Erdos5

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1.H2 := by
  intro B ε he
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (B * log 2 / ε)),
    eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  intro x k hk hk' hb
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hp := log_pos hn
  have hl := log_le_log (by linarith : (0 : ℝ) < N) (Nat.cast_le.mpr hk)
  have hq := hp.trans_le hl
  have hu : log k ≤ log 2 + log N := by
    rw [← log_mul (by norm_num) (by linarith : (N : ℝ) ≠ 0)]
    exact log_le_log (by linarith [(Nat.cast_le.mpr hk : (N : ℝ) ≤ k)]) (by exact_mod_cast hk')
  have hprime := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ k)
  rw [← sub_div, sub_sub_sub_cancel_right, ← Nat.cast_sub hprime] at hb ⊢
  change (primeGap k : ℝ) / log N ≤ B at hb
  change |(primeGap k : ℝ) / log k - (primeGap k : ℝ) / log N| < ε
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hl))]
  rw [show (primeGap k : ℝ) / log N - (primeGap k : ℝ) / log k =
      ((primeGap k : ℝ) / log N * (log k - log N)) / log k by
        field_simp
        <;> ring]
  apply (div_lt_iff₀ hq).mpr
  refine lt_of_le_of_lt (mul_le_mul hb (show log k - log N ≤ log 2 by linarith)
    (sub_nonneg.mpr hl) (le_trans (by positivity) hb)) ?_
  change B * log 2 / ε < log N at hlarge
  rw [mul_comm ε]
  exact (div_lt_iff₀ he).mp (hlarge.trans_le hl)
