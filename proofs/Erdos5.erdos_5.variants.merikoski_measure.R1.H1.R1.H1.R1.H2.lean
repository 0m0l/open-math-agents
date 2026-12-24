import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1

-- Step Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R1.H2
-- Credit: @moussan
/-!
Uniform rescaling in the reduction by @bennybuoy, PR #285793, towards
J. Merikoski, Limit points of normalized prime gaps, Corollary 2.
-/

open Filter Real Erdos5

/-- For bounded normalized increments, the change of denominator on a
dyadic interval costs at most B times log 2 divided by log k. -/
private lemma dyadic_log_error {d N k B : ℝ} (hd : 0 ≤ d) (hN : 1 < N)
    (hlo : N ≤ k) (hhi : k ≤ 2 * N) (hb : d / log N ≤ B) :
    |d / log k - d / log N| ≤ B * log 2 / log k := by
  have hpos : 0 < N := by linarith
  have hL := log_pos hN
  have hle := log_le_log hpos hlo
  have hK := hL.trans_le hle
  have hdiff : log k - log N ≤ log 2 := by
    have h := log_le_log (hpos.trans_le hlo) hhi
    rw [log_mul (by norm_num) hpos.ne'] at h
    linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hd hL hle))]
  calc
    d / log N - d / log k = d / log N * (log k - log N) / log k := by
      field_simp
    _ ≤ B * log 2 / log k :=
      div_le_div_of_nonneg_right
        (mul_le_mul hb hdiff (sub_nonneg.mpr hle) ((div_nonneg hd hL.le).trans hb)) hK.le

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1.H2 := by
  intro B ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (exp (B * log 2 / ε))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 1] with N hMN hN
  intro x k hlo hhi hb
  have hkn : (N : ℝ) ≤ k := by exact_mod_cast hlo
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hk := log_pos (hN'.trans_le hkn)
  have hcut : B * log 2 / ε < log k := by
    apply (lt_log_iff_exp_lt (by linarith : (0 : ℝ) < k)).mpr
    exact hM.trans_le (by exact_mod_cast hMN.trans hlo)
  have hp : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ _)
  rw [← sub_div, sub_sub_sub_cancel_right, ← Nat.cast_sub hp] at hb ⊢
  refine lt_of_le_of_lt (dyadic_log_error (by positivity) hN' hkn
    (by exact_mod_cast hhi) hb) ?_
  exact (div_lt_iff₀ hk).mpr ((div_lt_iff₀' hε).mp hcut)
