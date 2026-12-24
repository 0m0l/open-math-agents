import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1

/-! Chebyshev's lower bound implies that the n-th prime is eventually at most
`n ^ (1 + δ)` for every positive `δ`. The lower bound `n ≤ p_n` then gives the limit. -/
open Filter Real
open scoped Topology

private lemma pi_lower : ∀ᶠ x : ℝ in atTop, x / (2 * log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (32 : ℝ)] with x hlog hx
  have hx0 : 0 < x := by linarith
  simp only [id_eq, norm_eq_abs, abs_of_nonneg hx0.le] at hlog
  have hlogadd : log (x + 2) ≤ log 2 + log x := by
    rw [← log_mul (by norm_num) hx0.ne']
    exact log_le_log (by positivity) (by linarith)
  have hprod := mul_le_mul_of_nonneg_left
    (show (2 / 3 : ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ x - 1 by linarith)
  rw [← div_div]
  apply le_trans (div_le_div_of_nonneg_right ?_ (log_nonneg (by linarith))) (Chebyshev.pi_ge' (by linarith))
  linarith [le_abs_self (log x), log_two_lt_d9]

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1.H2 := by
  change Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let X := fun n : ℕ => (n : ℝ) ^ (1 + δ)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hX : Tendsto X atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 1 + δ by positivity)).comp hN
  have hsmall := hN.eventually ((isLittleO_log_rpow_atTop hδ).bound
    (show 0 < 1 / (4 * (1 + δ)) by positivity))
  filter_upwards [hX.eventually pi_lower, hsmall, eventually_ge_atTop 2] with n hcount hlog hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < log n := log_pos (by linarith)
  have hXlog : log (X n) = (1 + δ) * log n := log_rpow hn0 _
  simp only [norm_eq_abs, abs_of_pos hl, abs_of_pos (rpow_pos_of_pos hn0 δ)] at hlog
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hlog
  have hc : (n : ℝ) + 1 ≤ (Nat.primeCounting ⌊X n⌋₊ : ℝ) := by
    refine le_trans ?_ hcount
    rw [hXlog, le_div_iff₀ (by positivity)]
    dsimp [X]
    rw [rpow_add hn0, rpow_one]
    calc
      _ ≤ (2 * (n : ℝ)) * (2 * ((1 + δ) * log n)) := by gcongr <;> linarith
      _ = (n : ℝ) * (log n * (4 * (1 + δ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hn0.le
  have hcn : n + 1 ≤ Nat.primeCounting ⌊X n⌋₊ := by exact_mod_cast hc
  have hp : (Nat.nth Nat.Prime n : ℝ) ≤ X n := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (p := Nat.Prime)
      (by simpa [Nat.primeCounting, Nat.primeCounting'] using Nat.lt_of_succ_le hcn))
  have hnp : (n : ℝ) ≤ Nat.nth Nat.Prime n := by
    exact_mod_cast (show n ≤ Nat.nth Nat.Prime n by have := Nat.add_two_le_nth_prime n; omega)
  have low : 1 ≤ log (Nat.nth Nat.Prime n) / log n := by
    rw [le_div_iff₀ hl, one_mul]
    exact log_le_log hn0 hnp
  have high : log (Nat.nth Nat.Prime n) / log n ≤ 1 + δ := by
    rw [div_le_iff₀ hl, ← hXlog]
    exact log_le_log (hn0.trans_le hnp) hp
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr low)]
  dsimp [δ] at high
  linarith
