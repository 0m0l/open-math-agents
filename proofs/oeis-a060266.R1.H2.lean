import OMAReductions.R_oeis_a060266_R1

-- Proof of oeis-a060266.R1.H2

open Filter Topology

private lemma sum_log_two_mul (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (2 * (k : ℝ)) =
      (n : ℝ) * Real.log 2 + Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.factorial_succ]
    push_cast
    have hpos1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hpos2 : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (by norm_num) hpos1, Real.log_mul hpos1 hpos2]
    ring

private lemma log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp n :=
    Real.sum_le_exp_of_nonneg (by positivity) (n + 1)
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => (n : ℝ) ^ k / (k.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := hterm.trans hsum
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlog := Real.log_le_log (div_pos (pow_pos hn_pos n) hfac_pos) hle
  rw [Real.log_div (pow_ne_zero n (ne_of_gt hn_pos)) (ne_of_gt hfac_pos),
    Real.log_pow, Real.log_exp] at hlog
  linarith

private lemma log_factorial_upper (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hlog := Real.log_le_log hfac_pos hle
  rwa [Real.log_pow] at hlog

theorem OMA.solution : OMA.R_oeis_a060266_R1.H2 := by
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo_lim : Tendsto (fun n : ℕ => 1 + (Real.log 2 - 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  have hhi_lim : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    rw [sum_log_two_mul]
    have hlow := log_factorial_lower n hn1
    have hnum : (1 + (Real.log 2 - 1) / Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) ≤
        (n : ℝ) * Real.log 2 + Real.log (n.factorial : ℝ) := by
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
      have heq : (1 + (Real.log 2 - 1) / Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) =
          (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (Real.log 2 - 1) := by
        field_simp [hne]
      linarith
    exact (le_div_iff₀ hden_pos).mpr hnum
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    rw [sum_log_two_mul]
    have hup := log_factorial_upper n
    have hnum : (n : ℝ) * Real.log 2 + Real.log (n.factorial : ℝ) ≤
        (1 + Real.log 2 / Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
      have heq : (1 + Real.log 2 / Real.log (n : ℝ)) * ((n : ℝ) * Real.log (n : ℝ)) =
          (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
        field_simp [hne]
      linarith
    exact (div_le_iff₀ hden_pos).mpr hnum
