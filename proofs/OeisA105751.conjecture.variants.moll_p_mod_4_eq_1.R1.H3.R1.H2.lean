import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1

/-! Shorter proof of the logarithmic-slack limit step first proved by luciusacarr.
Bound the natural logarithm by the real logarithm to base p, then use the
standard limits log(n+1)/n -> 0 and 1/n -> 0. -/

open Filter Topology

theorem OMA.solution : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1.H2 := by
  intro p hp _ ε hε
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
  have hlim : Tendsto (fun n : ℕ =>
      ((p : ℝ) - 1) * (Real.logb p (n + 1) + 1) / n) atTop (𝓝 0) := by
    convert ((hl.div_const (Real.log p)).add
      (tendsto_const_div_atTop_nhds_zero_nat 1)).const_mul ((p : ℝ) - 1) using 1
    · ext n; simp only [Real.logb, Nat.cast_add, Nat.cast_one]; ring
    · simp
  have he := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε by exact_mod_cast hε))
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hp0 : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hb : ((p : ℝ) - 1) * ((Nat.log p (n + 1) : ℝ) + 1) / n ≤ (ε : ℝ) := by
    apply le_trans ?_ hn.le
    gcongr
    simpa only [Nat.cast_add, Nat.cast_one] using Real.natLog_le_logb (n + 1) p
  have hf : ((n : ℝ) + ((p : ℝ) - 1) * ((Nat.log p (n + 1) : ℝ) + 1)) / n ≤ 1 + (ε : ℝ) := by
    rw [add_div, div_self hnr.ne']
    linarith
  exact_mod_cast hf
