import OMAStatements.S_mo_270682

open OMA.S_mo_270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb1 ⟨a, ha, hs⟩
  obtain ⟨M, hM⟩ := (ha.norm.isBoundedUnder_le).bddAbove_range_of_cofinite
  have hM' : ∀ i, ‖a i‖ ≤ M := fun i => hM ⟨i, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have key : ∀ n : ℕ, ‖b‖ ^ n ≤ M * ‖b‖ ^ (2 * n) := by
    intro n
    have h1 := (hs n).tsum_eq
    rw [← norm_pow, ← h1]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun i => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
    have hc : ‖((coeffZ i n : ℤ) : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K _
    have : ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ ≤ M := by
      calc ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ ≤ M * 1 :=
            mul_le_mul (hM' i) hc (norm_nonneg _) hM0
        _ = M := mul_one M
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have ht : Filter.Tendsto (fun n : ℕ => M * ‖b‖ ^ n) Filter.atTop (nhds (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hb1).const_mul M
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one))).exists
  have k := key n
  have hpow : 0 < ‖b‖ ^ n := pow_pos hbpos n
  have : ‖b‖ ^ n * 1 ≤ ‖b‖ ^ n * (M * ‖b‖ ^ n) := by
    calc ‖b‖ ^ n * 1 = ‖b‖ ^ n := mul_one _
      _ ≤ M * ‖b‖ ^ (2 * n) := k
      _ = ‖b‖ ^ n * (M * ‖b‖ ^ n) := by ring
  have := le_of_mul_le_mul_left this hpow
  linarith
