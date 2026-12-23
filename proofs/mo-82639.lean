import OMAStatements.S_mo_82639

theorem OMA.solution : type_of% @OMA.S_mo_82639.main := by
  constructor
  · have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num)
    have hslope := hderiv.tendsto_slope_zero
    have hx : Filter.Tendsto (fun k : ℕ => (-1 / 2 : ℝ) / (k : ℝ)) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact div_ne_zero (by norm_num) hk0
    have hcomp := hslope.comp hx
    have hlog : Filter.Tendsto (fun k : ℕ => (k : ℝ) * Real.log (1 - (1 : ℝ) / (2 * (k : ℝ))))
        Filter.atTop (nhds (-1 / 2)) := by
      have hmul := (tendsto_const_nhds (x := (-1 / 2 : ℝ))).mul hcomp
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_apply, zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul]
      have heq : 1 + (-1 / 2 : ℝ) / (k : ℝ) = 1 - (1 : ℝ) / (2 * (k : ℝ)) := by ring
      rw [heq]
      field_simp [hk0]
    have hexp := (Real.continuous_exp.tendsto (-1 / 2)).comp hlog
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < 1 - (1 : ℝ) / (2 * (k : ℝ)) := by
      have : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  · have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        exact h1
      nlinarith [Real.exp_pos (1 / 2)]
    have h3 : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [h3]
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
    rw [gt_iff_lt, lt_inv_comm₀ (by norm_num) hpos]
    linarith
