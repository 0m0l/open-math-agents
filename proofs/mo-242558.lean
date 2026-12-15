import OMAStatements.S_mo_242558

theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt 3 := ⟨_, rfl⟩
  have hs0 : (0 : ℝ) < s := by
    rw [hsdef]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hs : s ^ 2 = 3 := by
    rw [hsdef]
    exact Real.sq_sqrt (by norm_num)
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hat : Real.arctan s⁻¹ = Real.pi / 6 := by
    rw [hsdef]
    exact Real.arctan_inv_sqrt_three
  show ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 3) =
    Real.pi / (3 * Real.sqrt 3) + 1 / 3 * Real.log 2
  rw [← hsdef]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 1 / 3 * Real.log (1 + x) - 1 / 6 * Real.log (x ^ 2 - x + 1)
        + 1 / s * Real.arctan ((2 * x - 1) / s)) (1 / (1 + t ^ 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have h1 : 1 + t ≠ 0 := by positivity
    have hq : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1)]
    have h3 : 3 + (2 * t - 1) ^ 2 ≠ 0 := by positivity
    have h3s : s ^ 2 + (2 * t - 1) ^ 2 ≠ 0 := by
      rw [hs]
      exact h3
    have h4 : 1 + t ^ 3 ≠ 0 := by positivity
    have d1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add 1).log h1
    have d2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 - x + 1))
        ((2 * t - 1) / (t ^ 2 - t + 1)) t := by
      have h := ((((hasDerivAt_id' t).pow 2).sub (hasDerivAt_id' t)).add_const 1).log hq
      refine h.congr_deriv ?_
      norm_num
    have d3 : HasDerivAt (fun x : ℝ => Real.arctan ((2 * x - 1) / s))
        (2 * s / (3 + (2 * t - 1) ^ 2)) t := by
      have h := ((((hasDerivAt_id' t).const_mul 2).sub_const 1).div_const s).arctan
      refine h.congr_deriv ?_
      rw [← hs]
      field_simp
    have h := ((d1.const_mul (1 / 3)).sub (d2.const_mul (1 / 6))).add (d3.const_mul (1 / s))
    refine h.congr_deriv ?_
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = t ^ 2 - t + 1 := ⟨_, rfl⟩
    have hq' : q ≠ 0 := by
      rw [hqdef]
      exact hq
    have hfac : 1 + t ^ 3 = (1 + t) * q := by
      rw [hqdef]
      ring
    have h3' : 3 + (2 * t - 1) ^ 2 = 4 * q := by
      rw [hqdef]
      ring
    rw [hfac, h3', ← hqdef]
    field_simp
    subst hqdef
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 3)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht0 := ht.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : (2 * (1 : ℝ) - 1) / s = s⁻¹ := by ring
  have e0 : (2 * (0 : ℝ) - 1) / s = -s⁻¹ := by ring
  have l2 : (1 : ℝ) + 1 = 2 := by norm_num
  have q1 : (1 : ℝ) ^ 2 - 1 + 1 = 1 := by norm_num
  have q0 : (0 : ℝ) ^ 2 - 0 + 1 = 1 := by norm_num
  have a0 : (1 : ℝ) + 0 = 1 := by norm_num
  rw [e1, e0, Real.arctan_neg, hat, l2, q1, q0, a0, Real.log_one]
  field_simp
  ring
