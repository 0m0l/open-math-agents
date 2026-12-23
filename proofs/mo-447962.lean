import OMAStatements.S_mo_447962

open MeasureTheory Polynomial

private lemma quad_roots_card_two (c b : ℝ) (h : 0 ≤ b ^ 2 - 4 * c) :
    (X ^ 2 + C b * X + C c : Polynomial ℝ).roots.card = 2 := by
  set d := Real.sqrt (b ^ 2 - 4 * c)
  have hd : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt h
  set r₁ := (-b + d) / 2
  set r₂ := (-b - d) / 2
  have hfac : (X ^ 2 + C b * X + C c : Polynomial ℝ) = (X - C r₁) * (X - C r₂) := by
    have h1 : r₁ + r₂ = -b := by ring
    have h2 : r₁ * r₂ = c := by
      have : r₁ * r₂ = (b ^ 2 - d ^ 2) / 4 := by ring
      rw [this, hd]
      ring
    calc (X ^ 2 + C b * X + C c : Polynomial ℝ)
        = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by rw [h1, h2]; simp [sub_eq_add_neg]
      _ = (X - C r₁) * (X - C r₂) := by
          simp only [map_add, map_mul]
          ring
  rw [hfac, roots_mul]
  · simp [roots_X_sub_C]
  · exact mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)

private lemma quad_roots_card_zero (c b : ℝ) (h : b ^ 2 - 4 * c < 0) :
    (X ^ 2 + C b * X + C c : Polynomial ℝ).roots.card = 0 := by
  rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [mem_roots] at hx
  · simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hx
    have : (x + b / 2) ^ 2 + (4 * c - b ^ 2) / 4 = 0 := by linarith
    nlinarith [sq_nonneg (x + b / 2)]
  · intro h0
    have := congr_arg (fun p => p.coeff 2) h0
    simp [coeff_X_pow] at this

private lemma rootCountSet_two_eq :
    OMA.S_mo_447962.rootCountSet 2 =
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Icc (-1 : ℝ) (p.2 ^ 2 / 4)} := by
  ext ⟨c, b⟩
  simp only [OMA.S_mo_447962.rootCountSet, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, ⟨hb1, hb2⟩, hcard⟩
    refine ⟨⟨hb1, hb2⟩, hc1, ?_⟩
    by_contra hlt
    push_neg at hlt
    have h0 := quad_roots_card_zero c b (by linarith)
    omega
  · rintro ⟨⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩
    have hb_sq : b ^ 2 ≤ 1 := by nlinarith
    refine ⟨⟨hc1, by linarith⟩, ⟨hb1, hb2⟩, quad_roots_card_two c b (by linarith)⟩

private lemma rootCountSet_zero_eq :
    OMA.S_mo_447962.rootCountSet 0 =
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Ioc (p.2 ^ 2 / 4) 1} := by
  ext ⟨c, b⟩
  simp only [OMA.S_mo_447962.rootCountSet, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, ⟨hb1, hb2⟩, hcard⟩
    refine ⟨⟨hb1, hb2⟩, ?_, hc2⟩
    by_contra hle
    push_neg at hle
    have h2 := quad_roots_card_two c b (by linarith)
    omega
  · rintro ⟨⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩
    have hb_sq : 0 ≤ b ^ 2 := sq_nonneg b
    refine ⟨⟨by linarith, hc2⟩, ⟨hb1, hb2⟩, quad_roots_card_zero c b (by linarith)⟩

theorem OMA.solution : type_of% @OMA.S_mo_447962.main := by
  have h2 : volume (OMA.S_mo_447962.rootCountSet 2) = ENNReal.ofReal (13 / 6) := by
    rw [rootCountSet_two_eq]
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Icc (-1 : ℝ) (p.2 ^ 2 / 4)} := by
      have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1} :=
        measurableSet_Icc.preimage measurable_snd
      have h2 : MeasurableSet {p : ℝ × ℝ | (-1 : ℝ) ≤ p.1} :=
        measurableSet_le measurable_const measurable_fst
      have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ^ 2 / 4} :=
        measurableSet_le measurable_fst ((measurable_snd.pow_const 2).div_const 4)
      exact h1.inter (h2.inter h3)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    have hsec : ∀ b : ℝ,
        volume ((fun c : ℝ => (c, b)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Icc (-1 : ℝ) (p.2 ^ 2 / 4)}) =
          Set.indicator (Set.Icc (-1 : ℝ) 1) (fun b => ENNReal.ofReal (b ^ 2 / 4 + 1)) b := by
      intro b
      by_cases hb : b ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hb, Set.preimage_setOf_eq, hb, true_and, Set.setOf_mem_eq]
        rw [Real.volume_Icc]
        ring_nf
      · simp only [Set.indicator_of_notMem hb, Set.preimage_setOf_eq, hb, false_and,
          Set.setOf_false, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hint : ∫ b in (-1 : ℝ)..1, (b ^ 2 / 4 + 1) = 13 / 6 := by
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
        norm_num
      exact hint
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards with b
      positivity
  have h0 : volume (OMA.S_mo_447962.rootCountSet 0) = ENNReal.ofReal (11 / 6) := by
    rw [rootCountSet_zero_eq]
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Ioc (p.2 ^ 2 / 4) 1} := by
      have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1} :=
        measurableSet_Icc.preimage measurable_snd
      have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ^ 2 / 4 < p.1} :=
        measurableSet_lt ((measurable_snd.pow_const 2).div_const 4) measurable_fst
      have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 1} :=
        measurableSet_le measurable_fst measurable_const
      exact h1.inter (h2.inter h3)
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
    have hsec : ∀ b : ℝ,
        volume ((fun c : ℝ => (c, b)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.1 ∈ Set.Ioc (p.2 ^ 2 / 4) 1}) =
          Set.indicator (Set.Icc (-1 : ℝ) 1) (fun b => ENNReal.ofReal (1 - b ^ 2 / 4)) b := by
      intro b
      by_cases hb : b ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hb, Set.preimage_setOf_eq, hb, true_and, Set.setOf_mem_eq]
        rw [Real.volume_Ioc]
      · simp only [Set.indicator_of_notMem hb, Set.preimage_setOf_eq, hb, false_and,
          Set.setOf_false, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hint : ∫ b in (-1 : ℝ)..1, (1 - b ^ 2 / 4) = 11 / 6 := by
        rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
        norm_num
      exact hint
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
      change (0 : ℝ) ≤ 1 - b ^ 2 / 4
      have : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
      linarith
  refine ⟨h2, h0, ?_⟩
  rw [h0, h2]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
