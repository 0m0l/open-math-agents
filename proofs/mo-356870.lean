import OMAStatements.S_mo_356870

open MeasureTheory Filter OMA.S_mo_356870
open scoped Topology

/-- Sitan Chen's square-root obstruction (MathOverflow 356870) follows by averaging
the coordinate second moments and applying the quadratic lower bound for cosine. -/
private theorem exists_charFun_ge_half {d : ℕ} (hd : 0 < d) (μ : Measure (Vec d))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : Vec d, ‖ω‖ = Real.sqrt d ∧ (1 / 2 : ℝ) ≤ ‖charFun μ ω‖ := by
  have hunit : ∀ᵐ x : Vec d ∂μ, ∑ i : Fin d, (x i) ^ 2 ≤ 1 := by
    filter_upwards [hμ] with x hx
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hcoord (i : Fin d) : Integrable (fun x : Vec d => (x i) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hunit] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
  have hsum : (∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ) ≤ 1 := by
    rw [← integral_finsetSum Finset.univ (fun i _ => hcoord i)]
    calc
      _ ≤ ∫ _ : Vec d, (1 : ℝ) ∂μ :=
        integral_mono_ae (integrable_finsetSum _ fun i _ => hcoord i) (integrable_const _) hunit
      _ = 1 := by simp
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hsmall : ∃ i : Fin d, (∫ x, (x i) ^ 2 ∂μ) ≤ (d : ℝ)⁻¹ := by
    by_contra! h
    have hu : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hlt : (∑ _ : Fin d, (d : ℝ)⁻¹) < ∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ :=
      Finset.sum_lt_sum_of_nonempty hu fun i _ => h i
    simp [hd'] at hlt
    exact (not_lt_of_ge hsum) hlt
  obtain ⟨i, hi⟩ := hsmall
  let ω : Vec d := EuclideanSpace.single i (Real.sqrt d)
  refine ⟨ω, by simp [ω, Real.norm_of_nonneg (Real.sqrt_nonneg _)], ?_⟩
  let f := BoundedContinuousFunction.innerProbChar ω
  have hf : Integrable f μ := f.integrable μ
  have hquad : Integrable (fun x : Vec d => (d : ℝ) / 2 * (x i) ^ 2) μ :=
    (hcoord i).const_mul _
  calc
    (1 / 2 : ℝ) ≤ 1 - (d : ℝ) / 2 * (∫ x, (x i) ^ 2 ∂μ) := by
      have h := mul_le_mul_of_nonneg_left hi (show 0 ≤ (d : ℝ) / 2 by positivity)
      have hinv : (d : ℝ) / 2 * (d : ℝ)⁻¹ = 1 / 2 := by
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ hd']
      rw [hinv] at h
      linarith
    _ = ∫ x, 1 - (d : ℝ) / 2 * (x i) ^ 2 ∂μ := by
      rw [integral_sub (integrable_const _) hquad, integral_const_mul]
      simp
    _ ≤ (charFun μ ω).re := by
      rw [charFun_eq_integral_innerProbChar, ← RCLike.re_eq_complex_re, ← integral_re hf]
      apply integral_mono_ae ((integrable_const _).sub hquad) hf.re
      refine Eventually.of_forall fun x => ?_
      change 1 - (d : ℝ) / 2 * (x i) ^ 2 ≤ (f x).re
      simp only [f, BoundedContinuousFunction.innerProbChar_apply,
        ω, EuclideanSpace.inner_single_right, RCLike.conj_to_real, Complex.exp_ofReal_mul_I_re]
      simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_mul_eq_mul_div]
        using (Real.one_sub_sq_div_two_le_cos (x := Real.sqrt d * x i))
    _ ≤ ‖charFun μ ω‖ := Complex.re_le_norm _

private theorem decay_contradiction {D : ℕ} {μ : (d : ℕ) → Measure (Vec d)}
    {radius : ℕ → ℝ} {bound : ℝ → ℝ} (hProb : UnitBallProbabilities D μ)
    (hDecay : DecayBound D μ radius bound)
    (hRadius : ∀ᶠ d : ℕ in atTop, radius d ≤ Real.sqrt d)
    (hBound : ∀ᶠ d : ℕ in atTop, bound (Real.sqrt d) < 1 / 2) : False := by
  have h := (eventually_ge_atTop D).and
    ((eventually_ge_atTop (1 : ℕ)).and (hRadius.and hBound))
  obtain ⟨d, hdD, hd, hrd, hbd⟩ := h.exists
  obtain ⟨hμ, hUnit⟩ := hProb d hdD
  let _ : IsProbabilityMeasure (μ d) := hμ
  obtain ⟨ω, hω, hlo⟩ := exists_charFun_ge_half hd (μ d) hUnit
  rw [← hω] at hrd hbd
  exact (not_lt_of_ge (hlo.trans (hDecay d hdD ω hrd))) hbd

private theorem tendsto_sqrt_nat :
    Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem stretchedExponential_eventually_lt (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, StretchedExponential C (Real.sqrt d) < 1 / 2 := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (show 0 < (99 / 100 : ℝ) by norm_num)).comp tendsto_sqrt_nat)
  have hC : Tendsto (fun d : ℕ => StretchedExponential C (Real.sqrt d)) atTop (𝓝 0) := by
    simpa [StretchedExponential, Function.comp_def] using h.const_mul C
  exact hC.eventually_lt_const (by norm_num)

private theorem log_cutoff_le_sqrt (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, K * Real.log (d : ℝ) ≤ Real.sqrt d := by
  have h := ((isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).const_mul_left
    K).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventuallyLE] with d hd
  change ‖K * Real.log (d : ℝ)‖ ≤ ‖(d : ℝ) ^ (1 / 2 : ℝ)‖ at hd
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hd
  exact (le_abs_self _).trans hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  rintro (⟨D, μ, C, _, hProb, hDecay⟩ | ⟨D, μ, C, K, _, _, hProb, hDecay⟩ |
    ⟨D, μ, R, hProb, _, hRadius, hPowers⟩)
  · exact decay_contradiction hProb hDecay (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (stretchedExponential_eventually_lt C)
  · exact decay_contradiction hProb hDecay (log_cutoff_le_sqrt K)
      (stretchedExponential_eventually_lt C)
  · obtain ⟨C, _, hDecay⟩ := hPowers 1 Nat.one_pos
    have hcut : ∀ᶠ d : ℕ in atTop, R d ≤ Real.sqrt d := by
      simpa only [Real.sqrt_eq_rpow] using hRadius (1 / 2) (by norm_num)
    have hlim : Tendsto (fun d : ℕ => C / Real.sqrt d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_nat
    exact decay_contradiction hProb hDecay hcut
      (by simpa only [pow_one] using hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
