import OMAStatements.S_mo_239092

private lemma intervalIntegrable_rpow_mul_one_sub_rpow {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * (1 - r) ^ (v - 1)) MeasureTheory.volume 0 1 := by
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * (1 - r) ^ (v - 1))
      MeasureTheory.volume 0 (1 / 2) := by
    have ha : IntervalIntegrable (fun r : ℝ => r ^ (u - 1)) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hb : ContinuousOn (fun r : ℝ => (1 - r) ^ (v - 1)) (Set.uIcc 0 (1 / 2)) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by simp; linarith [hr.2]))).continuousWithinAt
    exact ha.mul_continuousOn hb
  have h2 : IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * (1 - r) ^ (v - 1))
      MeasureTheory.volume (1 / 2) 1 := by
    have ha : ContinuousOn (fun r : ℝ => r ^ (u - 1)) (Set.uIcc (1 / 2) 1) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
      exact (continuousAt_id.rpow_const (Or.inl (by simp; linarith [hr.1]))).continuousWithinAt
    have hb0 : IntervalIntegrable (fun r : ℝ => r ^ (v - 1)) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hb : IntervalIntegrable (fun r : ℝ => (1 - r) ^ (v - 1))
        MeasureTheory.volume (1 / 2) 1 := by
      have := hb0.comp_sub_left 1
      simpa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using this.symm
    exact hb.continuousOn_mul ha
  exact h1.trans h2

private lemma real_beta_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ r in (0 : ℝ)..1, r ^ (u - 1) * (1 - r) ^ (v - 1) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by exact_mod_cast hu : 0 < (u : ℂ).re) (by exact_mod_cast hv : 0 < (v : ℂ).re)
  have hbeta : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ r in (0 : ℝ)..1, r ^ (u - 1) * (1 - r) ^ (v - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hr0, Complex.ofReal_cpow hr1]
    push_cast
    rfl
  rw [hbeta, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal] at hC
  have hR : Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ r in (0 : ℝ)..1, r ^ (u - 1) * (1 - r) ^ (v - 1) := by
    exact_mod_cast hC
  have hGpos : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
  field_simp [hGpos]
  linarith

private lemma integral_rpow_div_sub_rpow {α u t : ℝ} (hα1 : α < 1) (hu : 0 < u) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, s ^ (u - 1) / (t - s) ^ α =
      t ^ (u - α) * (Real.Gamma u * Real.Gamma (1 - α) / Real.Gamma (u + 1 - α)) := by
  have hsub : ∫ r in (0 : ℝ)..1, (t * r) ^ (u - 1) / (t - t * r) ^ α =
      t⁻¹ * ∫ s in (0 : ℝ)..t, s ^ (u - 1) / (t - s) ^ α := by
    have := intervalIntegral.integral_comp_mul_left
      (fun s => s ^ (u - 1) / (t - s) ^ α) ht.ne' (a := (0 : ℝ)) (b := 1)
    simpa [smul_eq_mul, mul_zero, mul_one] using this
  have hfactor : ∫ r in (0 : ℝ)..1, (t * r) ^ (u - 1) / (t - t * r) ^ α =
      t ^ (u - 1 - α) * ∫ r in (0 : ℝ)..1, r ^ (u - 1) * (1 - r) ^ ((1 - α) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have h1 : t - t * r = t * (1 - r) := by ring
    rw [h1, Real.mul_rpow ht.le hr0, Real.mul_rpow ht.le hr1,
      show (1 - α) - 1 = -α by ring, Real.rpow_neg hr1, div_eq_mul_inv,
      mul_inv, ← Real.rpow_neg ht.le]
    have htpow : t ^ (u - 1 - α) = t ^ (u - 1) * t ^ (-α) := by
      rw [← Real.rpow_add ht]
      ring_nf
    rw [htpow]
    ring
  have hI : ∫ s in (0 : ℝ)..t, s ^ (u - 1) / (t - s) ^ α =
      t * ∫ r in (0 : ℝ)..1, (t * r) ^ (u - 1) / (t - t * r) ^ α := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hI, hfactor, real_beta_integral hu (sub_pos.mpr hα1), ← mul_assoc]
  have htpow2 : t * t ^ (u - 1 - α) = t ^ (u - α) := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    ring_nf
  rw [htpow2, show u + (1 - α) = u + 1 - α by ring]

private lemma intervalIntegrable_rpow_div_sub_rpow {α u t : ℝ}
    (hα1 : α < 1) (hu : 0 < u) (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ => s ^ (u - 1) / (t - s) ^ α) MeasureTheory.volume 0 t := by
  have h1 : IntervalIntegrable (fun s : ℝ => s ^ (u - 1) * ((t - s) ^ α)⁻¹)
      MeasureTheory.volume 0 (t / 2) := by
    have ha : IntervalIntegrable (fun s : ℝ => s ^ (u - 1)) MeasureTheory.volume 0 (t / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hb : ContinuousOn (fun s : ℝ => ((t - s) ^ α)⁻¹) (Set.uIcc 0 (t / 2)) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hpos : 0 < t - s := by linarith [hs.2]
      exact (((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl hpos.ne')).inv₀ (Real.rpow_pos_of_pos hpos α).ne').continuousWithinAt
    exact ha.mul_continuousOn hb
  have h2 : IntervalIntegrable (fun s : ℝ => s ^ (u - 1) * ((t - s) ^ α)⁻¹)
      MeasureTheory.volume (t / 2) t := by
    have ha : ContinuousOn (fun s : ℝ => s ^ (u - 1)) (Set.uIcc (t / 2) t) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact (continuousAt_id.rpow_const (Or.inl (by simp; linarith [hs.1]))).continuousWithinAt
    have hb0 : IntervalIntegrable (fun s : ℝ => s ^ (-α)) MeasureTheory.volume 0 (t / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hb1 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-α))
        MeasureTheory.volume (t / 2) t := by
      have := hb0.comp_sub_left t
      simpa [show t - t / 2 = t / 2 by ring, sub_zero] using this.symm
    have hb : IntervalIntegrable (fun s : ℝ => ((t - s) ^ α)⁻¹)
        MeasureTheory.volume (t / 2) t := by
      refine hb1.congr (fun s hs => ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      exact Real.rpow_neg (sub_nonneg.mpr hs.2) α
    exact hb.continuousOn_mul ha
  simpa only [div_eq_mul_inv] using h1.trans h2

private lemma polynomial_iterate_deriv_eq_zero (p : Polynomial ℝ) :
    Polynomial.derivative^[p.natDegree + 1] p = 0 := by
  have h : ∀ k : ℕ, ∀ q : Polynomial ℝ, q.natDegree < k → Polynomial.derivative^[k] q = 0 := by
    intro k
    induction k with
    | zero => intro q hq; omega
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      by_cases hq0 : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C]
        clear ih hq hq0
        induction k with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihm]
      · exact ih (Polynomial.derivative q) (by have := Polynomial.natDegree_derivative_lt hq0; omega)
  exact h (p.natDegree + 1) p (Nat.lt_succ_self _)

theorem OMA.solution : type_of% @OMA.S_mo_239092.main := by
  intro α hα0 hα1 p
  dsimp only
  constructor
  · intro x
    rw [Finset.sum_eq_single 0]
    · simp [Real.Gamma_one]
    · intro k _ hk0
      have hkpos : (0 : ℝ) < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hα0
      rw [Real.zero_rpow hkpos.ne', zero_div, mul_zero, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro t ht x
    set N := p.natDegree
    have hdx : deriv (fun y =>
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
            (Polynomial.derivative^[k] p).eval y) x =
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
            (Polynomial.derivative^[k + 1] p).eval x := by
      have hhas : HasDerivAt (fun y =>
          ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k] p).eval y)
          (∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k + 1] p).eval x) x := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hp := (Polynomial.derivative^[k] p).hasDerivAt x
        rw [← Function.iterate_succ_apply' Polynomial.derivative k p] at hp
        exact hp.const_mul _
      rw [hhas.deriv, Finset.sum_range_succ, polynomial_iterate_deriv_eq_zero p,
        Polynomial.eval_zero, mul_zero, add_zero]
    have hdt : ∀ s : ℝ, 0 < s →
        deriv (fun r =>
          ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (r ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k] p).eval x) s =
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ (k + 1) * (s ^ (((k + 1 : ℕ) : ℝ) * α - 1) /
            Real.Gamma (((k + 1 : ℕ) : ℝ) * α)) *
            (Polynomial.derivative^[k + 1] p).eval x := by
      intro s hs
      have hhas : HasDerivAt (fun r =>
          ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (r ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k] p).eval x)
          (∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (((k : ℝ) * α * s ^ ((k : ℝ) * α - 1)) /
              Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k] p).eval x) s := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hr := Real.hasDerivAt_rpow_const (p := (k : ℝ) * α) (Or.inl hs.ne')
        exact ((hr.div_const _).const_mul _).mul_const _
      rw [hhas.deriv, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * α :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hα0
      rw [Real.Gamma_add_one hkpos.ne']
      field_simp [hkpos.ne']
    rw [hdx, OMA.S_mo_239092.caputoDeriv]
    have hint_eq : ∫ s in (0 : ℝ)..t,
        deriv (fun r =>
          ∑ k ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ k * (r ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
              (Polynomial.derivative^[k] p).eval x) s / (t - s) ^ α =
        ∫ s in (0 : ℝ)..t,
          ∑ k ∈ Finset.range N,
            ((-1 : ℝ) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * α) *
              (Polynomial.derivative^[k + 1] p).eval x) *
              (s ^ (((k + 1 : ℕ) : ℝ) * α - 1) / (t - s) ^ α) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
      rw [Set.uIoc_of_le ht.le] at hs
      rw [hdt s hs.1, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hint_eq, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * α :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hα0
      rw [intervalIntegral.integral_const_mul, integral_rpow_div_sub_rpow hα1 hkpos ht]
      have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
      have hGk : Real.Gamma (((k + 1 : ℕ) : ℝ) * α) ≠ 0 := (Real.Gamma_pos_of_pos hkpos).ne'
      have hexp1 : ((k + 1 : ℕ) : ℝ) * α - α = (k : ℝ) * α := by push_cast; ring
      have hexp2 : ((k + 1 : ℕ) : ℝ) * α + 1 - α = (k : ℝ) * α + 1 := by push_cast; ring
      rw [hexp1, hexp2, pow_succ]
      field_simp [hG1, hGk]
      ring
    · intro k _
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * α :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hα0
      exact (intervalIntegrable_rpow_div_sub_rpow hα1 hkpos ht).const_mul _
