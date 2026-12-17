import OMAStatements.S_mo_298936

open MeasureTheory Set OMA.S_mo_298936

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  have hint : Integrable input :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have hin0 : ∀ s, 0 ≤ input s := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨fun ε hε => ⟨by simp [kernel], fun t => ?_, fun f hf t ht => ?_⟩, hint, ?_, fun K => ?_⟩
  · have he := ((hasDerivAt_id t).const_mul (-ε)).exp
    refine (((hasDerivAt_id t).mul he).prodMk he).congr_deriv ?_
    simp [kernel]; constructor <;> ring
  · have key : ∀ g : ℝ → ℝ, Continuous g → (∀ s ∈ Icc 0 t, |g s| ≤ 1) →
        |∫ s in (0 : ℝ)..t, f s * g s| ≤ ∫ s in (0 : ℝ)..t, |f s| := fun g hg hgb => by
      calc |∫ s in (0 : ℝ)..t, f s * g s|
          = ‖∫ s in (0 : ℝ)..t, f s * g s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0 : ℝ)..t, ‖f s * g s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, |f s| :=
          intervalIntegral.integral_mono_on ht.1
            (hf.intervalIntegrable.mul_continuousOn hg.continuousOn).norm
            hf.intervalIntegrable.abs fun s hs => by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              nlinarith [hgb s hs, abs_nonneg (f s)]
    rw [Prod.norm_def]
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs]
    · refine key (fun s => (t - s) * Real.exp (-ε * (t - s))) (by fun_prop) fun s hs => ?_
      have he1 : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.2])
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (Real.exp_pos _).le)]
      nlinarith [hs.1, hs.2, ht.2, Real.exp_pos (-ε * (t - s))]
    · refine key (fun s => Real.exp (-ε * (t - s))) (by fun_prop) fun s hs => ?_
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [hs.2])
  · simp_rw [abs_of_nonneg (hin0 _)]
    rw [input, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 fun _ h => h.1]
    simp
  · set T : ℝ := 2 * |K| + 3
    have hT1 : 1 < T := by linarith [abs_nonneg K]
    refine ⟨1 / (2 * T), T, by positivity, hT1, ?_⟩
    have hlow : ∫ s in (0 : ℝ)..T, input s * ((T - 1) / 2) ≤
        ∫ s in (0 : ℝ)..T, input s * ((T - s) * Real.exp (-(1 / (2 * T)) * (T - s))) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hint.intervalIntegrable.mul_const _)
        (hint.intervalIntegrable.mul_continuousOn (by fun_prop)) fun s _ => ?_
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · simp only [input, indicator_of_mem hs, one_mul]
        have hex : (1 : ℝ) / 2 ≤ Real.exp (-(1 / (2 * T)) * (T - s)) := by
          have h1 : -(1 : ℝ) / 2 ≤ -(1 / (2 * T)) * (T - s) := by
            have hdiv : (T - s) / (2 * T) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith [hs.1]
            rw [neg_mul, one_div_mul_eq_div]
            linarith
          linarith [Real.add_one_le_exp (-(1 : ℝ) / 2), Real.exp_le_exp.2 h1]
        nlinarith [hs.2]
      · simp [input, indicator_of_notMem hs]
    have hint1 : ∫ s in (0 : ℝ)..T, input s = 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), input, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc_right hT1.le)]
      simp
    rw [intervalIntegral.integral_mul_const, hint1, one_mul] at hlow
    have hK : K < (T - 1) / 2 := by linarith [le_abs_self K]
    exact hK.trans_le (hlow.trans ((le_abs_self _).trans <| by
      rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _))
