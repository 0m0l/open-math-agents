import OMAStatements.S_mo_307009

namespace OMA.S_mo_307009

private lemma integral_sin_sq_period (L : ℝ) (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, Real.sin (Real.pi * x / L) ^ 2 = L / 2 := by
  have hpiL : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero (ne_of_gt hL)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => t / 2 - L / (4 * Real.pi) * Real.sin (2 * Real.pi * t / L))
        (Real.sin (Real.pi * x / L) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x := (hasDerivAt_id x).div_const 2
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t / L) (2 * Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
    have h2 : HasDerivAt (fun t : ℝ => L / (4 * Real.pi) * Real.sin (2 * Real.pi * t / L))
        (L / (4 * Real.pi) * (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L))) x :=
      (hlin.sin).const_mul (L / (4 * Real.pi))
    have hval : (1 / 2 : ℝ) -
        L / (4 * Real.pi) * (Real.cos (2 * Real.pi * x / L) * (2 * Real.pi / L)) =
        Real.sin (Real.pi * x / L) ^ 2 := by
      have harg : 2 * Real.pi * x / L = 2 * (Real.pi * x / L) := by ring
      rw [harg, Real.cos_two_mul']
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hL0 : L ≠ 0 := ne_of_gt hL
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / L)
      field_simp [hpi, hL0]
      linarith
    exact hval ▸ h1.sub h2
  have hcont : Continuous (fun x : ℝ => Real.sin (Real.pi * x / L) ^ 2) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 L)]
  have hL0 : L ≠ 0 := ne_of_gt hL
  have h2pi : 2 * Real.pi * L / L = 2 * Real.pi := by field_simp [hL0]
  simp [h2pi, Real.sin_two_pi]

private lemma integral_cos_sq_period (L : ℝ) (hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, Real.cos (Real.pi * x / L) ^ 2 = L / 2 := by
  have hsum : ∫ x in (0 : ℝ)..L, (Real.sin (Real.pi * x / L) ^ 2 + Real.cos (Real.pi * x / L) ^ 2) = L := by
    have h1 : (fun x : ℝ => Real.sin (Real.pi * x / L) ^ 2 + Real.cos (Real.pi * x / L) ^ 2) =
        fun _ => (1 : ℝ) := by
      ext x
      exact Real.sin_sq_add_cos_sq _
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hcsin : Continuous (fun x : ℝ => Real.sin (Real.pi * x / L) ^ 2) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)).pow 2
  have hccos : Continuous (fun x : ℝ => Real.cos (Real.pi * x / L) ^ 2) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)).pow 2
  rw [intervalIntegral.integral_add (hcsin.intervalIntegrable 0 L) (hccos.intervalIntegrable 0 L),
      integral_sin_sq_period L hL] at hsum
  linarith

private lemma part1_poincare_wirtinger (L : ℝ) (u u' : ℝ → ℝ)
    (hL : 0 < L)
    (hu_deriv : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x)
    (hu'_cont : ContinuousOn u' (Set.Icc (0 : ℝ) L))
    (hu0 : u 0 = 0)
    (huL : u L = 0) :
    (Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 ∧
    ((Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 = ∫ x in (0 : ℝ)..L, u' x ^ 2 ↔
      ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) L, u x = c * Real.sin (Real.pi * x / L)) := by
  let φ : ℝ → ℝ := fun x => Real.sin (Real.pi * x / L)
  let φ' : ℝ → ℝ := fun x => (Real.pi / L) * Real.cos (Real.pi * x / L)
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) L) := fun x hx =>
    (hu_deriv x hx).continuousAt.continuousWithinAt
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / L) (Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const L
    have hval : Real.cos (Real.pi * x / L) * (Real.pi / L) = φ' x := by
      simp only [φ']
      ring
    exact hval ▸ hlin.sin
  have hφ'_deriv : ∀ x : ℝ, HasDerivAt φ' (-((Real.pi / L) ^ 2) * φ x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / L) (Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const L
    have hc := (hlin.cos).const_mul (Real.pi / L)
    have hval : (Real.pi / L) * (-Real.sin (Real.pi * x / L) * (Real.pi / L)) =
        -((Real.pi / L) ^ 2) * φ x := by
      simp only [φ]
      ring
    exact hval ▸ hc
  have hφ_pos : ∀ x ∈ Set.Ioo (0 : ℝ) L, 0 < φ x := by
    intro x hx
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos Real.pi_pos hx.1) hL
    · rw [div_lt_iff₀ hL]
      nlinarith [Real.pi_pos, hx.2]
  have hφ_cont : Continuous φ :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L))
  -- Picone identity on (0, L)
  have hpicone : ∀ x ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => φ' t / φ t * u t ^ 2)
        (u' x ^ 2 - (Real.pi / L) ^ 2 * u x ^ 2 - (u' x - φ' x / φ x * u x) ^ 2) x := by
    intro x hx
    have hφne : φ x ≠ 0 := ne_of_gt (hφ_pos x hx)
    have hq := (hφ'_deriv x).div (hφ_deriv x) hφne
    have hu2 := (hu_deriv x (Set.Ioo_subset_Icc_self hx)).pow 2
    have hm := hq.mul hu2
    have hval : (-((Real.pi / L) ^ 2) * φ x * φ x - φ' x * φ' x) / φ x ^ 2 * u x ^ 2 +
        φ' x / φ x * ((2 : ℝ) * u x ^ (2 - 1) * u' x) =
        u' x ^ 2 - (Real.pi / L) ^ 2 * u x ^ 2 - (u' x - φ' x / φ x * u x) ^ 2 := by
      field_simp [hφne]
      ring
    exact hval ▸ hm
  let diffFn : ℝ → ℝ := fun x => u' x ^ 2 - (Real.pi / L) ^ 2 * u x ^ 2
  let remFn : ℝ → ℝ := fun x => (u' x - φ' x / φ x * u x) ^ 2
  have hdiff_cont : ContinuousOn diffFn (Set.Icc (0 : ℝ) L) :=
    (hu'_cont.pow 2).sub (continuousOn_const.mul (hu_cont.pow 2))
  have hpicone_int : ∀ δ : ℝ, 0 < δ → δ < L / 2 →
      ∫ x in δ..(L - δ), diffFn x =
        (∫ x in δ..(L - δ), remFn x) +
          (φ' (L - δ) / φ (L - δ) * u (L - δ) ^ 2 - φ' δ / φ δ * u δ ^ 2) := by
    intro δ hδ hδL
    have hsub : Set.uIcc δ (L - δ) ⊆ Set.Ioo (0 : ℝ) L := by
      rw [Set.uIcc_of_le (by linarith)]
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub_icc : Set.uIcc δ (L - δ) ⊆ Set.Icc (0 : ℝ) L :=
      hsub.trans Set.Ioo_subset_Icc_self
    have hrem_cont : ContinuousOn remFn (Set.uIcc δ (L - δ)) := by
      refine ((hu'_cont.mono hsub_icc).sub ?_).pow 2
      refine (hφ'_cont.continuousOn.div hφ_cont.continuousOn fun x hx =>
        ne_of_gt (hφ_pos x (hsub hx))).mul (hu_cont.mono hsub_icc)
    have hdiff_int : IntervalIntegrable diffFn MeasureTheory.volume δ (L - δ) :=
      (hdiff_cont.mono hsub_icc).intervalIntegrable
    have hrem_int : IntervalIntegrable remFn MeasureTheory.volume δ (L - δ) :=
      hrem_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hpicone x (hsub hx)) (hdiff_int.sub hrem_int)
    rw [intervalIntegral.integral_sub hdiff_int hrem_int] at hftc
    linarith
  -- Boundary terms vanish as δ → 0+
  have hbd_zero : Filter.Tendsto (fun δ : ℝ => φ' δ / φ δ * u δ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hu_slope : Filter.Tendsto (fun δ : ℝ => u δ / δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (u' 0)) := by
      have h := (hu_deriv 0 (Set.left_mem_Icc.mpr (le_of_lt hL))).tendsto_slope_zero_right
      simpa [hu0, smul_eq_mul, div_eq_inv_mul] using h
    have hφ_slope : Filter.Tendsto (fun δ : ℝ => φ δ / δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / L)) := by
      have h := (hφ_deriv 0).tendsto_slope_zero_right
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ'0 : φ' 0 = Real.pi / L := by simp [φ']
      simpa [hφ0, hφ'0, smul_eq_mul, div_eq_inv_mul] using h
    have hu_to0 : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [hu0] using (hu_deriv 0 (Set.left_mem_Icc.mpr (le_of_lt hL))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hφ'_to : Filter.Tendsto φ' (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ' 0)) :=
      hφ'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Filter.Tendsto (fun δ : ℝ => φ' δ * (u δ / δ) / (φ δ / δ) * u δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ' 0 * u' 0 / (Real.pi / L) * 0)) :=
      (((hφ'_to.mul hu_slope).div hφ_slope (div_ne_zero Real.pi_ne_zero hL0)).mul hu_to0)
    rw [mul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    field_simp [hδ0]
  have hbd_L : Filter.Tendsto (fun δ : ℝ => φ' (L - δ) / φ (L - δ) * u (L - δ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hneg : Filter.Tendsto (fun δ : ℝ => -δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact neg_lt_zero.mpr (Set.mem_Ioi.mp hδ)
    have hu_slope : Filter.Tendsto (fun δ : ℝ => u (L - δ) / (-δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (u' L)) := by
      have h := ((hu_deriv L (Set.right_mem_Icc.mpr (le_of_lt hL))).tendsto_slope_zero_left).comp hneg
      have hfun : (fun δ : ℝ => (-δ)⁻¹ • (u (L + -δ) - u L)) = fun δ => u (L - δ) / (-δ) := by
        ext δ
        simp [huL, sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul]
      exact hfun ▸ h
    have hφ_slope : Filter.Tendsto (fun δ : ℝ => φ (L - δ) / (-δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.pi / L))) := by
      have h := ((hφ_deriv L).tendsto_slope_zero_left).comp hneg
      have hφL : φ L = 0 := by
        simp only [φ]
        rw [show Real.pi * L / L = Real.pi by field_simp [hL0], Real.sin_pi]
      have hφ'L : φ' L = -(Real.pi / L) := by
        simp only [φ']
        rw [show Real.pi * L / L = Real.pi by field_simp [hL0], Real.cos_pi]
        ring
      have hfun : (fun δ : ℝ => (-δ)⁻¹ • (φ (L + -δ) - φ L)) = fun δ => φ (L - δ) / (-δ) := by
        ext δ
        simp [hφL, sub_eq_add_neg, smul_eq_mul, div_eq_inv_mul]
      rw [hφ'L] at h
      exact hfun ▸ h
    have hsub_toL : Filter.Tendsto (fun δ : ℝ => L - δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have h : Filter.Tendsto (fun δ : ℝ => L - δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L - 0)) :=
        (tendsto_const_nhds (x := L)).sub
          ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      simpa only [sub_zero] using h
    have hu_to0 : Filter.Tendsto (fun δ : ℝ => u (L - δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := (hu_deriv L (Set.right_mem_Icc.mpr (le_of_lt hL))).continuousAt.tendsto.comp hsub_toL
      rw [huL] at h
      exact h
    have hφ'_to : Filter.Tendsto (fun δ : ℝ => φ' (L - δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ' L)) :=
      hφ'_cont.continuousAt.tendsto.comp hsub_toL
    have hne : -(Real.pi / L) ≠ 0 := neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hL0)
    have hcomb : Filter.Tendsto
        (fun δ : ℝ => φ' (L - δ) * (u (L - δ) / (-δ)) / (φ (L - δ) / (-δ)) * u (L - δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ' L * u' L / (-(Real.pi / L)) * 0)) :=
      (((hφ'_to.mul hu_slope).div hφ_slope hne).mul hu_to0)
    rw [mul_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    field_simp [hδ0]
  -- Integral of diffFn on [δ, L - δ] tends to integral on [0, L]
  have hdiff_tendsto : Filter.Tendsto (fun δ : ℝ => ∫ x in δ..(L - δ), diffFn x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in (0 : ℝ)..L, diffFn x)) := by
    have hdiff_ion : MeasureTheory.IntegrableOn diffFn (Set.uIcc (0 : ℝ) L) MeasureTheory.volume := by
      rw [Set.uIcc_of_le (le_of_lt hL)]
      exact hdiff_cont.integrableOn_Icc
    have hprim_cont : ContinuousOn (fun y : ℝ => ∫ x in (0 : ℝ)..y, diffFn x) (Set.Icc (0 : ℝ) L) := by
      simpa [Set.uIcc_of_le (le_of_lt hL)] using
        intervalIntegral.continuousOn_primitive_interval hdiff_ion
    have h1 : Filter.Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..(L - δ), diffFn x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in (0 : ℝ)..L, diffFn x)) := by
      refine (hprim_cont L (Set.right_mem_Icc.mpr (le_of_lt hL))).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Filter.Tendsto (fun δ : ℝ => L - δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L - 0)) :=
          (tendsto_const_nhds (x := L)).sub
            ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        simpa only [sub_zero] using h
      · filter_upwards [Ioo_mem_nhdsGT hL] with δ hδ
        exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have h2 : Filter.Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..δ, diffFn x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hsub : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Icc (0 : ℝ) L)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT hL] with δ hδ
        exact ⟨le_of_lt hδ.1, le_of_lt hδ.2⟩
      have h := (hprim_cont 0 (Set.left_mem_Icc.mpr (le_of_lt hL))).tendsto.comp hsub
      rw [intervalIntegral.integral_same] at h
      exact h
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with δ hδ
    have hi1 : IntervalIntegrable diffFn MeasureTheory.volume 0 δ :=
      (hdiff_cont.mono (by rw [Set.uIcc_of_le (le_of_lt hδ.1)]; intro x hx; exact ⟨hx.1, by linarith [hx.2, hδ.2]⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable diffFn MeasureTheory.volume δ (L - δ) :=
      (hdiff_cont.mono (by rw [Set.uIcc_of_le (by linarith [hδ.2])]; intro x hx; exact ⟨by linarith [hx.1, hδ.1], by linarith [hx.2, hδ.1]⟩)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith
  have hrem_tendsto : Filter.Tendsto (fun δ : ℝ => ∫ x in δ..(L - δ), remFn x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in (0 : ℝ)..L, diffFn x)) := by
    have h := hdiff_tendsto.sub (hbd_L.sub hbd_zero)
    rw [sub_self, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with δ hδ
    linarith [hpicone_int δ hδ.1 hδ.2]
  have hdiff_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, diffFn x := by
    refine ge_of_tendsto hrem_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with δ hδ
    exact intervalIntegral.integral_nonneg (by linarith [hδ.2]) fun x _ => sq_nonneg _
  have hu2_int : IntervalIntegrable (fun x : ℝ => u x ^ 2) MeasureTheory.volume 0 L :=
    (hu_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hL)
  have hu'2_int : IntervalIntegrable (fun x : ℝ => u' x ^ 2) MeasureTheory.volume 0 L :=
    (hu'_cont.pow 2).intervalIntegrable_of_Icc (le_of_lt hL)
  have hdiff_split : ∫ x in (0 : ℝ)..L, diffFn x =
      (∫ x in (0 : ℝ)..L, u' x ^ 2) - (Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 := by
    simp only [diffFn]
    rw [intervalIntegral.integral_sub hu'2_int (hu2_int.const_mul _),
        intervalIntegral.integral_const_mul]
  have hineq : (Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 := by
    linarith
  refine ⟨hineq, ⟨?_, ?_⟩⟩
  · -- Forward direction: equality implies u(x) = c * sin(π x / L)
    intro heq
    have hdiff_zero : ∫ x in (0 : ℝ)..L, diffFn x = 0 := by linarith
    rw [hdiff_zero] at hrem_tendsto
    have hrem_zero_on : ∀ x ∈ Set.Ioo (0 : ℝ) L, u' x - φ' x / φ x * u x = 0 := by
      intro x hx
      let δ₀ : ℝ := min (x / 2) ((L - x) / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))
      have hδ₀_lt : δ₀ < L / 2 := by
        have h1 : δ₀ ≤ x / 2 := min_le_left _ _
        have h2 : δ₀ ≤ (L - x) / 2 := min_le_right _ _
        by_cases hcmp : x < L / 2
        · linarith
        · linarith
      have hx_in : x ∈ Set.Icc δ₀ (L - δ₀) :=
        ⟨by linarith [min_le_left (x / 2) ((L - x) / 2), hx.1],
         by linarith [min_le_right (x / 2) ((L - x) / 2), hx.2]⟩
      have hsub0 : Set.Icc δ₀ (L - δ₀) ⊆ Set.Ioo (0 : ℝ) L := fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hrem_cont0 : ContinuousOn remFn (Set.Icc δ₀ (L - δ₀)) := by
        refine ((hu'_cont.mono (hsub0.trans Set.Ioo_subset_Icc_self)).sub ?_).pow 2
        refine (hφ'_cont.continuousOn.div hφ_cont.continuousOn fun y hy =>
          ne_of_gt (hφ_pos y (hsub0 hy))).mul (hu_cont.mono (hsub0.trans Set.Ioo_subset_Icc_self))
      have hint0_le : ∫ y in δ₀..(L - δ₀), remFn y ≤ 0 := by
        refine ge_of_tendsto hrem_tendsto ?_
        filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
        have hsubδ : Set.Icc δ (L - δ) ⊆ Set.Ioo (0 : ℝ) L := fun y hy =>
          ⟨by linarith [hy.1, hδ.1], by linarith [hy.2, hδ.1]⟩
        have hrem_contδ : ContinuousOn remFn (Set.Icc δ (L - δ)) := by
          refine ((hu'_cont.mono (hsubδ.trans Set.Ioo_subset_Icc_self)).sub ?_).pow 2
          refine (hφ'_cont.continuousOn.div hφ_cont.continuousOn fun y hy =>
            ne_of_gt (hφ_pos y (hsubδ hy))).mul (hu_cont.mono (hsubδ.trans Set.Ioo_subset_Icc_self))
        have hi1 : IntervalIntegrable remFn MeasureTheory.volume δ δ₀ :=
          (hrem_contδ.mono (fun y hy => ⟨hy.1, by linarith [hy.2, hδ₀_lt, hδ.2]⟩)).intervalIntegrable_of_Icc
            (le_of_lt hδ.2)
        have hi2 : IntervalIntegrable remFn MeasureTheory.volume δ₀ (L - δ₀) :=
          hrem_cont0.intervalIntegrable_of_Icc (by linarith)
        have hi3 : IntervalIntegrable remFn MeasureTheory.volume (L - δ₀) (L - δ) :=
          (hrem_contδ.mono (fun y hy => ⟨by linarith [hy.1, hδ₀_lt, hδ.2], hy.2⟩)).intervalIntegrable_of_Icc
            (by linarith [hδ.2])
        have hnn1 : 0 ≤ ∫ y in δ..δ₀, remFn y :=
          intervalIntegral.integral_nonneg (le_of_lt hδ.2) fun y _ => sq_nonneg _
        have hnn3 : 0 ≤ ∫ y in (L - δ₀)..(L - δ), remFn y :=
          intervalIntegral.integral_nonneg (by linarith [hδ.2]) fun y _ => sq_nonneg _
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
        linarith
      have hsq0 : remFn x = 0 := by
        by_contra hne
        have hpos : 0 < remFn x := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hpos_int : 0 < ∫ y in δ₀..(L - δ₀), remFn y :=
          intervalIntegral.integral_pos (by linarith) hrem_cont0 (fun y _ => sq_nonneg _)
            ⟨x, hx_in, hpos⟩
        linarith
      exact sq_eq_zero_iff.mp hsq0
    -- Derivative of u / φ is 0 on (0, L)
    have hq_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) L, HasDerivAt (fun t : ℝ => u t / φ t) 0 x := by
      intro x hx
      have hφne : φ x ≠ 0 := ne_of_gt (hφ_pos x hx)
      have hd := (hu_deriv x (Set.Ioo_subset_Icc_self hx)).div (hφ_deriv x) hφne
      have hzero : (u' x * φ x - u x * φ' x) / φ x ^ 2 = 0 := by
        have h0 := hrem_zero_on x hx
        have hnum : u' x * φ x - u x * φ' x = 0 := by
          have : (u' x - φ' x / φ x * u x) * φ x = 0 := by rw [h0, zero_mul]
          field_simp [hφne] at this
          linarith
        rw [hnum, zero_div]
      exact hzero ▸ hd
    have hconst : ∀ x ∈ Set.Ioo (0 : ℝ) L, u x / φ x = u (L / 2) / φ (L / 2) := by
      intro x hx
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hq_deriv y (by
          rcases le_total (L / 2) x with hle | hle
          · rw [Set.uIcc_of_le hle] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
          · rw [Set.uIcc_of_ge hle] at hy; exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩))
        (intervalIntegrable_const (c := (0 : ℝ)))
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    refine ⟨u (L / 2) / φ (L / 2), fun x hx => ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · simp [hu0]
    · rcases eq_or_lt_of_le hx.2 with hxL | hx2
      · rw [hxL, huL, show Real.pi * L / L = Real.pi by field_simp [hL0], Real.sin_pi, mul_zero]
      · have hφne : φ x ≠ 0 := ne_of_gt (hφ_pos x ⟨hx1, hx2⟩)
        have h := hconst x ⟨hx1, hx2⟩
        exact (div_eq_iff hφne).mp h
  · -- Backward direction: u(x) = c * sin(π x / L) implies equality
    rintro ⟨c, hc⟩
    have hu'_eq : ∀ x ∈ Set.Ioo (0 : ℝ) L, u' x = c * φ' x := by
      intro x hx
      have hev : u =ᶠ[nhds x] fun t => c * φ t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hc t (Set.Ioo_subset_Icc_self ht)
      have hd1 := (hu_deriv x (Set.Ioo_subset_Icc_self hx)).congr_of_eventuallyEq hev.symm
      have hd2 := (hφ_deriv x).const_mul c
      exact hd1.unique hd2
    have hint_u2 : ∫ x in (0 : ℝ)..L, u x ^ 2 = c ^ 2 * (L / 2) := by
      have hcongr : ∫ x in (0 : ℝ)..L, u x ^ 2 = ∫ x in (0 : ℝ)..L, c ^ 2 * φ x ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (le_of_lt hL)] at hx
        rw [hc x hx]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_sq_period L hL]
    have hint_u'2 : ∫ x in (0 : ℝ)..L, u' x ^ 2 = c ^ 2 * (Real.pi / L) ^ 2 * (L / 2) := by
      have hcongr : ∫ x in (0 : ℝ)..L, u' x ^ 2 =
          ∫ x in (0 : ℝ)..L, c ^ 2 * (Real.pi / L) ^ 2 * Real.cos (Real.pi * x / L) ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        have hneL : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ L := by
          rw [MeasureTheory.ae_iff]
          simp [MeasureTheory.measure_singleton]
        filter_upwards [hneL] with x hxne hx
        rw [Set.uIoc_of_le (le_of_lt hL)] at hx
        have hxoo : x ∈ Set.Ioo (0 : ℝ) L := ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
        rw [hu'_eq x hxoo]
        simp only [φ']
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_sq_period L hL]
    rw [hint_u2, hint_u'2]
    ring

private lemma part2_global_nash (u u' : ℝ → ℝ)
    (hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u')
    (hu_top : Filter.Tendsto u Filter.atTop (nhds 0))
    (hu_bot : Filter.Tendsto u Filter.atBot (nhds 0))
    (hu_L1 : MeasureTheory.Integrable u)
    (hu_L2 : MeasureTheory.Integrable (fun x : ℝ => u x ^ 2))
    (hu'_L2 : MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2)) :
    (∫ x : ℝ, u x ^ 2) ^ 3 ≤ (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |u x|) ^ 4 := by
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x => (hu_deriv x).continuousAt
  have habs_prod_int : MeasureTheory.Integrable (fun x : ℝ => |u x * u' x|) := by
    refine (hu_L2.add hu'_L2).mono' ((hu_cont.mul hu'_cont).abs).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    nlinarith [sq_nonneg (|u x| - |u' x|), sq_abs (u x), sq_abs (u' x)]
  -- Pointwise L∞ bound: u(x)² ≤ ∫ |u * u'|
  have hlinf : ∀ x : ℝ, u x ^ 2 ≤ ∫ t : ℝ, |u t * u' t| := by
    intro x
    have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u s ^ 2) (2 * u t * u' t) t := by
      intro t
      have h1 := (hu_deriv t).pow 2
      have h2 : (2 : ℝ) * u t ^ (2 - 1) * u' t = 2 * u t * u' t := by ring
      exact h2 ▸ h1
    have hbound : ∀ R : ℝ, |x| < R →
        2 * u x ^ 2 - u (-R) ^ 2 - u R ^ 2 ≤ 2 * ∫ t in (-R)..R, |u t * u' t| := by
      intro R hR
      have hle1 : -R ≤ x := by linarith [(abs_lt.mp hR).1]
      have hle2 : x ≤ R := le_of_lt (abs_lt.mp hR).2
      have hc2 : Continuous (fun t : ℝ => 2 * u t * u' t) :=
        (continuous_const.mul hu_cont).mul hu'_cont
      have hca : Continuous (fun t : ℝ => 2 * |u t * u' t|) :=
        continuous_const.mul (hu_cont.mul hu'_cont).abs
      have hleft : u x ^ 2 - u (-R) ^ 2 ≤ ∫ t in (-R)..x, 2 * |u t * u' t| := by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
          (hc2.intervalIntegrable (-R) x)]
        refine intervalIntegral.integral_mono_on hle1 (hc2.intervalIntegrable (-R) x)
          (hca.intervalIntegrable (-R) x) fun t _ => ?_
        have h : 2 * u t * u' t = 2 * (u t * u' t) := by ring
        rw [h]
        linarith [le_abs_self (u t * u' t)]
      have hright : u x ^ 2 - u R ^ 2 ≤ ∫ t in x..R, 2 * |u t * u' t| := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
          (hc2.intervalIntegrable x R)
        have hneg : u x ^ 2 - u R ^ 2 = ∫ t in x..R, -(2 * u t * u' t) := by
          rw [intervalIntegral.integral_neg, hftc]
          ring
        rw [hneg]
        refine intervalIntegral.integral_mono_on hle2 (hc2.intervalIntegrable (μ := MeasureTheory.volume) x R).neg
          (hca.intervalIntegrable (μ := MeasureTheory.volume) x R) fun t _ => ?_
        have h : -(2 * u t * u' t) = 2 * -(u t * u' t) := by ring
        rw [h]
        linarith [neg_le_abs (u t * u' t)]
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hca.intervalIntegrable (μ := MeasureTheory.volume) (-R) x)
        (hca.intervalIntegrable (μ := MeasureTheory.volume) x R)
      simp_rw [intervalIntegral.integral_const_mul] at hleft hright hsum
      linarith
    have hlhs : Filter.Tendsto (fun R : ℝ => 2 * u x ^ 2 - u (-R) ^ 2 - u R ^ 2)
        Filter.atTop (nhds (2 * u x ^ 2)) := by
      have h1 : Filter.Tendsto (fun R : ℝ => u (-R) ^ 2) Filter.atTop (nhds 0) := by
        simpa using (hu_bot.comp Filter.tendsto_neg_atTop_atBot).pow 2
      have h2 : Filter.Tendsto (fun R : ℝ => u R ^ 2) Filter.atTop (nhds 0) := by
        simpa using hu_top.pow 2
      simpa using ((tendsto_const_nhds (x := 2 * u x ^ 2)).sub h1).sub h2
    have hrhs : Filter.Tendsto (fun R : ℝ => 2 * ∫ t in (-R)..R, |u t * u' t|)
        Filter.atTop (nhds (2 * ∫ t : ℝ, |u t * u' t|)) :=
      (MeasureTheory.intervalIntegral_tendsto_integral habs_prod_int
        Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_mul 2
    have h2le : 2 * u x ^ 2 ≤ 2 * ∫ t : ℝ, |u t * u' t| :=
      le_of_tendsto_of_tendsto hlhs hrhs
        (Filter.eventually_atTop.mpr ⟨|x| + 1, fun R hR => hbound R (by linarith)⟩)
    linarith
  -- Cauchy-Schwarz: (∫ |u * u'|)² ≤ (∫ u²) * (∫ (u')²)
  let A : ℝ := ∫ x : ℝ, u x ^ 2
  let B : ℝ := ∫ x : ℝ, |u x * u' x|
  let D : ℝ := ∫ x : ℝ, u' x ^ 2
  have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  have hB_nn : 0 ≤ B := MeasureTheory.integral_nonneg fun x => abs_nonneg _
  have hD_nn : 0 ≤ D := MeasureTheory.integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · change A ^ 3 ≤ D * (∫ x : ℝ, |u x|) ^ 4
    rw [hA0]
    norm_num
    exact mul_nonneg hD_nn (by positivity)
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hcs : B ^ 2 ≤ A * D := by
      let lam : ℝ := B / A
      have hquad_nn : 0 ≤ ∫ x : ℝ, (lam * |u x| - |u' x|) ^ 2 :=
        MeasureTheory.integral_nonneg fun x => sq_nonneg _
      have hexp : (fun x : ℝ => (lam * |u x| - |u' x|) ^ 2) =
          fun x : ℝ => (lam ^ 2 * u x ^ 2 - 2 * lam * |u x * u' x|) + u' x ^ 2 := by
        ext x
        rw [abs_mul]
        nlinarith [sq_abs (u x), sq_abs (u' x)]
      have hsub_int : MeasureTheory.Integrable
          (fun x : ℝ => lam ^ 2 * u x ^ 2 - 2 * lam * |u x * u' x|) :=
        (hu_L2.const_mul (lam ^ 2)).sub (habs_prod_int.const_mul (2 * lam))
      rw [hexp, MeasureTheory.integral_add hsub_int hu'_L2,
          MeasureTheory.integral_sub (hu_L2.const_mul (lam ^ 2)) (habs_prod_int.const_mul (2 * lam)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hquad_nn
      change 0 ≤ lam ^ 2 * A - 2 * lam * B + D at hquad_nn
      have hcalc : lam ^ 2 * A - 2 * lam * B + D = (A * D - B ^ 2) / A := by
        simp only [lam]
        field_simp [hA0]
        ring
      rw [hcalc, div_nonneg_iff] at hquad_nn
      rcases hquad_nn with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    -- A ≤ √B * ∫ |u|
    have hA_le : A ≤ Real.sqrt B * ∫ x : ℝ, |u x| := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono hu_L2 (hu_L1.abs.const_mul (Real.sqrt B)) fun x => ?_
      have hux : |u x| ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hlinf x)
      have hsq : u x ^ 2 = |u x| * |u x| := by rw [← sq, sq_abs]
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hux (abs_nonneg _)
    have hL1_nn : 0 ≤ ∫ x : ℝ, |u x| := MeasureTheory.integral_nonneg fun x => abs_nonneg _
    have hA2 : A ^ 2 ≤ B * (∫ x : ℝ, |u x|) ^ 2 := by
      have hsq := mul_self_le_mul_self hA_nn hA_le
      have hmul : (Real.sqrt B * ∫ x : ℝ, |u x|) * (Real.sqrt B * ∫ x : ℝ, |u x|) =
          B * (∫ x : ℝ, |u x|) ^ 2 := by
        calc (Real.sqrt B * ∫ x : ℝ, |u x|) * (Real.sqrt B * ∫ x : ℝ, |u x|)
            = (Real.sqrt B * Real.sqrt B) * (∫ x : ℝ, |u x|) ^ 2 := by ring
          _ = B * (∫ x : ℝ, |u x|) ^ 2 := by rw [Real.mul_self_sqrt hB_nn]
      nlinarith
    have hA4 : A ^ 4 ≤ A * D * (∫ x : ℝ, |u x|) ^ 4 := by
      have hsq := mul_self_le_mul_self (sq_nonneg A) hA2
      have h1 : A ^ 4 ≤ B ^ 2 * (∫ x : ℝ, |u x|) ^ 4 := by nlinarith
      have h2 : B ^ 2 * (∫ x : ℝ, |u x|) ^ 4 ≤ (A * D) * (∫ x : ℝ, |u x|) ^ 4 :=
        mul_le_mul_of_nonneg_right hcs (by positivity)
      linarith
    change A ^ 3 ≤ D * (∫ x : ℝ, |u x|) ^ 4
    nlinarith

private noncomputable def carlenLossDeriv (c R x₀ x : ℝ) : ℝ :=
  if |x - x₀| ≤ R then -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R) else 0

private lemma carlenLoss_deriv_and_cont (c R x₀ : ℝ) (hR : 0 < R) :
    (∀ x : ℝ, HasDerivAt (carlenLossExtremal c R x₀) (carlenLossDeriv c R x₀ x) x) ∧
    Continuous (carlenLossDeriv c R x₀) ∧
    carlenLossDeriv c R x₀ (x₀ - R) = 0 ∧
    carlenLossDeriv c R x₀ (x₀ + R) = 0 := by
  let u := carlenLossExtremal c R x₀
  let u' := carlenLossDeriv c R x₀
  let g : ℝ → ℝ := fun x => c * (1 + Real.cos (Real.pi * (x - x₀) / R))
  let g' : ℝ → ℝ := fun x => -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * (t - x₀) / R) (Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi).div_const R
    have h1 := ((hlin.cos).const_add 1).const_mul c
    have hval : c * (-Real.sin (Real.pi * (x - x₀) / R) * (Real.pi / R)) = g' x := by
      simp only [g']; ring
    exact hval ▸ h1
  have hg'_right : g' (x₀ + R) = 0 := by
    simp only [g', add_sub_cancel_left]
    rw [show Real.pi * R / R = Real.pi by field_simp [hR0], Real.sin_pi, mul_zero]
  have hg'_left : g' (x₀ - R) = 0 := by
    simp only [g', sub_sub_cancel_left]
    rw [show Real.pi * (-R) / R = -Real.pi by field_simp [hR0], Real.sin_neg, Real.sin_pi, neg_zero,
        mul_zero]
  have hu'_left : u' (x₀ - R) = 0 := by
    simp only [u', carlenLossDeriv, sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl, ↓reduceIte]
    rw [show Real.pi * (-R) / R = -Real.pi by field_simp [hR0], Real.sin_neg, Real.sin_pi, neg_zero,
        mul_zero]
  have hu'_right : u' (x₀ + R) = 0 := by
    simp only [u', carlenLossDeriv, add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
    rw [show Real.pi * R / R = Real.pi by field_simp [hR0], Real.sin_pi, mul_zero]
  have hu_right0 : u (x₀ + R) = 0 := by
    simp only [u, carlenLossExtremal, add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
    rw [show Real.pi * R / R = Real.pi by field_simp [hR0], Real.cos_pi]; ring
  have hu_left0 : u (x₀ - R) = 0 := by
    simp only [u, carlenLossExtremal, sub_sub_cancel_left, abs_neg, abs_of_pos hR, le_refl, ↓reduceIte]
    rw [show Real.pi * (-R) / R = -Real.pi by field_simp [hR0], Real.cos_neg, Real.cos_pi]; ring
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
    intro x
    by_cases hlt : |x - x₀| < R
    · have hev : u =ᶠ[nhds x] g := by
        have hopen : IsOpen {t : ℝ | |t - x₀| < R} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with t ht
        simp [u, carlenLossExtremal, g, le_of_lt ht]
      have hu'eq : u' x = g' x := by simp [u', carlenLossDeriv, g', le_of_lt hlt]
      rw [hu'eq]
      exact (hg_deriv x).congr_of_eventuallyEq hev
    · by_cases hgt : R < |x - x₀|
      · have hev : u =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | R < |t - x₀|} :=
            isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
          filter_upwards [hopen.mem_nhds hgt] with t ht
          simp [u, carlenLossExtremal, not_le.mpr ht]
        have hu'eq : u' x = 0 := by simp [u', carlenLossDeriv, not_le.mpr hgt]
        rw [hu'eq]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · have heq : |x - x₀| = R := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
        · have hx : x = x₀ + R := by linarith
          subst hx
          rw [hu'_right]
          have hleft : HasDerivWithinAt u 0 (Set.Iic (x₀ + R)) (x₀ + R) := by
            have hev : u =ᶠ[nhdsWithin (x₀ + R) (Set.Iic (x₀ + R))] g := by
              have hmem : Set.Ioo (x₀ - R) (x₀ + R + 1) ∈ nhds (x₀ + R) :=
                isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
              filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
              have ht2' : t ≤ x₀ + R := Set.mem_Iic.mp ht2
              have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith [ht1.1], by linarith⟩
              simp [u, carlenLossExtremal, g, habs]
            have h := (hg_deriv (x₀ + R)).hasDerivWithinAt (s := Set.Iic (x₀ + R))
            rw [hg'_right] at h
            exact h.congr_of_eventuallyEq hev (by simp [u, carlenLossExtremal, g, abs_of_pos hR])
          have hright : HasDerivWithinAt u 0 (Set.Ici (x₀ + R)) (x₀ + R) := by
            have hev : u =ᶠ[nhdsWithin (x₀ + R) (Set.Ici (x₀ + R))] fun _ => (0 : ℝ) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
              · exact hu_right0
              · have hnot : ¬ |t - x₀| ≤ R := by rw [not_le, abs_of_pos (by linarith)]; linarith
                simp [u, carlenLossExtremal, hnot]
            exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq hev hu_right0
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hx : x = x₀ - R := by linarith
          subst hx
          rw [hu'_left]
          have hright : HasDerivWithinAt u 0 (Set.Ici (x₀ - R)) (x₀ - R) := by
            have hev : u =ᶠ[nhdsWithin (x₀ - R) (Set.Ici (x₀ - R))] g := by
              have hmem : Set.Ioo (x₀ - R - 1) (x₀ + R) ∈ nhds (x₀ - R) :=
                isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
              filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
              have ht2' : x₀ - R ≤ t := Set.mem_Ici.mp ht2
              have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith, by linarith [ht1.2]⟩
              simp [u, carlenLossExtremal, g, habs]
            have h := (hg_deriv (x₀ - R)).hasDerivWithinAt (s := Set.Ici (x₀ - R))
            rw [hg'_left] at h
            exact h.congr_of_eventuallyEq hev
              (by simp [u, carlenLossExtremal, g, abs_neg, abs_of_pos hR])
          have hleft : HasDerivWithinAt u 0 (Set.Iic (x₀ - R)) (x₀ - R) := by
            have hev : u =ᶠ[nhdsWithin (x₀ - R) (Set.Iic (x₀ - R))] fun _ => (0 : ℝ) := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with rfl | hlt'
              · exact hu_left0
              · have hnot : ¬ |t - x₀| ≤ R := by rw [not_le, abs_of_neg (by linarith)]; linarith
                simp [u, carlenLossExtremal, hnot]
            exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq hev hu_left0
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
  have hu'_cont : Continuous u' := by
    have hg'_cont : Continuous g' :=
      continuous_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const R))
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hlt : |x - x₀| < R
    · have hev : u' =ᶠ[nhds x] g' := by
        have hopen : IsOpen {t : ℝ | |t - x₀| < R} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with t ht
        simp [u', carlenLossDeriv, g', le_of_lt ht]
      exact hg'_cont.continuousAt.congr hev.symm
    · by_cases hgt : R < |x - x₀|
      · have hev : u' =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | R < |t - x₀|} :=
            isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
          filter_upwards [hopen.mem_nhds hgt] with t ht
          simp [u', carlenLossDeriv, not_le.mpr ht]
        exact continuousAt_const.congr hev.symm
      · have heq : |x - x₀| = R := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
        · have hx : x = x₀ + R := by linarith
          subst hx
          have hleft : ContinuousWithinAt u' (Set.Iic (x₀ + R)) (x₀ + R) := by
            rw [ContinuousWithinAt, hu'_right]
            have h := (hg'_cont.continuousAt (x := x₀ + R)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Iic (x₀ + R)))
            rw [hg'_right] at h
            refine h.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
              (⟨by linarith, by linarith⟩ : x₀ + R ∈ Set.Ioo (x₀ - R) (x₀ + R + 1))),
              self_mem_nhdsWithin] with t ht1 ht2
            have ht2' : t ≤ x₀ + R := Set.mem_Iic.mp ht2
            have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith [ht1.1], by linarith⟩
            simp [u', carlenLossDeriv, g', habs]
          have hright : ContinuousWithinAt u' (Set.Ici (x₀ + R)) (x₀ + R) := by
            rw [ContinuousWithinAt, hu'_right]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
            · exact hu'_right.symm
            · have hnot : ¬ |t - x₀| ≤ R := by rw [not_le, abs_of_pos (by linarith)]; linarith
              simp [u', carlenLossDeriv, hnot]
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] at hunion
          exact hunion
        · have hx : x = x₀ - R := by linarith
          subst hx
          have hright : ContinuousWithinAt u' (Set.Ici (x₀ - R)) (x₀ - R) := by
            rw [ContinuousWithinAt, hu'_left]
            have h := (hg'_cont.continuousAt (x := x₀ - R)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ici (x₀ - R)))
            rw [hg'_left] at h
            refine h.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
              (⟨by linarith, by linarith⟩ : x₀ - R ∈ Set.Ioo (x₀ - R - 1) (x₀ + R))),
              self_mem_nhdsWithin] with t ht1 ht2
            have ht2' : x₀ - R ≤ t := Set.mem_Ici.mp ht2
            have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith, by linarith [ht1.2]⟩
            simp [u', carlenLossDeriv, g', habs]
          have hleft : ContinuousWithinAt u' (Set.Iic (x₀ - R)) (x₀ - R) := by
            rw [ContinuousWithinAt, hu'_left]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            rcases eq_or_lt_of_le (Set.mem_Iic.mp ht) with rfl | hlt'
            · exact hu'_left.symm
            · have hnot : ¬ |t - x₀| ≤ R := by rw [not_le, abs_of_neg (by linarith)]; linarith
              simp [u', carlenLossDeriv, hnot]
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, ContinuousWithinAt, nhdsWithin_univ] at hunion
          exact hunion
  exact ⟨hu_deriv, hu'_cont, hu'_left, hu'_right⟩

private lemma carlenLoss_not_diff_and_el (c R x₀ : ℝ) (hc : 0 < c) (hR : 0 < R) :
    ¬ DifferentiableAt ℝ (carlenLossDeriv c R x₀) (x₀ + R) ∧
    (∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R),
      HasDerivAt (carlenLossDeriv c R x₀)
        (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x) := by
  let u' := carlenLossDeriv c R x₀
  let g' : ℝ → ℝ := fun x => -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hg'_deriv : ∀ x : ℝ,
      HasDerivAt g' (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * (t - x₀) / R) (Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi).div_const R
    have h1 := (hlin.sin).const_mul (-c * (Real.pi / R))
    have hval : -c * (Real.pi / R) * (Real.cos (Real.pi * (x - x₀) / R) * (Real.pi / R)) =
        -c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R) := by ring
    exact hval ▸ h1
  have hg'_right : g' (x₀ + R) = 0 := by
    simp only [g', add_sub_cancel_left]
    rw [show Real.pi * R / R = Real.pi by field_simp [hR0], Real.sin_pi, mul_zero]
  have hu'_right : u' (x₀ + R) = 0 := by
    simp only [u', carlenLossDeriv, add_sub_cancel_left, abs_of_pos hR, le_refl, ↓reduceIte]
    rw [show Real.pi * R / R = Real.pi by field_simp [hR0], Real.sin_pi, mul_zero]
  constructor
  · intro hdiff
    have hd := hdiff.hasDerivAt
    have hd_right : HasDerivWithinAt u' 0 (Set.Ici (x₀ + R)) (x₀ + R) := by
      have hev : u' =ᶠ[nhdsWithin (x₀ + R) (Set.Ici (x₀ + R))] fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt'
        · exact hu'_right
        · have hnot : ¬ |t - x₀| ≤ R := by rw [not_le, abs_of_pos (by linarith)]; linarith
          simp [u', carlenLossDeriv, hnot]
      exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq hev hu'_right
    have hd_left : HasDerivWithinAt u' (c * (Real.pi / R) ^ 2)
        (Set.Iic (x₀ + R)) (x₀ + R) := by
      have hev : u' =ᶠ[nhdsWithin (x₀ + R) (Set.Iic (x₀ + R))] g' := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
          (⟨by linarith, by linarith⟩ : x₀ + R ∈ Set.Ioo (x₀ - R) (x₀ + R + 1))),
          self_mem_nhdsWithin] with t ht1 ht2
        have ht2' : t ≤ x₀ + R := Set.mem_Iic.mp ht2
        have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith [ht1.1], by linarith⟩
        simp [u', carlenLossDeriv, g', habs]
      have h := (hg'_deriv (x₀ + R)).hasDerivWithinAt (s := Set.Iic (x₀ + R))
      have hval : -c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x₀ + R - x₀) / R) =
          c * (Real.pi / R) ^ 2 := by
        rw [add_sub_cancel_left, show Real.pi * R / R = Real.pi by field_simp [hR0], Real.cos_pi]
        ring
      rw [hval] at h
      exact h.congr_of_eventuallyEq hev (by rw [hu'_right, hg'_right])
    have h1 : deriv u' (x₀ + R) = 0 :=
      ((hd.hasDerivWithinAt (s := Set.Ici (x₀ + R))).derivWithin
        (uniqueDiffOn_Ici (x₀ + R) (x₀ + R) Set.self_mem_Ici)).symm.trans
        (hd_right.derivWithin (uniqueDiffOn_Ici (x₀ + R) (x₀ + R) Set.self_mem_Ici))
    have h2 : deriv u' (x₀ + R) = c * (Real.pi / R) ^ 2 :=
      ((hd.hasDerivWithinAt (s := Set.Iic (x₀ + R))).derivWithin
        (uniqueDiffOn_Iic (x₀ + R) (x₀ + R) Set.self_mem_Iic)).symm.trans
        (hd_left.derivWithin (uniqueDiffOn_Iic (x₀ + R) (x₀ + R) Set.self_mem_Iic))
    have hpos : 0 < c * (Real.pi / R) ^ 2 :=
      mul_pos hc (sq_pos_of_pos (div_pos Real.pi_pos hR))
    linarith
  · intro x hx
    have hev : u' =ᶠ[nhds x] g' := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have habs : |t - x₀| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [u', carlenLossDeriv, g', habs]
    exact (hg'_deriv x).congr_of_eventuallyEq hev

private lemma integral_eq_interval_of_support_Icc (R x₀ : ℝ) (hR : 0 < R) (F : ℝ → ℝ)
    (hF : ∀ x : ℝ, ¬ |x - x₀| ≤ R → F x = 0) :
    ∫ x : ℝ, F x = ∫ x in (x₀ - R)..(x₀ + R), F x := by
  rw [intervalIntegral.integral_of_le (by linarith : x₀ - R ≤ x₀ + R),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ x₀ - R := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.measure_singleton]
  filter_upwards [hne] with x hxne
  by_cases hx : x ∈ Set.Ioc (x₀ - R) (x₀ + R)
  · simp [Set.indicator_of_mem hx]
  · simp only [Set.indicator_of_notMem hx]
    exact hF x (by
      rw [abs_le]
      intro h
      exact hx ⟨lt_of_le_of_ne (by linarith [h.1]) (Ne.symm hxne), by linarith [h.2]⟩)

private lemma carlenLoss_int_L1 (c R x₀ : ℝ) (hc : 0 < c) (hR : 0 < R) :
    ∫ x : ℝ, |carlenLossExtremal c R x₀ x| = 2 * c * R := by
  let g : ℝ → ℝ := fun x => c * (1 + Real.cos (Real.pi * (x - x₀) / R))
  have hR0 : R ≠ 0 := ne_of_gt hR
  have habs : (fun x : ℝ => |carlenLossExtremal c R x₀ x|) = carlenLossExtremal c R x₀ := by
    ext x
    apply abs_of_nonneg
    simp only [carlenLossExtremal]
    split_ifs
    · exact mul_nonneg (le_of_lt hc) (by linarith [Real.neg_one_le_cos (Real.pi * (x - x₀) / R)])
    · exact le_refl 0
  rw [habs, integral_eq_interval_of_support_Icc R x₀ hR _
      (fun x hx => by simp [carlenLossExtremal, hx])]
  have hcongr : ∫ x in (x₀ - R)..(x₀ + R), carlenLossExtremal c R x₀ x =
      ∫ x in (x₀ - R)..(x₀ + R), g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs' : |x - x₀| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [carlenLossExtremal, g, habs']
  rw [hcongr]
  have hd : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
      HasDerivAt (fun t : ℝ => c * (t + R / Real.pi * Real.sin (Real.pi * (t - x₀) / R))) (g x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * (t - x₀) / R) (Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi).div_const R
    have h1 := ((hasDerivAt_id x).add ((hlin.sin).const_mul (R / Real.pi))).const_mul c
    have hval : c * (1 + R / Real.pi * (Real.cos (Real.pi * (x - x₀) / R) * (Real.pi / R))) = g x := by
      simp only [g]; have hpi := Real.pi_ne_zero; field_simp [hpi, hR0]
    exact hval ▸ h1
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const R)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable _ _)]
  have hp1 : Real.pi * (x₀ + R - x₀) / R = Real.pi := by rw [add_sub_cancel_left]; field_simp [hR0]
  have hp2 : Real.pi * (x₀ - R - x₀) / R = -Real.pi := by rw [sub_sub_cancel_left]; field_simp [hR0]
  rw [hp1, hp2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  ring

private lemma carlenLoss_int_L2 (c R x₀ : ℝ) (hR : 0 < R) :
    ∫ x : ℝ, carlenLossExtremal c R x₀ x ^ 2 = 3 * c ^ 2 * R := by
  let g : ℝ → ℝ := fun x => c * (1 + Real.cos (Real.pi * (x - x₀) / R))
  have hR0 : R ≠ 0 := ne_of_gt hR
  rw [integral_eq_interval_of_support_Icc R x₀ hR _
      (fun x hx => by simp [carlenLossExtremal, hx])]
  have hcongr : ∫ x in (x₀ - R)..(x₀ + R), carlenLossExtremal c R x₀ x ^ 2 =
      ∫ x in (x₀ - R)..(x₀ + R), g x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs' : |x - x₀| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [carlenLossExtremal, g, habs']
  rw [hcongr]
  have hd : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
      HasDerivAt (fun t : ℝ => c ^ 2 * (3 / 2 * t +
        2 * R / Real.pi * Real.sin (Real.pi * (t - x₀) / R) +
        R / (4 * Real.pi) * Real.sin (2 * Real.pi * (t - x₀) / R))) (g x ^ 2) x := by
    intro x _
    have hlin1 : HasDerivAt (fun t : ℝ => Real.pi * (t - x₀) / R) (Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul Real.pi).div_const R
    have hlin2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (t - x₀) / R) (2 * Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul (2 * Real.pi)).div_const R
    have h1 : HasDerivAt (fun t : ℝ => 3 / 2 * t) (3 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
    have h2 := (hlin1.sin).const_mul (2 * R / Real.pi)
    have h3 := (hlin2.sin).const_mul (R / (4 * Real.pi))
    have htot := ((h1.add h2).add h3).const_mul (c ^ 2)
    have hval : c ^ 2 * (3 / 2 +
        2 * R / Real.pi * (Real.cos (Real.pi * (x - x₀) / R) * (Real.pi / R)) +
        R / (4 * Real.pi) * (Real.cos (2 * Real.pi * (x - x₀) / R) * (2 * Real.pi / R))) =
        g x ^ 2 := by
      simp only [g]
      have harg : 2 * Real.pi * (x - x₀) / R = 2 * (Real.pi * (x - x₀) / R) := by ring
      rw [harg, Real.cos_two_mul]
      have hpi := Real.pi_ne_zero
      field_simp [hpi, hR0]
      ring
    exact hval ▸ htot
  have hg2_cont : Continuous (fun x => g x ^ 2) :=
    (continuous_const.mul (continuous_const.add
      (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const R)))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg2_cont.intervalIntegrable _ _)]
  have hp1 : Real.pi * (x₀ + R - x₀) / R = Real.pi := by rw [add_sub_cancel_left]; field_simp [hR0]
  have hp2 : Real.pi * (x₀ - R - x₀) / R = -Real.pi := by rw [sub_sub_cancel_left]; field_simp [hR0]
  have hp3 : 2 * Real.pi * (x₀ + R - x₀) / R = 2 * Real.pi := by rw [add_sub_cancel_left]; field_simp [hR0]
  have hp4 : 2 * Real.pi * (x₀ - R - x₀) / R = -(2 * Real.pi) := by rw [sub_sub_cancel_left]; field_simp [hR0]
  simp only [hp1, hp2, hp3, hp4, Real.sin_pi, Real.sin_neg, Real.sin_two_pi]
  ring

private lemma carlenLoss_int_deriv_L2 (c R x₀ : ℝ) (hR : 0 < R) :
    ∫ x : ℝ, carlenLossDeriv c R x₀ x ^ 2 = c ^ 2 * Real.pi ^ 2 / R := by
  let g' : ℝ → ℝ := fun x => -c * (Real.pi / R) * Real.sin (Real.pi * (x - x₀) / R)
  have hR0 : R ≠ 0 := ne_of_gt hR
  rw [integral_eq_interval_of_support_Icc R x₀ hR _
      (fun x hx => by simp [carlenLossDeriv, hx])]
  have hcongr : ∫ x in (x₀ - R)..(x₀ + R), carlenLossDeriv c R x₀ x ^ 2 =
      ∫ x in (x₀ - R)..(x₀ + R), g' x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs' : |x - x₀| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [carlenLossDeriv, g', habs']
  rw [hcongr]
  have hd : ∀ x ∈ Set.uIcc (x₀ - R) (x₀ + R),
      HasDerivAt (fun t : ℝ => c ^ 2 * (Real.pi / R) ^ 2 *
        (t / 2 - R / (4 * Real.pi) * Real.sin (2 * Real.pi * (t - x₀) / R))) (g' x ^ 2) x := by
    intro x _
    have hlin2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (t - x₀) / R) (2 * Real.pi / R) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul (2 * Real.pi)).div_const R
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x := (hasDerivAt_id x).div_const 2
    have h2 := (hlin2.sin).const_mul (R / (4 * Real.pi))
    have htot := (h1.sub h2).const_mul (c ^ 2 * (Real.pi / R) ^ 2)
    have hval : c ^ 2 * (Real.pi / R) ^ 2 *
        (1 / 2 - R / (4 * Real.pi) * (Real.cos (2 * Real.pi * (x - x₀) / R) * (2 * Real.pi / R))) =
        g' x ^ 2 := by
      simp only [g']
      have harg : 2 * Real.pi * (x - x₀) / R = 2 * (Real.pi * (x - x₀) / R) := by ring
      rw [harg, Real.cos_two_mul']
      have hpi := Real.pi_ne_zero
      have hsin2 : Real.sin (Real.pi * (x - x₀) / R) ^ 2 =
          1 - Real.cos (Real.pi * (x - x₀) / R) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - x₀) / R)]
      field_simp [hpi, hR0]
      rw [hsin2]
      ring
    exact hval ▸ htot
  have hg'2_cont : Continuous (fun x => g' x ^ 2) :=
    (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const R))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg'2_cont.intervalIntegrable _ _)]
  have hp3 : 2 * Real.pi * (x₀ + R - x₀) / R = 2 * Real.pi := by rw [add_sub_cancel_left]; field_simp [hR0]
  have hp4 : 2 * Real.pi * (x₀ - R - x₀) / R = -(2 * Real.pi) := by rw [sub_sub_cancel_left]; field_simp [hR0]
  rw [hp3, hp4, Real.sin_neg, Real.sin_two_pi]
  field_simp [hR0]
  ring

private lemma part3_carlen_loss_extremal (c R x₀ : ℝ) (hc : 0 < c) (hR : 0 < R) :
    ∃ u' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt (carlenLossExtremal c R x₀) (u' x) x) ∧
      Continuous u' ∧
      u' (x₀ - R) = 0 ∧
      u' (x₀ + R) = 0 ∧
      ¬ DifferentiableAt ℝ u' (x₀ + R) ∧
      (∀ x ∈ Set.Ioo (x₀ - R) (x₀ + R),
        HasDerivAt u' (-c * (Real.pi / R) ^ 2 * Real.cos (Real.pi * (x - x₀) / R)) x) ∧
      MeasureTheory.Integrable (carlenLossExtremal c R x₀) ∧
      MeasureTheory.Integrable (fun x : ℝ => carlenLossExtremal c R x₀ x ^ 2) ∧
      MeasureTheory.Integrable (fun x : ℝ => u' x ^ 2) ∧
      (∫ x : ℝ, carlenLossExtremal c R x₀ x ^ 2) ^ 3 =
        (27 / (16 * Real.pi ^ 2)) *
          (∫ x : ℝ, u' x ^ 2) * (∫ x : ℝ, |carlenLossExtremal c R x₀ x|) ^ 4 := by
  obtain ⟨hu_deriv, hu'_cont, hu'_left, hu'_right⟩ := carlenLoss_deriv_and_cont c R x₀ hR
  obtain ⟨hnot_diff, hu'_deriv⟩ := carlenLoss_not_diff_and_el c R x₀ hc hR
  have hu_cont : Continuous (carlenLossExtremal c R x₀) :=
    continuous_iff_continuousAt.mpr fun x => (hu_deriv x).continuousAt
  have hcs_u : HasCompactSupport (carlenLossExtremal c R x₀) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - R) (b := x₀ + R))
      fun x hx => ?_
    by_contra hnot
    apply hx
    have hgt : ¬ |x - x₀| ≤ R := by
      rw [abs_le]
      intro h
      exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [carlenLossExtremal, hgt]
  have hcs_u'2 : HasCompactSupport (fun x : ℝ => carlenLossDeriv c R x₀ x ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - R) (b := x₀ + R))
      fun x hx => ?_
    by_contra hnot
    apply hx
    have hgt : ¬ |x - x₀| ≤ R := by
      rw [abs_le]
      intro h
      exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [carlenLossDeriv, hgt]
  have hu_int : MeasureTheory.Integrable (carlenLossExtremal c R x₀) :=
    hu_cont.integrable_of_hasCompactSupport hcs_u
  have hcs_u2 : HasCompactSupport (fun x : ℝ => carlenLossExtremal c R x₀ x ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - R) (b := x₀ + R))
      fun x hx => ?_
    by_contra hnot
    apply hx
    have hgt : ¬ |x - x₀| ≤ R := by
      rw [abs_le]
      intro h
      exact hnot ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [carlenLossExtremal, hgt]
  have hu2_int : MeasureTheory.Integrable (fun x : ℝ => carlenLossExtremal c R x₀ x ^ 2) :=
    (hu_cont.pow 2).integrable_of_hasCompactSupport hcs_u2
  have hu'2_int : MeasureTheory.Integrable (fun x : ℝ => carlenLossDeriv c R x₀ x ^ 2) :=
    (hu'_cont.pow 2).integrable_of_hasCompactSupport hcs_u'2
  refine ⟨carlenLossDeriv c R x₀, hu_deriv, hu'_cont, hu'_left, hu'_right, hnot_diff, hu'_deriv,
    hu_int, hu2_int, hu'2_int, ?_⟩
  rw [carlenLoss_int_L2 c R x₀ hR, carlenLoss_int_deriv_L2 c R x₀ hR, carlenLoss_int_L1 c R x₀ hc hR]
  have hpi := Real.pi_ne_zero
  have hR0 := ne_of_gt hR
  field_simp [hpi, hR0]
  ring

end OMA.S_mo_307009

theorem OMA.solution : type_of% @OMA.S_mo_307009.main :=
  ⟨OMA.S_mo_307009.part1_poincare_wirtinger,
   OMA.S_mo_307009.part2_global_nash,
   OMA.S_mo_307009.part3_carlen_loss_extremal⟩
