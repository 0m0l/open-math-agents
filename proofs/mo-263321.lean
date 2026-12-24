import OMAStatements.S_mo_263321
open OMA.S_mo_263321
open MeasureTheory FourierTransform Filter Set
open scoped ENNReal ComplexConjugate Topology
noncomputable section
-- Decompose the inverse transform of a strictly positive spectrum into real signals.
-- If both had bounded positive spectra, so would their complex linear combination.
lemma example_signal : ∃ f : Signal, (∀ᵐ t ∂(volume : Measure ℝ), (f t).im = 0) ∧
    ∀ R : ℝ, ¬ (∀ᵐ x ∂(volume : Measure ℝ), R < x → (𝓕 f : Signal) x = 0) := by
  let a : ℝ → ℝ := fun x => Real.sqrt (Real.exp (-(1 : ℝ) * x ^ 2))
  have ha : MemLp a 2 volume := by
    apply (memLp_two_iff_integrable_sq (by unfold a; fun_prop)).2
    simpa only [a, Real.sq_sqrt (Real.exp_pos _).le] using
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num))
  have hb : MemLp (fun x => (a x : ℂ)) 2 volume := ha.ofReal
  let b : Signal := hb.toLp _
  let g : Signal := 𝓕⁻ b
  have hu : MemLp (fun x => ((g x).re : ℂ)) 2 volume := (Lp.memLp g).re.ofReal
  have hv : MemLp (fun x => ((g x).im : ℂ)) 2 volume := (Lp.memLp g).im.ofReal
  let u : Signal := hu.toLp _
  let v : Signal := hv.toLp _
  have eu : ∀ᵐ x ∂(volume : Measure ℝ), u x = ((g x).re : ℂ) := hu.coeFn_toLp
  have ev : ∀ᵐ x ∂(volume : Measure ℝ), v x = ((g x).im : ℂ) := hv.coeFn_toLp
  have eq : u + Complex.I • v = g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v, eu, ev]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄, mul_comm Complex.I,
      Complex.re_add_im]
  have eb : 𝓕 u + Complex.I • 𝓕 v = b := by
    rw [← fourier_smul, ← FourierTransform.fourier_add, eq]
    exact fourier_fourierInv_eq b
  by_contra hn
  have bound (f : Signal) (hf : ∀ᵐ t ∂(volume : Measure ℝ), (f t).im = 0) :
      ∃ R : ℝ, ∀ᵐ x ∂(volume : Measure ℝ), R < x → (𝓕 f : Signal) x = 0 := by
    by_contra h
    exact hn ⟨f, hf, fun R hR => h ⟨R, hR⟩⟩
  obtain ⟨R, hR⟩ := bound u (eu.mono fun x hx => by rw [hx, Complex.ofReal_im])
  obtain ⟨S, hS⟩ := bound v (ev.mono fun x hx => by rw [hx, Complex.ofReal_im])
  have h : ∀ᵐ x ∂(volume : Measure ℝ), ¬ max R S < x := by
    have e : ∀ᵐ x ∂(volume : Measure ℝ), (𝓕 u + Complex.I • 𝓕 v : Signal) x = (a x : ℂ) := by
      rw [eb]
      exact hb.coeFn_toLp
    filter_upwards [e, Lp.coeFn_add (𝓕 u) (Complex.I • 𝓕 v),
      Lp.coeFn_smul Complex.I (𝓕 v), hR, hS] with x he h₁ h₂ hr hs
    intro hx
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, hr (max_lt_iff.mp hx).1,
      hs (max_lt_iff.mp hx).2, smul_zero, add_zero] at he
    have hp : 0 < a x := Real.sqrt_pos.2 (Real.exp_pos _)
    exact hp.ne' (Complex.ofReal_eq_zero.mp he.symm)
  have hzero : volume (Set.Ioi (max R S)) = 0 := by
    simpa only [not_not, Set.Ioi] using ae_iff.mp h
  simp [Real.volume_Ioi] at hzero

lemma energy (g : ℝ → ℂ) :
    (∫⁻ x, ‖g x‖ₑ ^ 2) = eLpNorm g 2 volume ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g)
    (p := 2) (by norm_num)).symm

lemma squareEnergy (g : Signal) :
    (∫⁻ x, ‖g x‖ₑ ^ 2) = ‖g‖ₑ ^ 2 := by rw [energy, Lp.enorm_def]

-- Change variables first by translating time at fixed lag, then translating lag.
lemma shearEnergy (a : ℝ → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ t : ℝ, ∫⁻ s : ℝ, a (t + s / 2) * a (t - s / 2)) = (∫⁻ x, a x) ^ 2 := by
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ x : ℝ, a (x + s) * a x := by
      apply lintegral_congr
      intro s
      rw [← lintegral_sub_right_eq_self (fun x => a (x + s) * a x) (s / 2)]
      apply lintegral_congr
      intro t
      rw [show t - s / 2 + s = t + s / 2 by ring]
    _ = _ := by
      rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
      rw [sq, ← lintegral_const_mul _ ha]
      apply lintegral_congr
      intro x
      rw [lintegral_mul_const _ (show Measurable (fun s : ℝ => a (x + s)) by fun_prop),
        lintegral_add_left_eq_self a]

lemma lagMeas (z : Signal) :
    Measurable (Function.uncurry (fun t s => ‖lagProduct z t s‖ₑ ^ 2)) := by
  have hz := (Lp.stronglyMeasurable z).measurable
  simp only [lagProduct, enorm_mul, RCLike.enorm_conj]
  fun_prop

lemma lagEnergy (z : Signal) :
    (∫⁻ t : ℝ, ∫⁻ s : ℝ, ‖lagProduct z t s‖ₑ ^ 2) = (‖z‖ₑ ^ 2) ^ 2 := by
  rw [← squareEnergy]
  simp only [lagProduct, enorm_mul, RCLike.enorm_conj, mul_pow]
  exact shearEnergy (fun x => ‖z x‖ₑ ^ 2) (by
    have hz := (Lp.stronglyMeasurable z).measurable
    fun_prop)

lemma lagMem (z : Signal) : ∀ᵐ t : ℝ, MemLp (lagProduct z t) 2 volume := by
  have h := ae_lt_top (μ := volume) ((lagMeas z).lintegral_prod_right (ν := volume))
    (by rw [lagEnergy]; finiteness)
  filter_upwards [h] with t ht
  refine ⟨?_, ?_⟩
  · have hz := (Lp.stronglyMeasurable z).measurable
    apply Measurable.aestronglyMeasurable
    exact (hz.comp (show Measurable (fun s : ℝ => t + s / 2) by fun_prop)).mul
      (Complex.continuous_conj.measurable.comp (hz.comp
        (show Measurable (fun s : ℝ => t - s / 2) by fun_prop)))
  · rw [energy] at ht
    by_contra! he
    rw [top_unique he] at ht
    simp at ht

lemma sliceEnergy (z : Signal) :
    ∀ᵐ t : ℝ, (∫⁻ x, ‖wigner z t x‖ₑ ^ 2) = ∫⁻ s, ‖lagProduct z t s‖ₑ ^ 2 := by
  filter_upwards [lagMem z] with t ht
  rw [squareEnergy, energy, wigner, dif_pos ht, ← Lp.enorm_toLp ht]
  simp only [← ofReal_norm, Lp.norm_fourier_eq]

lemma phaseTwo (z : Signal) :
    phaseNorm z 2 = ((‖z‖ₑ ^ 2) ^ 2) ^ (1 / (2 : ℝ)) := by
  unfold phaseNorm
  rw [lintegral_congr_ae (sliceEnergy z), lagEnergy]
  norm_num

lemma phaseZero (p : ℕ) (hp : 0 < p) : phaseNorm 0 p = 0 := by
  have hz := (lintegral_eq_zero_iff ((lagMeas 0).lintegral_prod_right
    (ν := volume)) (μ := volume)).mp (by rw [lagEnergy]; simp)
  have h : ∀ᵐ t : ℝ, (∫⁻ x, ‖wigner 0 t x‖ₑ ^ p) = 0 := by
    filter_upwards [hz, sliceEnergy 0] with t ht he
    rw [squareEnergy, ht, Pi.zero_apply] at he
    have hw : wigner 0 t = 0 := by simpa using he
    rw [hw]
    apply (lintegral_eq_zero_iff (by
      have hm := (Lp.stronglyMeasurable (0 : Signal)).measurable
      fun_prop)).2
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
    simp [hp.ne']
  unfold phaseNorm
  rw [lintegral_congr_ae h, lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]

lemma errorSpectrum (f : Signal) (w : ℝ) :
    (𝓕 (fourierError f w) : Signal) =ᵐ[volume]
      {x : ℝ | w < |x|}.indicator (⇑(𝓕 f : Signal)) := by
  rw [fourierError, fourier_fourierInv_eq]
  exact MemLp.coeFn_toLp _

lemma analyticSpectrum (g : Signal) :
    ∀ᵐ x : ℝ, (𝓕 (analyticPart g) : Signal) x =
      2 * (Ioi (0 : ℝ)).indicator (⇑(𝓕 g : Signal)) x := by
  rw [analyticPart, fourier_smul, fourier_fourierInv_eq]
  have h := (Lp.memLp (𝓕 g : Signal)).indicator (measurableSet_Ioi (a := (0 : ℝ)))
  filter_upwards [Lp.coeFn_smul (2 : ℂ) (h.toLp _), h.coeFn_toLp] with x hx he
  rw [hx, Pi.smul_apply, he, smul_eq_mul]

lemma cutoff (f : Signal) {w : ℝ} (hw : 0 ≤ w) :
    analyticPart (fourierError f w) = 0 ↔
      ∀ᵐ x : ℝ, w < x → (𝓕 f : Signal) x = 0 := by
  have iffZero (g : Signal) : g = 0 ↔ (𝓕 g : Signal) = 0 := by
    simpa only [norm_eq_zero] using (show ‖g‖ = 0 ↔ ‖(𝓕 g : Signal)‖ = 0 by rw [Lp.norm_fourier_eq])
  rw [iffZero, Lp.eq_zero_iff_ae_eq_zero]
  constructor
  · intro h
    filter_upwards [h, analyticSpectrum (fourierError f w), errorSpectrum f w]
      with x hx hz he
    intro hlt
    have hx' := hw.trans_lt hlt
    rw [hz, indicator_of_mem (mem_Ioi.mpr hx'), he,
      indicator_of_mem (show x ∈ {x : ℝ | w < |x|} by
        simpa [abs_of_pos hx'] using hlt), Pi.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
  · intro h
    filter_upwards [h, analyticSpectrum (fourierError f w), errorSpectrum f w]
      with x hx hz he
    rw [hz, Pi.zero_apply]
    by_cases hpos : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hpos), he]
      by_cases hxw : w < x
      · simp [indicator, abs_of_pos hpos, hx hxw]
      · simp [indicator, abs_of_pos hpos, hxw]
    · simp [indicator, hpos]

lemma criterion (f : Signal) : RatioLimit f ↔ UnboundedSpectrum f := by
  constructor
  · rintro ⟨p, q, _, hq, hd, _⟩ R hR
    obtain ⟨w, ⟨_, _, hn⟩, hw, hwR⟩ :=
      (hd.and ((eventually_ge_atTop 0).and (eventually_ge_atTop R))).exists
    have h := (cutoff f hw).2 (hR.mono fun x hx hlt => hx (hwR.trans_lt hlt))
    exact hn (by rw [wvNorm, h, phaseZero q hq])
  · intro h
    have good : ∀ᶠ w in atTop, wvNorm f w 2 < ∞ ∧ wvNorm f w 2 ≠ 0 := by
      filter_upwards [eventually_ge_atTop 0] with w hw
      have hn := mt (cutoff f hw).mp (h w)
      have hp : 0 < ‖analyticPart (fourierError f w)‖ₑ := by
        exact pos_iff_ne_zero.mpr (mt enorm_eq_zero.mp hn)
      rw [wvNorm, phaseTwo]
      exact ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness),
        (ENNReal.rpow_pos_of_nonneg (by positivity) (by norm_num)).ne'⟩
    refine ⟨2, 2, by decide, by decide, good.mono fun _ hw => ⟨hw.1, hw⟩, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [good] with w hw
    exact (div_self (ENNReal.toReal_pos hw.2 hw.1.ne).ne').symm

lemma reconstruction (f : Signal) : Tendsto (fourierError f) atTop (𝓝 0) := by
  let a := (𝓕 f : Signal)
  let F := fun w x : ℝ => ‖{y : ℝ | w < |y|}.indicator (⇑a) x‖ₑ ^ 2
  have h : Tendsto (fun w => ∫⁻ x, F w x) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure ℝ))]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖a x‖ₑ ^ 2)
    · refine Eventually.of_forall fun w => ?_
      have hm := (Lp.stronglyMeasurable a).measurable.indicator
        (show MeasurableSet {y : ℝ | w < |y|} from measurableSet_lt measurable_const
          measurable_id.abs)
      exact hm.enorm.pow_const _
    · refine Eventually.of_forall fun w => Eventually.of_forall fun x => ?_
      by_cases hx : w < |x| <;> simp [F, indicator, hx]
    · rw [squareEnergy]; finiteness
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |x|] with w hw
      simp [F, indicator, not_lt.mpr hw]
  have he (w : ℝ) : (∫⁻ x, F w x) = ‖fourierError f w‖ₑ ^ 2 := by
    unfold F
    rw [energy, ← eLpNorm_congr_ae (errorSpectrum f w), ← Lp.enorm_def,
      ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]
  simp_rw [he] at h
  have hc := (ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).continuousAt.tendsto.comp h
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  simpa only [Function.comp_def, ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0),
    ENNReal.zero_rpow_of_pos (by positivity : 0 < ((2 : ℕ) : ℝ)⁻¹)] using hc

theorem OMA.solution : type_of% @OMA.S_mo_263321.main := by
  refine ⟨fun f _ => ⟨criterion f, reconstruction f⟩, ?_, ?_⟩
  · obtain ⟨f, hr, hu⟩ := example_signal
    exact ⟨f, hr, (criterion f).2 hu⟩
  · refine ⟨0, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
      simp
    · intro h
      apply (criterion 0).1 h 0
      rw [FourierTransform.fourier_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht
      exact fun _ => ht
