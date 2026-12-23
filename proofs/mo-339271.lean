import OMAStatements.S_mo_339271

open MeasureTheory ProbabilityTheory Filter Set Polynomial OMA.S_mo_339271
open scoped unitInterval Topology BigOperators NNReal

noncomputable section

private theorem summand_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (i : Fin k) {X : Fin k → Ω → ℝ}
    (hind : iIndepFun X P) (hiid : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : P ((fun ω => ∑ j, X j ω) ⁻¹' Iio 0) = 0) :
    ∀ᵐ ω ∂P, 0 ≤ X i ω := by
  rw [ae_iff]
  simp only [not_le]
  change P (X i ⁻¹' Iio 0) = 0
  have hsub : (⋂ j ∈ (Finset.univ : Finset (Fin k)), X j ⁻¹' Iio 0) ⊆
      (fun ω => ∑ j, X j ω) ⁻¹' Iio 0 := by
    intro ω hω
    have hneg (j) : X j ω < 0 := (mem_iInter.mp (mem_iInter.mp hω j)) (Finset.mem_univ j)
    exact Finset.sum_neg (fun j _ => hneg j) ⟨i, Finset.mem_univ _⟩
  have hzero := measure_mono_null hsub hsum
  rw [hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Iio)] at hzero
  rw [Finset.prod_congr rfl (fun j _ => (hiid j).measure_mem_eq measurableSet_Iio),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hzero
  by_contra hne
  exact (pow_ne_zero _ hne) hzero

private def toUnit (x : ℝ) : I := Set.projIcc 0 1 zero_le_one (Real.exp (-x))

private theorem continuous_toUnit : Continuous toUnit :=
  continuous_projIcc.comp (Real.continuous_exp.comp continuous_neg)

private theorem coe_toUnit {x : ℝ} (hx : 0 ≤ x) : (toUnit x : ℝ) = Real.exp (-x) := by
  unfold toUnit
  rw [Set.projIcc_of_mem _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩]

private theorem rootMoment_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℝ) (v : ℝ≥0) {k : ℕ} (hk : k ≠ 0) (X : Fin k → Ω → ℝ) (i : Fin k)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hiid : ∀ j, IdentDistrib (X j) (X i) P P)
    (hsum : IdentDistrib (fun ω => ∑ j, X j ω) Real.exp P (gaussianReal m v))
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ X i ω) (n : ℕ) :
    rootMoment m v k n = ∫ ω, (toUnit (X i ω) : ℝ) ^ n ∂P := by
  have hfun : (∑ j, X j) = fun ω => ∑ j, X j ω := by
    ext ω
    simp only [Finset.sum_apply]
  have hpower : mgf (fun ω => ∑ j, X j ω) P (-(n : ℝ)) = (mgf (X i) P (-(n : ℝ))) ^ k := by
    simpa only [hfun, Finset.card_univ, Fintype.card_fin] using
      (mgf_sum_of_identDistrib (s := Finset.univ) (j := i) hX hind
        (fun j _ l _ => (hiid j).trans (hiid l).symm) (Finset.mem_univ i) (-(n : ℝ)))
  have hid := mgf_congr_of_identDistrib _ _ hsum (-(n : ℝ))
  unfold rootMoment
  change (mgf Real.exp (gaussianReal m v) (-(n : ℝ))) ^ _ = _
  rw [← hid, hpower, one_div, Real.pow_rpow_inv_natCast mgf_nonneg hk]
  apply integral_congr_ae
  filter_upwards [hnonneg] with ω hω
  rw [coe_toUnit hω, ← Real.exp_nat_mul]
  congr 1
  ring

private theorem momentSum_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → I} (hY : Measurable Y) (p : ℝ[X]) :
    momentSum (fun n => ∫ ω, (Y ω : ℝ) ^ n ∂P) p = ∫ ω, p.eval (Y ω : ℝ) ∂P := by
  classical
  simp only [momentSum, Polynomial.eval_eq_sum, Polynomial.sum]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro j hj
    have hmeas : Measurable (fun ω => p.coeff j * (Y ω : ℝ) ^ j) :=
      measurable_const.mul ((measurable_subtype_coe.comp hY).pow_const j)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ‖p.coeff j‖ (Eventually.of_forall fun ω => ?_)
    have hnorm : ‖(Y ω : ℝ)‖ = (Y ω : ℝ) := Real.norm_of_nonneg (Y ω).2.1
    rw [norm_mul, norm_pow, hnorm]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (Y ω).2.1 (Y ω).2.2)

private theorem cutoff_nonneg (x : ℝ) (j : ℕ) (y : I) : 0 ≤ cutoff x j y := by
  exact le_max_left _ _

private theorem cutoff_le_one (x : ℝ) (j : ℕ) (y : I) : cutoff x j y ≤ 1 := by
  change max 0 (1 - (j : ℝ) * max 0 _) ≤ 1
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))

private theorem bernstein_cutoff_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → I} (hY : Measurable Y) (x : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => ∑ i : Fin (n + 1), cutoff x j (bernstein.z i) *
      momentSum (fun d => ∫ ω, (Y ω : ℝ) ^ d ∂P) (bernsteinPolynomial ℝ n (i : ℕ)))
      atTop (𝓝 (∫ ω, cutoff x j (Y ω) ∂P)) := by
  have hbern : ∀ n (i : Fin (n + 1)) (y : I), bernstein n i y ≤ 1 := by
    intro n i y
    calc
      bernstein n i y ≤ ∑ l : Fin (n + 1), bernstein n l y :=
        Finset.single_le_sum (fun l _ => bernstein_nonneg) (Finset.mem_univ i)
      _ = 1 := bernstein.probability n y
  have hterm (n : ℕ) (i : Fin (n + 1)) :
      Integrable (fun ω => cutoff x j (bernstein.z i) * bernstein n i (Y ω)) P := by
    refine Integrable.of_bound (measurable_const.mul ((bernstein n i).continuous.measurable.comp hY)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nonneg _ _ _) bernstein_nonneg)]
      exact mul_le_one₀ (cutoff_le_one _ _ _) bernstein_nonneg (hbern _ _ _)
  have hrewrite (n : ℕ) :
      (∑ i : Fin (n + 1), cutoff x j (bernstein.z i) *
        momentSum (fun d => ∫ ω, (Y ω : ℝ) ^ d ∂P) (bernsteinPolynomial ℝ n (i : ℕ))) =
      ∫ ω, bernsteinApproximation n (cutoff x j) (Y ω) ∂P := by
    simp only [bernsteinApproximation.apply, smul_eq_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [momentSum_eq_integral hY, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => mul_comm _ _
    · intro i hi
      simpa only [mul_comm] using hterm n i
  simp_rw [hrewrite]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    exact ((bernsteinApproximation n (cutoff x j)).continuous.measurable.comp hY).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      simp only [bernsteinApproximation.apply, smul_eq_mul]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg bernstein_nonneg (cutoff_nonneg _ _ _))]
      calc
        _ ≤ ∑ i : Fin (n + 1), bernstein n i (Y ω) :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right bernstein_nonneg (cutoff_le_one _ _ _)
        _ = 1 := bernstein.probability n (Y ω)
  · exact Eventually.of_forall fun ω =>
      (continuous_eval_const (Y ω)).continuousAt.tendsto.comp (bernsteinApproximation_uniform (cutoff x j))

private theorem cutoff_limit (x t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun j : ℕ => cutoff x j (toUnit t)) atTop
      (𝓝 ((Iic x).indicator (fun _ => (1 : ℝ)) t)) := by
  classical
  change Tendsto (fun j : ℕ => max 0 (1 - (j : ℝ) * max 0 (Real.exp (-x) - (toUnit t : ℝ)))) _ _
  rw [coe_toUnit ht]
  by_cases h : t ≤ x
  · have hz : max 0 (Real.exp (-x) - Real.exp (-t)) = 0 :=
      max_eq_left (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))
    simp [hz, indicator_of_mem (show t ∈ Iic x from h)]
  · have hd : 0 < Real.exp (-x) - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_not_ge h)))
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (Real.exp (-x) - Real.exp (-t)))
    rw [indicator_of_notMem (show t ∉ Iic x from h)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    have h' : 1 ≤ (j : ℝ) * (Real.exp (-x) - Real.exp (-t)) :=
      (div_le_iff₀ hd).mp (hN.trans (by exact_mod_cast hj))
    simp [max_eq_right hd.le, max_eq_left (sub_nonpos.mpr h')]

private theorem cutoff_integral_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hpos : ∀ᵐ ω ∂P, 0 ≤ Z ω) (x : ℝ) :
    Tendsto (fun j : ℕ => ∫ ω, cutoff x j (toUnit (Z ω)) ∂P) atTop
      (𝓝 (cdf (P.map Z) x)) := by
  let : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  rw [cdf_eq_real, show (P.map Z).real (Iic x) = P.real (Z ⁻¹' Iic x) from
    congrArg ENNReal.toReal (Measure.map_apply hZ measurableSet_Iic),
    ← integral_indicator_one (hZ measurableSet_Iic)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro j
    exact ((cutoff x j).continuous.measurable.comp (continuous_toUnit.measurable.comp hZ)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
      exact cutoff_le_one _ _ _
  · filter_upwards [hpos] with ω hω
    simpa [Set.indicator, mem_preimage] using cutoff_limit x (Z ω) hω

private theorem quantile_le (ν : Measure ℝ) (x u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    sInf {z | u ≤ cdf ν z} ≤ x ↔ u ≤ cdf ν x := by
  have htop : ∀ᶠ z in atTop, u < cdf ν z :=
    (tendsto_cdf_atTop ν).eventually (Ioi_mem_nhds hu.2)
  have hbot : ∀ᶠ z in atBot, cdf ν z < u :=
    (tendsto_cdf_atBot ν).eventually (Iio_mem_nhds hu.1)
  have hne : {z : ℝ | u ≤ cdf ν z}.Nonempty := by
    obtain ⟨z, hz⟩ := htop.exists
    exact ⟨z, hz.le⟩
  have hbdd : BddBelow {z : ℝ | u ≤ cdf ν z} := by
    obtain ⟨a, ha⟩ := eventually_atBot.mp hbot
    refine ⟨a, ?_⟩
    intro z hz
    exact (lt_of_not_ge fun h => (not_lt_of_ge hz) (ha z h)).le
  refine ⟨?_, fun h => csInf_le hbdd h⟩
  intro hq
  by_contra! hx
  have ht : Tendsto (cdf ν) (𝓝[>] x) (𝓝 (cdf ν x)) :=
    ((cdf ν).right_continuous x).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)
  have hnear : ∀ᶠ z in 𝓝[>] x, cdf ν z < u := ht.eventually (Iio_mem_nhds hx)
  have hgt : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
  obtain ⟨z, hz, hxz⟩ := (hnear.and hgt).exists
  have hzq : z ≤ sInf {w | u ≤ cdf ν w} := by
    apply le_csInf hne
    intro w hw
    exact (lt_of_not_ge fun hwz => (not_lt_of_ge hw) ((monotone_cdf ν hwz).trans_lt hz)).le
  exact (not_lt_of_ge (hzq.trans hq)) hxz

private theorem sample_law (m : ℝ) (v : ℝ≥0) (k : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF : ∀ x, recoveredCDF m v k x = cdf ν x) :
    Measurable (sample m v k) ∧
    (volume.restrict (Ioo (0 : ℝ) 1)).map (sample m v k) = ν := by
  classical
  let U := Ioo (0 : ℝ) 1
  have hpre (x : ℝ) : sample m v k ⁻¹' Iic x =
      (U ∩ Iic (cdf ν x)) ∪ (if 0 ≤ x then Uᶜ else ∅) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Iic]
    by_cases hu : u ∈ U
    · have hsample : sample m v k u = sInf {z | u ≤ cdf ν z} := by
        simp only [sample, if_pos (show u ∈ Ioo (0 : ℝ) 1 from hu), hF]
      rw [hsample, quantile_le ν x u hu]
      by_cases hx : 0 ≤ x <;> simp [hu, hx]
    · have hsample : sample m v k u = 0 := by simp only [sample, if_neg (show u ∉ Ioo (0 : ℝ) 1 from hu)]
      rw [hsample]
      by_cases hx : 0 ≤ x <;> simp [hu, hx]
  have hmeas : Measurable (sample m v k) := by
    apply measurable_of_Iic
    intro x
    rw [hpre]
    refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
    split_ifs <;> simp [U]
  refine ⟨hmeas, ?_⟩
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic)]
  have hset : sample m v k ⁻¹' Iic x ∩ U = U ∩ Iic (cdf ν x) := by
    rw [hpre]
    ext u
    by_cases hu : u ∈ U <;> by_cases hx : 0 ≤ x <;> simp [hu, hx]
  rw [hset, ← ofReal_cdf]
  rcases (cdf_le_one ν x).eq_or_lt with ha | ha
  · rw [ha, inter_eq_left.mpr (fun u hu => hu.2.le), Real.volume_Ioo, sub_zero]
  · have hset' : U ∩ Iic (cdf ν x) = Ioc 0 (cdf ν x) := by
      ext u
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.trans_lt ha⟩, h.2⟩
    rw [hset', Real.volume_Ioc, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_339271.main := by
  intro m v k hk Ω _ P _ X i hX hind hiid hsum
  have hsumpos : P ((fun ω => ∑ j, X j ω) ⁻¹' Iio 0) = 0 := by
    rw [hsum.measure_mem_eq measurableSet_Iio]
    have hempty : Real.exp ⁻¹' Iio (0 : ℝ) = ∅ := by
      ext z
      simp [not_lt_of_ge (Real.exp_pos z).le]
    simp [hempty]
  have hpos := summand_nonneg i hind hiid hsumpos
  let : IsProbabilityMeasure (P.map (X i)) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
  have hF (x : ℝ) : recoveredCDF m v k x = cdf (P.map (X i)) x := by
    unfold recoveredCDF
    have hM : rootMoment m v k = fun d => ∫ ω, (toUnit (X i ω) : ℝ) ^ d ∂P :=
      funext (rootMoment_eq m v (by omega : k ≠ 0) X i hX hind hiid hsum hpos)
    rw [hM]
    have hbern (j : ℕ) := (bernstein_cutoff_integral
      (P := P) (continuous_toUnit.measurable.comp (hX i)) x j).limUnder_eq
    calc
      _ = limUnder atTop (fun j : ℕ => ∫ ω, cutoff x j (toUnit (X i ω)) ∂P) := by
        apply congrArg (limUnder (atTop : Filter ℕ))
        funext j
        exact hbern j
      _ = _ := (cutoff_integral_limit (hX i) hpos x).limUnder_eq
  exact ⟨hF, sample_law m v k _ hF⟩
