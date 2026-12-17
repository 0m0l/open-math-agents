import OMAStatements.S_mo_314184

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_314184
open scoped Topology MeasureTheory ProbabilityTheory NNReal

noncomputable section

private theorem compInProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Q : ℕ → Ω → ℝ} {c : ℝ} {g : ℝ → ℝ}
    (hQ : TendstoInMeasure μ Q atTop (fun _ => c)) (hg : ContinuousAt g c) :
    TendstoInMeasure μ (fun n ω => g (Q n ω)) atTop (fun _ => g c) := by
  refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_dist.1 hQ δ hδ) (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun n => measure_mono ?_)
  exact fun ω hω => le_of_not_gt fun hw => (not_lt_of_ge hω) (h hw)

private theorem transfer {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (hF : ∀ n i, F n i ≤ m)
    (hv : ∀ n, 0 < Var[total k E n; μ])
    (hn : NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (Var[total k E n; μ])))
    (hQ : TendstoInMeasure μ
      (fun n ω => quadraticVariation μ F k E n ω / Var[total k E n; μ])
      atTop (fun _ => (1 : ℝ))) :
    NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (quadraticVariation μ F k E n ω)) := by
  have hmeas (n : ℕ) : Measurable (quadraticVariation μ F k E n) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (stronglyMeasurable_condExp.mono (hF n i)).measurable
  have hc : ContinuousAt (fun x : ℝ => (Real.sqrt x)⁻¹) 1 :=
    Real.continuous_sqrt.continuousAt.inv₀ (by norm_num)
  have hr := compInProbability μ hQ hc
  simp only [Real.sqrt_one, inv_one] at hr
  have hm (n : ℕ) : AEMeasurable
      (fun ω => (Real.sqrt (quadraticVariation μ F k E n ω / Var[total k E n; μ]))⁻¹) μ :=
    (measurable_inv.comp (Real.continuous_sqrt.measurable.comp ((hmeas n).div_const _))).aemeasurable
  have hs := hn.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hr hm
  refine hs.congr (fun n => ae_of_all μ fun ω => ?_) (ae_of_all _ fun _ => by simp)
  change total k E n ω / Real.sqrt (Var[total k E n; μ]) *
    (Real.sqrt (quadraticVariation μ F k E n ω / Var[total k E n; μ]))⁻¹ =
    total k E n ω / Real.sqrt (quadraticVariation μ F k E n ω)
  rw [Real.sqrt_div' _ (le_of_lt (hv n)), inv_div, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (hv n))]

private def difference (i : ℕ) (ω : PairedSample) : ℝ := (ω i).1 - (ω i).2

private theorem difference_meas (i : ℕ) : Measurable (difference i) := by
  unfold difference
  fun_prop

private theorem difference_indep : iIndepFun difference pairedLaw := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => streamLaw.prod streamLaw)
    (X := fun _ (p : ℝ × ℝ) => p.1 - p.2) (by fun_prop)

private theorem difference_law (i : ℕ) : HasLaw (difference i) (gaussianReal 0 1) pairedLaw := by
  refine ⟨(difference_meas i).aemeasurable, ?_⟩
  have hf : HasLaw (Prod.fst : ℝ × ℝ → ℝ) streamLaw (streamLaw.prod streamLaw) :=
    ⟨measurable_fst.aemeasurable, by simp [streamLaw]⟩
  have hg : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (1 / 2))
      (streamLaw.prod streamLaw) := ⟨measurable_snd.aemeasurable, by simp [streamLaw]⟩
  have hj : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ => -p.2)
      (streamLaw.prod streamLaw) := indepFun_prod measurable_id (by fun_prop)
  have hm := gaussianReal_add_gaussianReal_of_indepFun hj hf.map_eq (gaussianReal_neg hg).map_eq
  change pairedLaw.map ((fun p : ℝ × ℝ => p.1 - p.2) ∘ (Function.eval i : PairedSample → ℝ × ℝ)) = _
  rw [← Measure.map_map (by fun_prop) (measurable_pi_apply i :
    Measurable (Function.eval i : PairedSample → ℝ × ℝ))]
  unfold pairedLaw
  rw [Measure.infinitePi_map_eval]
  change Measure.map (Prod.fst + fun p : ℝ × ℝ => -p.2)
    (streamLaw.prod streamLaw) = _
  convert hm using 2 <;> norm_num [streamLaw]

private theorem difference_mean (i : ℕ) : pairedLaw[difference i] = 0 := by
  rw [(difference_law i).integral_eq, integral_id_gaussianReal]

private theorem difference_second (i : ℕ) : pairedLaw[difference i ^ 2] = 1 := by
  rw [show difference i ^ 2 = (fun t : ℝ => t ^ 2) ∘ difference i by rfl,
    (difference_law i).integral_comp (by fun_prop)]
  have h : Var[(fun t : ℝ => t); gaussianReal 0 1] = 1 := by simp
  rw [variance_eq_integral (X := fun t : ℝ => t) measurable_id.aemeasurable,
    integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

private theorem difference_var (i : ℕ) : Var[difference i; pairedLaw] = 1 := by
  rw [variance_eq_integral (difference_meas i).aemeasurable, difference_mean i]
  simpa only [sub_zero, Pi.pow_apply] using difference_second i

private theorem paired_condExp (n i : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    pairedLaw[(fun ω => g (ω i)) | pairedPast n i] =ᵐ[pairedLaw]
      fun _ => ∫ ω, g (ω i) ∂pairedLaw := by
  let previous := fun (ω : PairedSample) (j : Finset.range i) => ω j
  let current := fun (ω : PairedSample) => ω i
  have hprevious : Measurable previous := by
    exact measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hcurrent : Measurable current := measurable_pi_apply i
  have hindep : iIndepFun (fun (j : ℕ) (ω : PairedSample) => ω j) pairedLaw :=
    iIndepFun_infinitePi (X := fun _ p => p) (by fun_prop)
  have hdisjoint : Disjoint ({i} : Finset ℕ) (Finset.range i) := by simp
  have hind : IndepFun current previous pairedLaw := by
    have h := hindep.indepFun_finset {i} (Finset.range i) hdisjoint (fun j => measurable_pi_apply j)
    let j : ({i} : Finset ℕ) := ⟨i, by simp⟩
    exact h.comp (measurable_pi_apply j) measurable_id
  have hσ₁ := hcurrent.comap_le
  have hσ₂ := hprevious.comap_le
  have hsm : StronglyMeasurable[MeasurableSpace.comap current inferInstance]
      (fun ω => g (ω i)) :=
    (hg.comp (Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap current inferInstance] current)).stronglyMeasurable
  exact condExp_indep_eq hσ₁ hσ₂ hsm hind

private theorem paired_condMean (n i : ℕ) :
    pairedLaw[pairedError n i | pairedPast n i] =ᵐ[pairedLaw] 0 := by
  have hce := paired_condExp n i
    (g := fun p => (p.1 - p.2) / (n + 1 : ℕ)) (by fun_prop)
  have hmean : (∫ ω, pairedError n i ω ∂pairedLaw) = 0 := by
    change (∫ ω, difference i ω / (n + 1 : ℕ) ∂pairedLaw) = 0
    rw [integral_div, difference_mean, zero_div]
  change pairedLaw[pairedError n i | pairedPast n i] =ᵐ[pairedLaw] fun _ => 0
  rw [← hmean]
  exact hce

private theorem paired_condVar (n i : ℕ) :
    conditionalVariance pairedLaw pairedPast pairedError n i =ᵐ[pairedLaw]
      fun _ => 1 / (numberOfPairs n : ℝ) ^ 2 := by
  have hce := paired_condExp n i
    (g := fun p => ((p.1 - p.2) / (n + 1 : ℕ)) ^ 2) (by fun_prop)
  have hmean : (∫ ω, pairedError n i ω ^ 2 ∂pairedLaw) =
      1 / (numberOfPairs n : ℝ) ^ 2 := by
    simp only [pairedError, numberOfPairs, div_pow, integral_div]
    exact congrArg (fun x : ℝ => x / ((n + 1 : ℕ) : ℝ) ^ 2) (difference_second i)
  unfold conditionalVariance
  rw [← hmean]
  exact hce

private theorem total_eq (n : ℕ) (ω : PairedSample) :
    total numberOfPairs pairedError n ω =
      (∑ i ∈ Finset.range (numberOfPairs n), difference i ω) / (numberOfPairs n : ℝ) := by
  rw [Finset.sum_div]
  rfl

private theorem paired_sum_var (n : ℕ) :
    Var[total numberOfPairs pairedError n; pairedLaw] = 1 / (numberOfPairs n : ℝ) := by
  let N := numberOfPairs n
  have hmem (i : ℕ) : MemLp (difference i) 2 pairedLaw :=
    memLp_two_of_variance_ne_zero (difference_meas i).aestronglyMeasurable
      (by rw [difference_var]; norm_num)
  have hv : Var[(∑ i ∈ Finset.range N, difference i); pairedLaw] = (N : ℝ) := by
    rw [IndepFun.variance_sum (fun i _ => hmem i)]
    · simp [difference_var]
    · intro i _ j _ hij
      exact difference_indep.indepFun hij
  have heq : total numberOfPairs pairedError n =
      (fun ω => (∑ i ∈ Finset.range N, difference i) ω * ((N : ℝ)⁻¹)) := by
    ext ω
    rw [total_eq, div_eq_mul_inv]
    simp [Finset.sum_apply, N]
  rw [heq, variance_mul_const, hv]
  change _ = 1 / (N : ℝ)
  have hN : (N : ℝ) ≠ 0 := by unfold N numberOfPairs; positivity
  field_simp

private theorem paired_denominators (n : ℕ) :
    ∀ᵐ ω ∂pairedLaw,
      quadraticVariation pairedLaw pairedPast numberOfPairs pairedError n ω =
        1 / (numberOfPairs n : ℝ) ∧
      sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n ω = 1 := by
  have hall := ae_all_iff.2 (paired_condVar n)
  filter_upwards [hall] with ω hω
  change (∑ i ∈ Finset.range (numberOfPairs n),
      conditionalVariance pairedLaw pairedPast pairedError n i ω) = _ ∧ _
  unfold sumOfStandardDeviations
  simp only [hω, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : 0 < (numberOfPairs n : ℝ) := by unfold numberOfPairs; positivity
  constructor
  · field_simp
  · rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
      Real.sqrt_sq hpos.le]
    field_simp

private theorem paired_clt :
    NormalLimit pairedLaw (fun n ω => total numberOfPairs pairedError n ω /
      Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw])) := by
  have hid (i : ℕ) : IdentDistrib (difference i) (difference 0) pairedLaw pairedLaw :=
    ⟨(difference_meas i).aemeasurable, (difference_meas 0).aemeasurable,
      (difference_law i).map_eq.trans (difference_law 0).map_eq.symm⟩
  have hnormal : HasLaw (fun t : ℝ => t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hnormal (difference_mean 0)
    (difference_second 0) difference_indep hid
  have h : NormalLimit pairedLaw (fun n ω => (Real.sqrt (numberOfPairs n : ℝ))⁻¹ *
      (∑ i ∈ Finset.range (numberOfPairs n), difference i ω)) :=
    ⟨fun n => hclt.forall_aemeasurable (numberOfPairs n), hclt.aemeasurable_limit,
      hclt.tendsto.comp (show Tendsto numberOfPairs atTop atTop from tendsto_add_atTop_nat 1)⟩
  refine h.congr (fun n => ae_of_all pairedLaw fun ω => ?_) (ae_of_all _ fun _ => rfl)
  have hk : 0 < (numberOfPairs n : ℝ) := by unfold numberOfPairs; positivity
  have hroot := Real.sq_sqrt hk.le
  change (Real.sqrt (numberOfPairs n : ℝ))⁻¹ *
      (∑ k ∈ Finset.range (numberOfPairs n), difference k ω) =
    total numberOfPairs pairedError n ω / Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw])
  rw [total_eq, paired_sum_var, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one]
  field_simp [ne_of_gt hk, Real.sqrt_ne_zero'.2 hk]
  rw [hroot, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_314184.main := by
  refine ⟨fun Ω _ μ _ k E F => transfer μ k E F, paired_condMean, paired_clt, ?_, ?_⟩
  · refine paired_clt.congr (fun n => ?_) (ae_of_all _ fun _ => rfl)
    filter_upwards [paired_denominators n] with ω hω
    rw [hω.1, paired_sum_var]
  · have hc : Tendsto (fun n : ℕ => (Real.sqrt (numberOfPairs n : ℝ))⁻¹) atTop (𝓝 0) := by
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hμ := tendstoInMeasure_of_tendsto_ae (μ := pairedLaw)
      (f := fun n (_ : PairedSample) => (Real.sqrt (numberOfPairs n : ℝ))⁻¹)
      (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => hc)
    have h := paired_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) hμ (fun _ => aemeasurable_const)
    have hz : TendstoInDistribution
        (fun n ω => total numberOfPairs pairedError n ω /
          sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n ω)
        atTop (fun _ : ℝ => (0 : ℝ)) (fun _ => pairedLaw) (gaussianReal 0 1) := by
      refine h.congr (fun n => ?_) (ae_of_all _ fun _ => by simp)
      filter_upwards [paired_denominators n] with ω hω
      have hk : 0 < (numberOfPairs n : ℝ) := by unfold numberOfPairs; positivity
      change total numberOfPairs pairedError n ω /
        Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw]) *
        (Real.sqrt (numberOfPairs n : ℝ))⁻¹ = _
      rw [hω.2, div_one, paired_sum_var, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
        Real.sqrt_one]
      field_simp [Real.sqrt_ne_zero'.2 hk]
    refine ⟨hz, fun hn => ?_⟩
    have hl := tendstoInDistribution_unique _ hn hz
    have hset := congrArg (fun μ : Measure ℝ => μ {0}) hl
    have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have hzero : (gaussianReal 0 1) ({0} : Set ℝ) = 0 := hnull.measure_singleton 0
    simp [hzero] at hset
