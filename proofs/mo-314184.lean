import OMAStatements.S_mo_314184

open OMA.S_mo_314184
open MeasureTheory ProbabilityTheory Filter
open scoped Topology MeasureTheory ProbabilityTheory NNReal

namespace OMA.P_mo_314184

lemma general {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ → ℕ) (E : ℕ → ℕ → Ω → ℝ)
    (F : ℕ → ℕ → MeasurableSpace Ω) (hm : ∀ n i, F n i ≤ m)
    (hv : ∀ n, 0 < Var[total k E n; μ])
    (h : NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (Var[total k E n; μ])))
    (hc : TendstoInMeasure μ (fun n ω => quadraticVariation μ F k E n ω / Var[total k E n; μ])
        atTop (fun _ => (1 : ℝ))) :
    NormalLimit μ (fun n ω => total k E n ω / Real.sqrt (quadraticVariation μ F k E n ω)) := by
  let q := fun n ω => quadraticVariation μ F k E n ω / Var[total k E n; μ]
  have mq (n : ℕ) : Measurable (q n) := by
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ fun i _ =>
      (stronglyMeasurable_condExp.measurable).mono (hm n i) le_rfl
  have mf (n : ℕ) : AEMeasurable (fun ω => (Real.sqrt (q n ω))⁻¹) μ :=
    ((Real.continuous_sqrt.measurable.comp (mq n)).inv).aemeasurable
  have ht : TendstoInMeasure μ (fun n ω => (Real.sqrt (q n ω))⁻¹) atTop (fun _ => 1) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mf n).aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨ms, hms, ha⟩ := (hc.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [ha] with ω hw
    change Tendsto (fun j => q (ns (ms j)) ω) atTop (𝓝 (1 : ℝ)) at hw
    simpa only [Function.comp_def, Real.sqrt_one, inv_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hw).inv₀ (by simp)
  have hs := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) ht mf
  refine hs.congr (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun x => by simp)
  dsimp [q]
  rw [Real.sqrt_div' _ (le_of_lt (hv n))]
  field_simp [Real.sqrt_ne_zero'.2 (hv n)]
  
noncomputable def diff (i : ℕ) (ω : PairedSample) : ℝ := (ω i).1 - (ω i).2

lemma diff_meas (i : ℕ) : Measurable (diff i) := by unfold diff; fun_prop

lemma pair_diff_law : HasLaw (fun p : ℝ × ℝ => p.1 - p.2) (gaussianReal 0 1)
    (streamLaw.prod streamLaw) := by
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (1 / 2)) (streamLaw.prod streamLaw) :=
    (measurePreserving_fst (μ := streamLaw) (ν := streamLaw)).hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (1 / 2)) (streamLaw.prod streamLaw) :=
    (measurePreserving_snd (μ := streamLaw) (ν := streamLaw)).hasLaw
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun p => -p.2) (streamLaw.prod streamLaw) :=
    indepFun_prod (μ := streamLaw) (ν := streamLaw) measurable_id (by fun_prop)
  refine ⟨by fun_prop, ?_⟩
  convert gaussianReal_add_gaussianReal_of_indepFun hi h1.map_eq (gaussianReal_neg h2).map_eq using 2 <;>
    norm_num [sub_eq_add_neg, Pi.add_def]

lemma diff_law (i : ℕ) : HasLaw (diff i) (gaussianReal 0 1) pairedLaw :=
  pair_diff_law.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => streamLaw.prod streamLaw) i).hasLaw

lemma coord_indep : iIndepFun (fun i (ω : PairedSample) => ω i) pairedLaw :=
  iIndepFun_infinitePi (X := fun _ p => p) (by fun_prop)

lemma diff_indep : iIndepFun diff pairedLaw :=
  coord_indep.comp (fun _ p => p.1 - p.2) (by fun_prop)

lemma error_law (n i : ℕ) : HasLaw (pairedError n i)
    (gaussianReal 0 ((1 : ℝ≥0) / (((n+1 : ℕ) : ℝ≥0)^2))) pairedLaw := by
  convert gaussianReal_div_const (diff_law i) ((n+1 : ℕ) : ℝ) using 2 <;> simp [pairedError, diff] <;>
    ext <;> simp

lemma cond_pair (n i : ℕ) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    pairedLaw[(fun ω : PairedSample => g (ω i)) | pairedPast n i] =ᵐ[pairedLaw]
      fun _ => ∫ ω : PairedSample, g (ω i) ∂pairedLaw := by
  have hi := coord_indep.indepFun_finset {i} (Finset.range i) (by simp) (by fun_prop)
  have he : Measurable (fun f : ({i} : Finset ℕ) → ℝ × ℝ => f ⟨i, by simp⟩) :=
    measurable_pi_apply (⟨i, by simp⟩ : ({i} : Finset ℕ))
  have hi' := hi.comp (ψ := id) he measurable_id
  apply condExp_indep_eq (m₁ := MeasurableSpace.comap (fun ω : PairedSample => ω i) inferInstance)
  · exact (measurable_pi_apply i).comap_le
  · have hmeas : Measurable (fun (ω : PairedSample) (j : Finset.range i) => ω j) := by
      exact measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℕ)
    exact hmeas.comap_le
  · exact (hg.comp (comap_measurable _)).stronglyMeasurable
  · exact hi'

lemma centered (n i : ℕ) : pairedLaw[pairedError n i | pairedPast n i] =ᵐ[pairedLaw] 0 := by
  refine (cond_pair n i (fun p => (p.1 - p.2) / (n+1 : ℕ)) (by fun_prop)).trans ?_
  have h := (error_law n i).integral_eq
  rw [integral_id_gaussianReal] at h
  exact Eventually.of_forall fun ω => h

lemma cvar (n i : ℕ) : conditionalVariance pairedLaw pairedPast pairedError n i =ᵐ[pairedLaw]
    fun _ => 1 / ((n+1 : ℕ) : ℝ)^2 := by
  refine (cond_pair n i (fun p => ((p.1 - p.2) / (n+1 : ℕ))^2) (by fun_prop)).trans ?_
  have h := (error_law n i).integral_eq
  rw [integral_id_gaussianReal] at h
  have hv := (error_law n i).variance_eq
  rw [variance_id_gaussianReal, variance_of_integral_eq_zero (error_law n i).aemeasurable h] at hv
  exact Eventually.of_forall fun ω => by simpa [pairedError] using hv

lemma sum_law (k : ℕ) : HasLaw (fun ω => ∑ i ∈ Finset.range k, diff i ω)
    (gaussianReal 0 (k : ℝ≥0)) pairedLaw := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq EventuallyEq.rfl
  | succ k ih =>
    have hi := diff_indep.indepFun_finsetSum_of_notMem diff_meas (s := Finset.range k) (i := k) (by simp)
    refine ⟨(Finset.measurable_fun_sum _ fun i _ => diff_meas i).aemeasurable, ?_⟩
    have hm : pairedLaw.map (∑ j ∈ Finset.range k, diff j) = gaussianReal 0 (k : ℝ≥0) := by
      have he : (∑ j ∈ Finset.range k, diff j) = (fun ω => ∑ i ∈ Finset.range k, diff i ω) := by
        funext ω
        exact Finset.sum_apply ω _ _
      rw [he]
      exact ih.map_eq
    have hs := gaussianReal_add_gaussianReal_of_indepFun hi hm (diff_law k).map_eq
    simpa only [Finset.sum_range_succ, Pi.add_def, Finset.sum_apply, Nat.cast_succ, zero_add] using hs

lemma total_law (n : ℕ) : HasLaw (total numberOfPairs pairedError n)
    (gaussianReal 0 (1 / ((n+1 : ℕ) : ℝ≥0))) pairedLaw := by
  have h := gaussianReal_div_const (sum_law (n+1)) ((n+1 : ℕ) : ℝ)
  have hv : ((n+1 : ℕ) : ℝ≥0) / NNReal.mk (((n+1 : ℕ) : ℝ)^2) (sq_nonneg _) =
      1 / ((n+1 : ℕ) : ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one]
    field_simp
  rw [hv, zero_div] at h
  have he : total numberOfPairs pairedError n =
      (fun ω => (∑ i ∈ Finset.range (n+1), diff i ω) / ((n+1 : ℕ) : ℝ)) := by
    funext ω
    simp only [total, numberOfPairs, pairedError, diff, Finset.sum_div]
  rwa [← he] at h

lemma tvar (n : ℕ) : Var[total numberOfPairs pairedError n; pairedLaw] = 1 / ((n+1 : ℕ) : ℝ) := by
  simpa [variance_id_gaussianReal] using (total_law n).variance_eq

lemma qvar (n : ℕ) : quadraticVariation pairedLaw pairedPast numberOfPairs pairedError n =ᵐ[pairedLaw]
    fun _ => 1 / ((n+1 : ℕ) : ℝ) := by
  filter_upwards [ae_all_iff.mpr (cvar n)] with ω h
  simp [quadraticVariation, numberOfPairs, h]
  field_simp

lemma sdev (n : ℕ) : sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n =ᵐ[pairedLaw]
    fun _ => 1 := by
  filter_upwards [ae_all_iff.mpr (cvar n)] with ω h
  simp [sumOfStandardDeviations, numberOfPairs, h, Real.sqrt_div, Real.sqrt_sq (by positivity : 0 ≤ ((n : ℝ)+1))]
  field_simp

lemma standard (n : ℕ) : HasLaw (fun ω => total numberOfPairs pairedError n ω /
    Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw])) (gaussianReal 0 1) pairedLaw := by
  rw [tvar]
  have h := gaussianReal_div_const (total_law n) (Real.sqrt (1 / ((n+1 : ℕ) : ℝ)))
  have hv : (1 / ((n+1 : ℕ) : ℝ≥0)) /
      NNReal.mk ((Real.sqrt (1 / ((n+1 : ℕ) : ℝ)))^2) (sq_nonneg _) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  rwa [hv, zero_div] at h

end OMA.P_mo_314184

open OMA.P_mo_314184

theorem OMA.solution : type_of% @OMA.S_mo_314184.main := by
  refine ⟨fun Ω m μ inst k E F hm hv h hc => general μ k E F hm hv h hc, centered, ?_⟩
  have hn : NormalLimit pairedLaw (fun n ω => total numberOfPairs pairedError n ω /
    Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw])) := by
    refine tendstoInDistribution_of_identDistrib 0 (fun n => ⟨(standard 0).aemeasurable,
      (standard n).aemeasurable, (standard 0).map_eq.trans (standard n).map_eq.symm⟩)
      ⟨(standard 0).aemeasurable, measurable_id.aemeasurable, by simpa using (standard 0).map_eq⟩
  refine ⟨hn, hn.congr (fun n => ?_) EventuallyEq.rfl, ?_⟩
  · filter_upwards [qvar n] with ω h
    simp [tvar, h]
  have ht : TendstoInMeasure pairedLaw (fun n (_ : PairedSample) => Real.sqrt (1 / ((n+1 : ℕ) : ℝ)))
      atTop (fun _ => (0 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const)
    apply Eventually.of_forall
    intro ω
    rw [← Real.sqrt_zero]
    apply Real.continuous_sqrt.continuousAt.tendsto.comp
    simpa [Function.comp_def, one_div, Nat.cast_add] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0))
  have hz := hn.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop) ht (fun n => aemeasurable_const)
  have hw : TendstoInDistribution (fun n ω => total numberOfPairs pairedError n ω /
      sumOfStandardDeviations pairedLaw pairedPast numberOfPairs pairedError n ω)
      atTop (fun _ : ℝ => (0 : ℝ)) (fun _ => pairedLaw) (gaussianReal 0 1) := by
    refine hz.congr (fun n => ?_) (Eventually.of_forall fun x => by simp)
    filter_upwards [sdev n] with ω h
    change total numberOfPairs pairedError n ω / Real.sqrt (Var[total numberOfPairs pairedError n; pairedLaw]) *
      Real.sqrt (1 / ((n+1 : ℕ) : ℝ)) = _
    rw [tvar, div_mul_cancel₀ _ (by positivity), h, div_one]
  refine ⟨hw, fun h => ?_⟩
  have he := tendstoInDistribution_unique _ h hw
  have hs := congrArg (fun μ : Measure ℝ => μ ({0} : Set ℝ)) he
  letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simpa using hs
