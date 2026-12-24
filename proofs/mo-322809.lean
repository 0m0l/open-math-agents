import OMAStatements.S_mo_322809
import Mathlib
open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace ENNReal
namespace OMA_H_O

lemma selR (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν] (T : ℝ) (hT : 1 < T) :
    ∃ x, ν.real (Iic x) = ν.real univ / T ∨ ν.real univ = 0 := by
  by_cases h0 : ν.real univ = 0
  · exact ⟨0, Or.inr h0⟩
  have hpos : 0 < ν.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  have hc : Continuous (fun x => ν.real (Iic x)) := by
    have h1 : Continuous (fun b => ∫ x in (0:ℝ)..b, (1:ℝ) ∂ν) :=
      intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_const) 0
    have h2 : (fun x => ν.real (Iic x)) = fun b => (∫ x in (0:ℝ)..b, (1:ℝ) ∂ν) + ν.real (Iic 0) := by
      funext b
      rw [intervalIntegral.integral_const_of_cdf]
      simp
    rw [h2]
    exact h1.add continuous_const
  have ht : Filter.Tendsto (fun x => ν.real (Iic x)) Filter.atTop (nhds (ν.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)
  have hb : Filter.Tendsto (fun x => ν.real (Iic x)) Filter.atBot (nhds 0) := by
    have h3 : Filter.Tendsto (fun x => ν (Iic x)) Filter.atBot (nhds (ν (⋂ x : ℝ, Iic x))) :=
      tendsto_measure_iInter_atBot (fun x => measurableSet_Iic.nullMeasurableSet)
        (fun a b hab => Iic_subset_Iic.2 hab) ⟨0, measure_ne_top _ _⟩
    have h4 : (⋂ x : ℝ, Iic x) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have := mem_iInter.1 hy (y - 1)
      rw [mem_Iic] at this
      linarith
    rw [h4, measure_empty] at h3
    have := (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp h3
    rw [ENNReal.toReal_zero] at this
    exact this
  have h1 : 0 < ν.real univ / T := by positivity
  have h2 : ν.real univ / T < ν.real univ := div_lt_self hpos hT
  obtain ⟨a, ha⟩ := (hb.eventually (gt_mem_nhds h1)).exists
  obtain ⟨b, hb⟩ := (ht.eventually (lt_mem_nhds h2)).exists
  obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  exact ⟨x, Or.inl hx⟩

lemma sel {E : Type} [MeasurableSpace E] [StandardBorelSpace E] (Q : Measure E)
    [IsFiniteMeasure Q] [NullSingletonClass Q] (T : ℝ) (hT : 1 < T) (C : Set E) (hC : MeasurableSet C) :
    ∃ A ⊆ C, MeasurableSet A ∧ ENNReal.ofReal T * Q A = Q C := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real E
  let ν := (Q.restrict C).map φ
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  haveI : NullSingletonClass ν := ⟨fun x => by
    change ((Q.restrict C).map φ) {x} = 0
    rw [Measure.map_apply hφ.measurable (measurableSet_singleton x)]
    exact ((subsingleton_singleton).preimage hφ.injective).measure_zero _⟩
  have hu : ν univ = Q C := by
    change ((Q.restrict C).map φ) univ = _
    rw [Measure.map_apply hφ.measurable MeasurableSet.univ]; simp
  obtain ⟨x, hx⟩ := selR ν T hT
  refine ⟨φ ⁻¹' (Iic x) ∩ C, inter_subset_right, (hφ.measurable measurableSet_Iic).inter hC, ?_⟩
  have hA : Q (φ ⁻¹' (Iic x) ∩ C) = ν (Iic x) := by
    change _ = ((Q.restrict C).map φ) (Iic x)
    rw [Measure.map_apply hφ.measurable measurableSet_Iic,
      Measure.restrict_apply (hφ.measurable measurableSet_Iic)]
  rw [hA, ← hu]
  rcases hx with hx | hx
  · rw [← ofReal_measureReal (μ := ν) (s := Iic x), ← ofReal_measureReal (μ := ν) (s := univ), hx,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    field_simp
  · have h0 : ν univ = 0 := by
      rw [← ofReal_measureReal (μ := ν) (s := univ), hx]; simp
    have h1 : ν (Iic x) = 0 := measure_mono_null (subset_univ _) h0
    rw [h0, h1, mul_zero]

lemma part {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℕ → Set E, (∀ i, MeasurableSet (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ (⋃ i, C i) = univ ∧ ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ δ := by
  refine ⟨disjointed (fun n => Metric.ball (denseSeq E n) (δ/2)),
    fun i => MeasurableSet.disjointed (fun n => Metric.isOpen_ball.measurableSet) i,
    disjoint_disjointed _, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_dist_lt x (half_pos hδ)
    exact mem_iUnion.2 ⟨n, hn⟩
  · intro i x hx y hy
    have h1 := disjointed_subset _ _ hx
    have h2 := disjointed_subset _ _ hy
    rw [Metric.mem_ball] at h1 h2
    have := dist_triangle_right x y (denseSeq E i)
    linarith

lemma key {E : Type} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (Q : Measure E) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    (T : ℝ) (hT : 1 < T) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A, MeasurableSet A ∧ ENNReal.ofReal T * Q A = 1 ∧ ∃ γ : Measure (E × E),
      γ.map Prod.fst = Q ∧ γ.map Prod.snd = ENNReal.ofReal T • Q.restrict A ∧
      ∀ᵐ z ∂γ, dist z.1 z.2 ≤ δ := by
  obtain ⟨C, hCm, hCd, hCu, hC⟩ := part (E := E) δ hδ
  choose A hAC hAm hA using fun i => sel Q T hT (C i) (hCm i)
  have hAd : Pairwise (Function.onFun Disjoint A) := fun i j h => (hCd h).mono (hAC i) (hAC j)
  refine ⟨⋃ i, A i, MeasurableSet.iUnion hAm, ?_, 
    Measure.sum (fun i => (ENNReal.ofReal T / Q (C i)) • (Q.restrict (C i)).prod (Q.restrict (A i))), ?_, ?_, ?_⟩
  · rw [measure_iUnion hAd hAm, ← ENNReal.tsum_mul_left]
    simp_rw [hA]
    rw [← measure_iUnion hCd hCm, hCu, measure_univ]
  · rw [Measure.map_sum measurable_fst.aemeasurable]
    conv_rhs => rw [← Measure.restrict_univ (μ := Q), ← hCu, Measure.restrict_iUnion hCd hCm]
    congr 1
    funext i
    rw [Measure.map_smul, Measure.map_fst_prod, Measure.restrict_apply_univ, smul_smul]
    by_cases h0 : Q (C i) = 0
    · rw [Measure.restrict_eq_zero.2 h0, smul_zero]
    · rw [mul_comm, ← mul_div_assoc, mul_comm (Q (A i)), hA, ENNReal.div_self h0 (measure_ne_top _ _), one_smul]
  · rw [Measure.map_sum measurable_snd.aemeasurable, Measure.restrict_iUnion hAd hAm]
    have hss : ENNReal.ofReal T • Measure.sum (fun i => Q.restrict (A i)) =
        Measure.sum (fun i => ENNReal.ofReal T • Q.restrict (A i)) := by
      ext s hs
      simp [Measure.sum_apply _ hs, ENNReal.tsum_mul_left]
    rw [hss]
    congr 1
    funext i
    rw [Measure.map_smul, Measure.map_snd_prod, Measure.restrict_apply_univ, smul_smul]
    by_cases h0 : Q (C i) = 0
    · rw [Measure.restrict_eq_zero.2 (measure_mono_null (hAC i) h0), smul_zero, smul_zero]
    · rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
  · rw [Measure.ae_sum_iff]
    intro i
    refine Measure.ae_smul_measure ?_ _
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((hCm i).prod (hAm i))] with z hz
    exact hC i _ hz.1 _ (hAC i hz.2)

open OMA.S_mo_322809 in
lemma ineq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Q : Measure E) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    (hQ : Integrable (fun x => ‖x‖ ^ 2) Q)
    (f : ℝ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ) (h : FD.Smooth f Q μ) (T : ℝ) (hT : 1 < T) :
    f T ≤ T * f 1 - (T - 1) * f 0 := by
  have hT0 : 0 < T := by linarith
  have hs : (fun x => f (Q.rnDeriv Q x).toReal) =ᵐ[Q] fun _ => f 1 := by
    filter_upwards [Q.rnDeriv_self] with x hx
    simp [hx]
  have hdQ : FD.divF f Q Q = f 1 := by
    unfold FD.divF
    rw [integral_congr_ae hs]; simp
  obtain ⟨v, ⟨hvm, hv, -⟩, hR⟩ := h Q ⟨inferInstance, Measure.AbsolutelyContinuous.rfl, hQ,
    (integrable_const (f 1)).congr hs.symm⟩
  set V := ∫ x, ‖v x‖ ^ 2 ∂Q with hV
  have hV0 : 0 ≤ V := integral_nonneg fun x => by positivity
  have main : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 / T * (f T - f 0) + f 0 - f 1 ≤ δ * ((V + 1 + μ) / 2) := by
    intro δ hδ hδ1
    obtain ⟨A, hAm, hA, γ, h1, h2, h3⟩ := key Q T hT δ hδ
    have hAr : Q.real A = 1 / T := by
      have := congrArg ENNReal.toReal hA
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT0.le, ENNReal.toReal_one] at this
      rw [eq_div_iff hT0.ne', mul_comm]; exact this
    haveI : IsProbabilityMeasure γ := ⟨by
      have : (γ.map Prod.fst) univ = 1 := by rw [h1]; simp
      rwa [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this⟩
    have hd : (fun x => f ((ENNReal.ofReal T • Q.restrict A).rnDeriv Q x).toReal) =ᵐ[Q]
        fun x => A.indicator (fun _ => f T - f 0) x + f 0 := by
      filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (Q.restrict A) Q (r := ENNReal.ofReal T) ENNReal.ofReal_ne_top,
        Measure.rnDeriv_restrict_self Q hAm] with x hx hy
      rw [hx, Pi.smul_apply, hy]
      by_cases hxA : x ∈ A <;> simp [hxA, hT0.le]
    have hi : Integrable (A.indicator (fun _ : E => f T - f 0)) Q := (integrable_const _).indicator hAm
    have hdom : FD.Domain f Q (ENNReal.ofReal T • Q.restrict A) := by
      refine ⟨⟨by simpa using hA⟩, ?_, (hQ.restrict).smul_measure ENNReal.ofReal_ne_top, 
        (hi.add (integrable_const (f 0))).congr hd.symm⟩
      exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous
    have hdR : FD.divF f Q (ENNReal.ofReal T • Q.restrict A) = 1 / T * (f T - f 0) + f 0 := by
      unfold FD.divF
      rw [integral_congr_ae hd, integral_add hi (integrable_const _), integral_indicator_const _ hAm, hAr]
      simp
    have h3' : ∀ᵐ z ∂γ, dist z.1 z.2 ^ 2 ≤ δ ^ 2 := by
      filter_upwards [h3] with z hz
      exact pow_le_pow_left₀ dist_nonneg hz 2
    have hint : Integrable (fun z : E × E => dist z.1 z.2 ^ 2) γ := by
      refine Integrable.mono' (integrable_const (δ ^ 2)) (by fun_prop) ?_
      filter_upwards [h3'] with z hz
      rwa [Real.norm_of_nonneg (by positivity)]
    have hcost : FD.cost γ ≤ δ ^ 2 := by
      unfold FD.cost
      have := integral_mono_ae hint (integrable_const (δ ^ 2)) h3'
      simpa using this
    obtain ⟨η, ⟨e1, e2, e3⟩, hη, hle⟩ := hR _ hdom γ ⟨h1, h2, hint⟩
    have hcη : FD.cost η ≤ δ ^ 2 := by
      rcases hη with rfl | hη
      · exact hcost
      · exact hη.le.trans hcost
    have hv' : Integrable (fun z : E × E => ‖v z.1‖ ^ 2) η := by
      have hv2 := hv
      rw [← e1] at hv2
      exact hv2.comp_measurable measurable_fst
    have hVη : ∫ z : E × E, ‖v z.1‖ ^ 2 ∂η = V := by
      rw [hV]
      conv_rhs => rw [← e1]
      rw [integral_map measurable_fst.aemeasurable (by rw [e1]; exact hv.aestronglyMeasurable)]
    have hp : FD.pairing v η ≤ δ / 2 * V + 1 / (2 * δ) * FD.cost η := by
      have hc0 : 0 ≤ FD.cost η := integral_nonneg fun z => by positivity
      unfold FD.pairing
      by_cases hin : Integrable (fun z : E × E => ⟪v z.1, z.2 - z.1⟫) η
      · have := integral_mono hin ((hv'.const_mul (δ / 2)).add (e3.const_mul (1 / (2 * δ)))) (fun z => by
          have h5 := real_inner_le_norm (v z.1) (z.2 - z.1)
          have h6 : dist z.1 z.2 = ‖z.2 - z.1‖ := by rw [dist_comm, dist_eq_norm]
          have h7 : δ / 2 * ‖v z.1‖ ^ 2 + 1 / (2 * δ) * ‖z.2 - z.1‖ ^ 2 - ‖v z.1‖ * ‖z.2 - z.1‖
            = (δ * ‖v z.1‖ - ‖z.2 - z.1‖) ^ 2 / (2 * δ) := by field_simp; ring
          have h8 : 0 ≤ (δ * ‖v z.1‖ - ‖z.2 - z.1‖) ^ 2 / (2 * δ) := by positivity
          simp only [Pi.add_apply, h6]
          linarith)
        simp only [Pi.add_apply] at this
        rw [integral_add (hv'.const_mul (δ / 2)) (e3.const_mul (1 / (2 * δ))), integral_const_mul,
          integral_const_mul, hVη] at this
        exact this
      · rw [integral_undef hin]; positivity
    have h9 : 1 / (2 * δ) * FD.cost η ≤ δ / 2 := by
      calc _ ≤ 1 / (2 * δ) * δ ^ 2 := by gcongr
        _ = _ := by field_simp
    have h10 : μ / 2 * FD.cost η ≤ μ / 2 * δ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    rw [hdR, hdQ] at hle
    linarith
  have hD : 1 / T * (f T - f 0) + f 0 - f 1 ≤ 0 := by
    by_contra hc
    push Not at hc
    set D := 1 / T * (f T - f 0) + f 0 - f 1
    have hK : 0 < (V + 1 + μ) / 2 := by positivity
    have := main (min 1 (D / (2 * ((V + 1 + μ) / 2)))) (by positivity) (min_le_left _ _)
    have h2 : min 1 (D / (2 * ((V + 1 + μ) / 2))) * ((V + 1 + μ) / 2) ≤ D / 2 := by
      calc _ ≤ (D / (2 * ((V + 1 + μ) / 2))) * ((V + 1 + μ) / 2) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp
    linarith
  have h11 : T * (1 / T * (f T - f 0) + f 0 - f 1) = f T - f 0 + T * f 0 - T * f 1 := by field_simp
  have := mul_nonpos_of_nonneg_of_nonpos hT0.le hD
  linarith
end OMA_H_O

open OMA.S_mo_322809 in
theorem OMA.solution : type_of% @OMA.S_mo_322809.main := by
  intro E _ _ _ _ _ _ Q _ _ hQ f hf μ hμ
  constructor
  · intro h
    have H := OMA_H_O.ineq Q hQ f μ hμ h
    refine ⟨f 1 - f 0, f 0, fun t ht => ?_⟩
    have cv : ∀ {x y : ℝ}, x ∈ Ici (0:ℝ) → y ∈ Ici (0:ℝ) → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a • f x + b • f y := fun hx hy _ _ ha hb hh => hf.2 hx hy ha hb hh
    have c0 : (0:ℝ) ∈ Ici (0:ℝ) := by simp
    have c1 : (1:ℝ) ∈ Ici (0:ℝ) := by simp
    have c2 : (2:ℝ) ∈ Ici (0:ℝ) := by simp
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · have a := cv c0 c1 (sub_nonneg.2 h1.le) ht (by ring)
      have h2t : 0 < 2 - t := by linarith
      have b := cv (mem_Ici.2 ht) c2 (a := 1 / (2 - t)) (b := (1 - t) / (2 - t)) (by positivity)
        (div_nonneg (by linarith) h2t.le) (by field_simp; ring)
      have e : (1 / (2 - t)) • t + ((1 - t) / (2 - t)) • (2:ℝ) = 1 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at b
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at a b
      have b' : (2 - t) * f 1 ≤ f t + (1 - t) * f 2 := by
        have := mul_le_mul_of_nonneg_left b h2t.le
        have e2 : (2 - t) * (1 / (2 - t) * f t + (1 - t) / (2 - t) * f 2) = f t + (1 - t) * f 2 := by
          field_simp
        linarith
      have h2 := mul_le_mul_of_nonneg_left (H 2 (by norm_num)) (sub_nonneg.2 h1.le)
      apply le_antisymm <;> nlinarith
    · subst h1; ring
    · have hu := H t h1
      have a := cv c0 (mem_Ici.2 ht) (a := 1 - 1 / t) (b := 1 / t)
        (sub_nonneg.2 ((div_le_one (by linarith)).2 h1.le)) (by positivity) (by ring)
      have ht0 : t ≠ 0 := by linarith
      have e : (1 - 1 / t) • (0:ℝ) + (1 / t) • t = 1 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e] at a
      simp only [smul_eq_mul] at a
      have a' := mul_le_mul_of_nonneg_left a ht
      have e2 : t * ((1 - 1 / t) * f 0 + 1 / t * f t) = (t - 1) * f 0 + f t := by field_simp
      apply le_antisymm <;> linarith
  · rintro ⟨a, b, hab⟩
    have hd : ∀ P, FD.Domain f Q P → FD.divF f Q P = a + b := by
      rintro P ⟨hP, hac, -, -⟩
      unfold FD.divF
      simp_rw [hab _ ENNReal.toReal_nonneg]
      rw [integral_add (Measure.integrable_toReal_rnDeriv.const_mul a) (integrable_const b),
        integral_const_mul, Measure.integral_toReal_rnDeriv hac]
      simp
    intro P hP
    refine ⟨fun _ => 0, ⟨measurable_const, by simp, ?_⟩, ?_⟩
    · intro ε hε
      refine ⟨1, one_pos, fun R hR γ _ _ => ?_⟩
      rw [hd P hP, hd R hR]
      simp only [FD.pairing, inner_zero_left, integral_zero, sub_self, abs_zero]
      positivity
    · intro R hR γ hγ
      refine ⟨γ, hγ, Or.inl rfl, ?_⟩
      have hc0 : 0 ≤ FD.cost γ := integral_nonneg fun z => by positivity
      rw [hd P hP, hd R hR]
      simp only [FD.pairing, inner_zero_left, integral_zero]
      have : 0 ≤ μ / 2 * FD.cost γ := by positivity
      linarith
