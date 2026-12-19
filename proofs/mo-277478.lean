import OMAStatements.S_mo_277478

open OMA.S_mo_277478 MeasureTheory Set Filter Topology

lemma quant_iff (G : ℝ → ℝ) (hmono : Monotone G) (hrc : ∀ t, ContinuousWithinAt G (Ici t) t)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1)) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) (t : ℝ) : sInf {s | w ≤ G s} ≤ t ↔ w ≤ G t := by
  have hne : {s | w ≤ G s}.Nonempty := by
    obtain ⟨a, ha⟩ := (htop.eventually (lt_mem_nhds hw1)).exists
    exact ⟨a, ha.le⟩
  have hbdd : BddBelow {s | w ≤ G s} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (hbot.eventually (gt_mem_nhds hw0))
    refine ⟨a, fun s hs => ?_⟩
    by_contra h
    push Not at h
    exact absurd (ha s h.le) (not_lt.2 hs)
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ s in 𝓝[Ici t] t, G s < w := (hrc t).eventually (gt_mem_nhds hlt)
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hs : t + ε / 2 ∈ Metric.ball t ε ∩ Ici t := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith
      · show t ≤ t + ε / 2
        linarith
    have h1 := hεs hs
    have h2 : sInf {s | w ≤ G s} < t + ε / 2 := by linarith
    obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hbdd hne).1 h2
    have := hmono hut.le
    exact absurd (lt_of_le_of_lt (le_trans hu this) h1) (lt_irrefl _)
  · intro h
    exact csInf_le hbdd h

lemma quant_exists (G : ℝ → ℝ → ℝ) (hmono : ∀ y, Monotone (G y))
    (hrc : ∀ y t, ContinuousWithinAt (G y) (Ici t) t) (hbot : ∀ y, Tendsto (G y) atBot (𝓝 0))
    (htop : ∀ y, Tendsto (G y) atTop (𝓝 1)) (h1 : ∀ y t, G y t ≤ 1)
    (hmeas : ∀ t, Measurable (fun y => G y t)) :
    ∃ g : ℝ → ℝ → ℝ, Measurable (Function.uncurry g) ∧
      ∀ y t, (volume.restrict (Icc (0:ℝ) 1)).map (g y) (Iic t) = ENNReal.ofReal (G y t) := by
  classical
  have hjm : Measurable (Function.uncurry fun y w : ℝ => if 0 < w ∧ w < 1 then sInf {s | w ≤ G y s} else 0) := by
    apply measurable_of_Iio
    intro a
    have hset : (Function.uncurry fun y w => if 0 < w ∧ w < 1 then sInf {s | w ≤ G y s} else 0) ⁻¹'
        Iio a = ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1} ∩ ⋃ q : ℚ, {p : ℝ × ℝ | (q : ℝ) < a ∧ p.2 ≤ G p.1 q})
          ∪ ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1}ᶜ ∩ {_p | 0 < a}) := by
      ext ⟨y, w⟩
      simp only [Function.uncurry_apply_pair, mem_preimage, mem_Iio, mem_union, mem_inter_iff,
        mem_ofPred_eq, mem_iUnion, mem_compl_iff]
      by_cases hw : 0 < w ∧ w < 1
      · simp [hw]
        have hne : {s | w ≤ G y s}.Nonempty := by
          obtain ⟨a, ha⟩ := ((htop y).eventually (lt_mem_nhds hw.2)).exists
          exact ⟨a, ha.le⟩
        have hbdd : BddBelow {s | w ≤ G y s} := by
          obtain ⟨a, ha⟩ := eventually_atBot.1 ((hbot y).eventually (gt_mem_nhds hw.1))
          refine ⟨a, fun s hs => ?_⟩
          by_contra h
          push Not at h
          exact absurd (ha s h.le) (not_lt.2 hs)
        constructor
        · intro h
          obtain ⟨u, hu, hua⟩ := (csInf_lt_iff hbdd hne).1 h
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hua
          exact ⟨q, hq2, le_trans hu (hmono y hq1.le)⟩
        · rintro ⟨q, hq, hwq⟩
          exact lt_of_le_of_lt (csInf_le hbdd hwq) hq
      · simp [hw]
    rw [hset]
    refine MeasurableSet.union (MeasurableSet.inter ?_ (MeasurableSet.iUnion fun q => ?_))
      (MeasurableSet.inter ?_ (MeasurableSet.const _))
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    · by_cases hq : (q : ℝ) < a
      · simp only [hq, true_and]
        exact measurableSet_le measurable_snd ((hmeas q).comp measurable_fst)
      · simp [hq]
    · exact ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)).compl
  refine ⟨fun y w => if 0 < w ∧ w < 1 then sInf {s | w ≤ G y s} else 0, hjm, ?_⟩
  intro y t
  have hm : Measurable (fun w : ℝ => if 0 < w ∧ w < 1 then sInf {s | w ≤ G y s} else 0) :=
    hjm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hm measurableSet_Iic]
  have hae : ∀ᵐ w ∂(volume.restrict (Icc (0:ℝ) 1)),
      w ∈ (fun w : ℝ => if 0 < w ∧ w < 1 then sInf {s | w ≤ G y s} else 0) ⁻¹' Iic t ↔
        w ∈ Iic (G y t) := by
    have h1 := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := 1))
    have h2 : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ ({0} : Set ℝ) :=
      (Set.countable_singleton 0).ae_notMem volume
    have h3 : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ ({1} : Set ℝ) :=
      (Set.countable_singleton 1).ae_notMem volume
    filter_upwards [h1, ae_restrict_of_ae h2, ae_restrict_of_ae h3] with w hw hw0 hw1
    have hw0' : 0 < w := lt_of_le_of_ne hw.1 (fun h => hw0 (by simpa using h.symm))
    have hw1' : w < 1 := lt_of_le_of_ne hw.2 (fun h => hw1 (by simpa using h))
    simp only [mem_preimage, mem_Iic, hw0', hw1', and_self, if_true]
    exact quant_iff (G y) (hmono y) (hrc y) (hbot y) (htop y) hw0' hw1' t
  rw [measure_congr (Filter.eventuallyEq_set.2 hae)]
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Iic (G y t) ∩ Icc (0:ℝ) 1 = Icc 0 (G y t) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1', h2', _⟩
      exact ⟨h2', h1'⟩
    · rintro ⟨h1', h2'⟩
      exact ⟨h2', h1', le_trans h2' (h1 y t)⟩
  rw [this, Real.volume_Icc, sub_zero]


lemma randomize {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (κ : ProbabilityTheory.Kernel ℝ E) [ProbabilityTheory.IsMarkovKernel κ] :
    ∃ h : ℝ → ℝ → E, Measurable (Function.uncurry h) ∧
      ∀ y, (volume.restrict (Icc (0:ℝ) 1)).map (h y) = κ y := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real E
  have : ProbabilityTheory.IsMarkovKernel (κ.map e) :=
    ProbabilityTheory.Kernel.IsMarkovKernel.map κ he.measurable
  set K : ProbabilityTheory.Kernel ℝ ℝ := κ.map e with hK
  obtain ⟨g, hgm, hg⟩ := quant_exists (fun y t => ProbabilityTheory.cdf (K y) t)
    (fun y => ProbabilityTheory.monotone_cdf (K y))
    (fun y t => (ProbabilityTheory.cdf (K y)).right_continuous t)
    (fun y => ProbabilityTheory.tendsto_cdf_atBot (K y))
    (fun y => ProbabilityTheory.tendsto_cdf_atTop (K y))
    (fun y t => ProbabilityTheory.cdf_le_one (K y) t)
    (fun t => by
      have : (fun y => ProbabilityTheory.cdf (K y) t) = fun y => (K y).real (Iic t) := by
        funext y
        exact ProbabilityTheory.cdf_eq_real (K y) t
      rw [this]
      exact (ProbabilityTheory.Kernel.measurable_coe K measurableSet_Iic).ennreal_toReal)
  have hlaw : ∀ y, (volume.restrict (Icc (0:ℝ) 1)).map (g y) = K y := by
    intro y
    have hgy : Measurable (g y) := hgm.comp (measurable_const.prodMk measurable_id)
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [hg y t, ProbabilityTheory.ofReal_cdf]
  set r : ℝ → E := Function.extend e id (fun _ => Classical.arbitrary E) with hr
  have hrm : Measurable r := he.measurable_extend measurable_id measurable_const
  have hre : ∀ x, r (e x) = x := fun x => he.injective.extend_apply id _ x
  refine ⟨fun y w => r (g y w), hrm.comp hgm, fun y => ?_⟩
  have hgy : Measurable (g y) := hgm.comp (measurable_const.prodMk measurable_id)
  have h1 : (fun w => r (g y w)) = r ∘ g y := rfl
  show Measure.map (fun w => r (g y w)) _ = κ y
  rw [h1, ← Measure.map_map hrm hgy, hlaw y, hK, ProbabilityTheory.Kernel.map_apply _ he.measurable,
    Measure.map_map hrm he.measurable]
  have : r ∘ e = id := funext hre
  rw [this, Measure.map_id]

theorem OMA.solution : type_of% @OMA.S_mo_277478.main := by
  intro n hn μ hμ
  classical
  have : Nonempty (Fin n → ℝ) := ⟨0⟩
  set S : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i with hS
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hρm : Measurable (fun x : Fin n → ℝ => (S x, x)) := hSm.prodMk measurable_id
  set ρ : Measure (ℝ × (Fin n → ℝ)) := μ.map (fun x => (S x, x)) with hρ
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hρm.aemeasurable
  have hfst : ρ.fst = μ.map S := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hρm]
    rfl
  set κ := ρ.condKernel with hκ
  have hdis : Measure.compProd ρ.fst κ = ρ := Measure.disintegrate ρ κ
  obtain ⟨h, hhm, hh⟩ := randomize κ
  set ν : Measure ℝ := μ.map S with hν
  set U : Measure ℝ := volume.restrict (Icc (0:ℝ) 1) with hU
  have hhy : ∀ y, Measurable (h y) := fun y => hhm.comp (measurable_const.prodMk measurable_id)
  have hsum : Measurable (fun p : ℝ × ℝ => ∑ i, h p.1 p.2 i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp hhm)
  refine ⟨fun y w => if ∑ i, h y w i = y then h y w else fun _ => y / n, ?_, ?_, ?_⟩
  · have : Function.uncurry (fun y w => if ∑ i, h y w i = y then h y w else fun _ : Fin n => y / n)
        = fun p : ℝ × ℝ => if ∑ i, h p.1 p.2 i = p.1 then h p.1 p.2 else fun _ => p.1 / n := rfl
    rw [this]
    exact Measurable.ite (measurableSet_eq_fun hsum measurable_fst) hhm
      (measurable_pi_lambda _ (fun _ => measurable_fst.div_const _))
  · intro y w
    by_cases hc : ∑ i, h y w i = y
    · simp only [hc, if_true]
    · simp only [hc, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  · -- almost everywhere the guard holds
    have hae1 : ∀ᵐ q ∂ρ, S q.2 = q.1 := by
      have hms : MeasurableSet {q : ℝ × (Fin n → ℝ) | S q.2 = q.1} :=
        measurableSet_eq_fun (hSm.comp measurable_snd) measurable_fst
      rw [hρ]
      exact (ae_map_iff hρm.aemeasurable hms).2 (ae_of_all _ fun x => rfl)
    rw [← hdis] at hae1
    have hae2 := Measure.ae_ae_of_ae_compProd hae1
    rw [hfst] at hae2
    have hae3 : ∀ᵐ p ∂(ν.prod U), ∑ i, h p.1 p.2 i = p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hsum measurable_fst)]
      filter_upwards [hae2] with y hy
      have : ∀ᵐ x ∂((U.map (h y))), S x = y := by rw [hh y]; exact hy
      exact ae_of_ae_map (hhy y).aemeasurable this
    set F : ℝ → ℝ → (Fin n → ℝ) := fun y w => if ∑ i, h y w i = y then h y w else fun _ => y / n with hF
    have hf_ae : Function.uncurry F =ᵐ[ν.prod U] Function.uncurry h := by
      filter_upwards [hae3] with p hp
      rcases p with ⟨y, w⟩
      have hp' : ∑ i, h y w i = y := hp
      simp only [hF, Function.uncurry_apply_pair, hp', if_true]
    rw [Measure.map_congr hf_ae]
    ext A hA
    rw [Measure.map_apply hhm hA, Measure.prod_apply (hhm hA)]
    have hk : ∀ y, U (Prod.mk y ⁻¹' (Function.uncurry h ⁻¹' A)) = κ y A := fun y => by
      have : Prod.mk y ⁻¹' (Function.uncurry h ⁻¹' A) = h y ⁻¹' A := rfl
      rw [this, ← Measure.map_apply (hhy y) hA, hh y]
    simp_rw [hk]
    have h2 := Measure.compProd_apply_prod (μ := ν) (κ := κ) MeasurableSet.univ hA
    rw [Measure.restrict_univ] at h2
    rw [← h2, ← hfst, hdis, hρ, Measure.map_apply hρm (MeasurableSet.univ.prod hA)]
    congr 1
    ext x
    simp
