import OMAStatements.S_mo_463965

open MeasureTheory Set Filter Topology OMA.S_mo_463965
open scoped ENNReal NNReal

namespace OMA.P_mo_463965

noncomputable section

private lemma count_mono (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : Monotone (count μ) := by
  intro s t h
  exact ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono (Ioc_subset_Ioc_right h))

private lemma count_right (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (count μ) (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have heq : (⋂ r > t, Ioc (0 : ℝ) r) = Ioc 0 t := by
    ext x
    constructor
    · intro hx
      simp only [mem_iInter] at hx
      refine ⟨(hx (t + 1) (by linarith)).1, ?_⟩
      by_contra! h
      obtain ⟨r, htr, hrx⟩ := exists_between h
      exact (not_le_of_gt hrx) (hx r htr).2
    · intro hx
      simp only [mem_iInter]
      exact fun r hr => ⟨hx.1, hx.2.trans hr.le⟩
  have hlim : Tendsto (fun r : ℝ => μ (Ioc 0 r)) (𝓝[>] t) (𝓝 (μ (Ioc 0 t))) := by
    simpa only [Function.comp_def, heq] using
      (tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => Ioc 0 r) (a := t)
        (fun _ _ => measurableSet_Ioc.nullMeasurableSet)
        (fun _ _ _ h => Ioc_subset_Ioc_right h) ⟨t + 1, by linarith, measure_Ioc_lt_top.ne⟩)
  exact (ENNReal.continuousAt_toReal measure_Ioc_lt_top.ne).tendsto.comp hlim

private lemma preimage_jumpWindow (t : ℝ) : mark ⁻¹' jumpWindow t = Ioc (0 : ℝ) t := by
  ext x
  simp only [jumpWindow, mem_preimage, mark, mem_prod, mem_ofPred_eq]
  norm_num

private lemma intensity_eq : intensity = Measure.map mark volume := Measure.prod_dirac (1 / 2 : ℝ)

private lemma jumpIntegral_time (μ : Measure ℝ) (q : ℝ → ℝ) (t : ℝ) :
    jumpIntegral (Measure.map mark μ) q t = (∫ s in Ioc 0 t, q s ∂μ) - (∫ s in Ioc 0 t, q s) := by
  have he : MeasurableEmbedding mark := measurableEmbedding_prod_mk_right _
  rw [jumpIntegral, intensity_eq, he.setIntegral_map, he.setIntegral_map, preimage_jumpWindow]
  rfl

private lemma feedback_zero {Ω : Type*} (s : ℝ) (ω : Ω) :
    feedback (fun _ _ => 0) s ω = 0 := by
  have h : Function.leftLim (fun _ : ℝ => (0 : ℝ)) s = 0 :=
    leftLim_eq_of_tendsto tendsto_const_nhds
  simp [feedback, h, switch]

private def rising {Ω : Type*} (μ : Ω → Measure ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  t + count (μ ω) t

private lemma rising_feedback_pos {Ω : Type*} (μ : Ω → Measure ℝ)
    (mfin : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (s : ℝ) (hs : 0 < s) (ω : Ω) :
    feedback (rising μ) s ω = 1 := by
  let _ := mfin ω
  have hm : Monotone (fun t => rising μ t ω) := monotone_id.add (count_mono (μ ω))
  have hp : 0 < rising μ (s / 2) ω :=
    add_pos_of_pos_of_nonneg (by linarith) ENNReal.toReal_nonneg
  have hl := hm.le_leftLim (show s / 2 < s by linarith)
  exact if_pos (hp.trans_le hl)

private lemma rising_feedback_zero {Ω : Type*} (μ : Ω → Measure ℝ) (ω : Ω) :
    feedback (rising μ) 0 ω = 0 := by
  have h : Tendsto (fun t => rising μ t ω) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine hid.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)] with t ht
    have ht' : t ≤ 0 := le_of_lt ht
    simp [rising, count, Ioc_eq_empty_of_le ht']
  simp [feedback, leftLim_eq_of_tendsto h, switch]

private lemma predictable_switch {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m) :
    IsStronglyPredictable F (fun (t : ℝ≥0) (_ : Ω) => if 0 < t then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold IsStronglyPredictable
  apply Measurable.stronglyMeasurable
  have hs : MeasurableSet (Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod (𝓕 := F) (i := 0) MeasurableSet.univ
  have hi : Measurable ((Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hs
  convert hi using 1
  ext p
  simp [Function.uncurry, indicator, mem_prod]

private lemma constant_integrals (μ : Measure ℝ) (q : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (c : ℝ)
    (hq : ∀ s ∈ Ioc 0 t, q s = c) :
    (∫ s in Ioc 0 t, 2 * q s) + jumpIntegral (Measure.map mark μ) q t =
      2 * c * t + (count μ t * c - t * c) := by
  have hvol : (volume : Measure ℝ).real (Ioc 0 t) = t := by
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
  have hd : (∫ s in Ioc 0 t, 2 * q s) = ∫ _ in Ioc 0 t, 2 * c :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [hq s hs]
  have hn : (∫ s in Ioc 0 t, q s ∂μ) = ∫ _ in Ioc 0 t, c ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc hq
  have hv : (∫ s in Ioc 0 t, q s) = ∫ _ in Ioc 0 t, c :=
    setIntegral_congr_fun measurableSet_Ioc hq
  rw [jumpIntegral_time, hd, hn, hv]
  simp only [setIntegral_const, hvol, count, measureReal_def, smul_eq_mul]
  ring

private lemma constant_integrable (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (q : ℝ → ℝ) (t c : ℝ) (hq : ∀ s ∈ Ioc 0 t, q s = c) :
    IntegrandsIntegrable (Measure.map mark μ) q t := by
  have he : MeasurableEmbedding mark := measurableEmbedding_prod_mk_right _
  have hq_const : EqOn (fun _ => c) q (Ioc 0 t) := fun s hs => (hq s hs).symm
  have integrable_drift : IntegrableOn (fun s => 2 * q s) (Ioc 0 t) :=
    (integrableOn_const (C := 2 * c) measure_Ioc_lt_top.ne).congr_fun
      (fun s hs => by rw [hq s hs]) measurableSet_Ioc
  have on_time (ρ : Measure ℝ) [IsLocallyFiniteMeasure ρ] : IntegrableOn q (Ioc 0 t) ρ :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun hq_const measurableSet_Ioc
  refine ⟨integrable_drift, ?_, ?_⟩
  · rw [he.integrableOn_map_iff, preimage_jumpWindow]
    exact on_time μ
  · rw [intensity_eq, he.integrableOn_map_iff, preimage_jumpWindow]
    exact on_time volume

private lemma map_mark_projection (N : Measure (ℝ × ℝ)) (hN : ∀ᵐ p ∂N, p.2 = 1 / 2) :
    Measure.map mark (Measure.map Prod.fst N) = N := by
  have he : MeasurableEmbedding mark := measurableEmbedding_prod_mk_right _
  calc
    Measure.map mark (Measure.map Prod.fst N) = Measure.map (mark ∘ Prod.fst) N :=
      Measure.map_map he.measurable measurable_fst
    _ = Measure.map id N := by
      apply Measure.map_congr
      filter_upwards [hN] with p hp
      exact Prod.ext rfl hp.symm
    _ = N := Measure.map_id

end

end OMA.P_mo_463965

open OMA.P_mo_463965

theorem OMA.solution : type_of% @OMA.S_mo_463965.main := by
  refine ⟨?_, ?_, ?_⟩
  · change Measurable ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator measurableSet_Ioi
  · intro x
    by_cases hx : 0 < x <;> simp [switch, hx]
  · intro Ω m P hP F N hmark hloc had
    let μ := fun ω => Measure.map Prod.fst (N ω)
    have hcount (t : ℝ≥0) (ω : Ω) : count (μ ω) t.val = ((N ω) (Ioc 0 t.val ×ˢ univ)).toReal := by
      have hpre : Prod.fst ⁻¹' Ioc (0 : ℝ) t.val = Ioc 0 t.val ×ˢ (univ : Set ℝ) := by
        ext p
        simp
      unfold count μ
      rw [Measure.map_apply measurable_fst measurableSet_Ioc, hpre]
    have had' : Adapted F (fun t ω => count (μ ω) t.val) := by
      simpa only [hcount] using had
    have horiginal (ω : Ω) : N ω = Measure.map mark (μ ω) :=
      (map_mark_projection (N ω) (hmark ω)).symm
    have hstrict (ω : Ω) : 0 < rising μ 1 ω :=
      add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg
    refine ⟨fun _ _ => 0, rising μ, ?_, ?_, hstrict, ?_⟩
    · refine ⟨fun _ => rfl, ?_, adapted_const F 0, ?_, ?_⟩
      · intro ω t
        exact ⟨continuousWithinAt_const,
          (show Monotone (fun _ : ℝ => (0 : ℝ)) from monotone_const).tendsto_leftLim t⟩
      · have he : (fun (t : ℝ≥0) (ω : Ω) => feedback (fun _ _ => 0) t.val ω) = fun _ _ => 0 := by
          funext t ω
          exact feedback_zero t.val ω
        rw [he]
        exact stronglyMeasurable_const
      · intro t ht ω
        let _ := hloc ω
        rw [horiginal ω]
        have hq (s : ℝ) (_ : s ∈ Ioc 0 t) : feedback (fun _ _ => 0) s ω = 0 :=
          feedback_zero s ω
        refine ⟨constant_integrable (μ ω) _ t 0 hq, ?_⟩
        rw [constant_integrals (μ ω) _ t ht 0 hq]
        ring
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ω
        simp [rising, count]
      · intro ω t
        let _ := hloc ω
        exact ⟨continuousWithinAt_id.add (count_right (μ ω) t),
          (monotone_id.add (count_mono (μ ω))).tendsto_leftLim t⟩
      · exact (adapted_const' F fun t : ℝ≥0 => t.val).add had'
      · convert predictable_switch F using 1
        funext t ω
        rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h | h
        · have he : t = 0 := h.symm
          subst t
          simp [rising_feedback_zero μ ω]
        · simpa [h] using rising_feedback_pos μ hloc t.val h ω
      · intro t ht ω
        let _ := hloc ω
        rw [horiginal ω]
        have hq (s : ℝ) (hs : s ∈ Ioc 0 t) : feedback (rising μ) s ω = 1 :=
          rising_feedback_pos μ hloc s hs.1 ω
        refine ⟨constant_integrable (μ ω) _ t 1 hq, ?_⟩
        rw [constant_integrals (μ ω) _ t ht 1 hq]
        unfold rising
        ring
    · intro heq
      obtain ⟨ω, hω⟩ := heq.exists
      exact (ne_of_lt (hstrict ω)) hω
