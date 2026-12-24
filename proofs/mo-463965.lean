import OMAStatements.S_mo_463965

open OMA.S_mo_463965
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.P_mo_463965

theorem count_mono (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Monotone (count μ) := by
  intro a b hab
  exact ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono (Ioc_subset_Ioc_right hab))

theorem count_right (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (count μ) (Ici t) t := by
  have h : (⋂ u : Ioi t, Ioc (0 : ℝ) (u : ℝ)) = Ioc 0 t := by
    ext x
    simp only [mem_iInter, mem_Ioc]
    constructor
    · intro hx
      refine ⟨(hx ⟨t+1, by change t < t+1; linarith⟩).1, ?_⟩
      by_contra! hxt
      obtain ⟨y, hy, hy'⟩ := exists_between hxt
      exact (not_le_of_gt hy') (hx ⟨y, hy⟩).2
    · intro hx u
      exact ⟨hx.1, hx.2.trans u.property.le⟩
  have H := tendsto_measure_iInter_atBot (μ := μ)
    (s := fun u : Ioi t => Ioc (0 : ℝ) (u : ℝ))
    (fun _ => measurableSet_Ioc.nullMeasurableSet)
    (fun _ _ hab => Ioc_subset_Ioc_right hab)
    ⟨⟨t+1, by change t < t+1; linarith⟩, measure_Ioc_lt_top.ne⟩
  rw [h] at H
  have HH : Tendsto (fun u : Ioi t => count μ u.val) atBot (𝓝 (count μ t)) :=
    (ENNReal.tendsto_toReal measure_Ioc_lt_top.ne).comp H
  have H' : ContinuousWithinAt (count μ) (Ioi t) t :=
    (tendsto_comp_coe_Ioi_atBot (a := t)).mp HH
  have e : Ici t = insert t (Ioi t) := by
    ext x
    simp only [mem_Ici, mem_insert_iff, mem_Ioi]
    exact le_iff_eq_or_lt.trans (by rw [eq_comm])
  rw [e]
  exact H'.insert

theorem window_meas (t : ℝ) : MeasurableSet (jumpWindow t) := by
  refine measurableSet_Ioc.prod ?_
  exact (measurableSet_singleton (0 : ℝ)).compl.inter
    (continuous_abs.measurable (measurableSet_Iio (a := (1 : ℝ))))

theorem window_eq (N : Measure (ℝ × ℝ))
    (hN : ∀ᵐ p ∂N, p.2 = 1 / 2) (t : ℝ) :
    N (jumpWindow t) = Measure.map Prod.fst N (Ioc 0 t) := by
  rw [Measure.map_apply measurable_fst measurableSet_Ioc]
  apply measure_congr
  filter_upwards [hN] with p hp
  apply propext
  change p ∈ jumpWindow t ↔ p ∈ Prod.fst ⁻¹' Ioc 0 t
  simp only [jumpWindow, mem_prod, mem_setOf_eq, mem_preimage, hp]
  norm_num

theorem intensity_eq (t : ℝ) :
    intensity (jumpWindow t) = ENNReal.ofReal t := by
  rw [intensity, jumpWindow, Measure.prod_prod, Measure.dirac_apply_of_mem]
  · simp [Real.volume_Ioc]
  · norm_num

end OMA.P_mo_463965

open OMA.P_mo_463965

theorem OMA.solution : type_of% @OMA.S_mo_463965.main := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, ?_, ?_⟩
  · intro x
    unfold switch
    split <;> simp
  intro Ω m P hp F N hmark hlocal had
  let μ := fun ω => Measure.map Prod.fst (N ω)
  let X : ℝ → Ω → ℝ := fun _ _ => 0
  let Y : ℝ → Ω → ℝ := fun t ω => t + count (μ ω) t
  have hmono (ω : Ω) : Monotone (fun t => Y t ω) :=
    monotone_id.add (count_mono (μ ω))
  have hy0 (ω : Ω) : Y 0 ω = 0 := by simp [Y, count]
  have hxfeed (s : ℝ) (ω : Ω) : feedback X s ω = 0 := by
    unfold feedback switch
    exact if_neg (not_lt_of_ge ((monotone_const (c := (0 : ℝ))).leftLim_le (show s ≤ s from le_rfl)))
  have hypos (s : ℝ) (ω : Ω) (hs : 0 < s) : feedback Y s ω = 1 := by
    have hh := (hmono ω).le_leftLim (show s/2 < s by linarith)
    have hn : 0 ≤ count (μ ω) (s/2) := ENNReal.toReal_nonneg
    change s/2 + count (μ ω) (s/2) ≤ _ at hh
    unfold feedback switch
    rw [if_pos (by linarith)]
  have hyneg (s : ℝ) (ω : Ω) (hs : s ≤ 0) : feedback Y s ω = 0 := by
    have hh := (hmono ω).leftLim_le (y := 0) hs
    rw [hy0] at hh
    unfold feedback switch
    rw [if_neg (not_lt_of_ge hh)]
  have hdiff (ω : Ω) : X 1 ω < Y 1 ω := by
    change 0 < 1 + count (μ ω) 1
    have : 0 ≤ count (μ ω) 1 := ENNReal.toReal_nonneg
    linarith
  refine ⟨X, Y, ?_, ?_, hdiff, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro ω t
      exact ⟨continuousWithinAt_const, (monotone_const (c := (0 : ℝ))).tendsto_leftLim t⟩
    · intro t
      exact measurable_const
    · unfold IsStronglyPredictable
      rw [show Function.uncurry (fun t : ℝ≥0 => fun ω => feedback X t.val ω) =
        fun _ => (0 : ℝ) from funext (fun p => hxfeed p.1 p.2)]
      exact stronglyMeasurable_const
    · intro t ht ω
      simp [hxfeed, X, IntegrandsIntegrable, jumpIntegral]
  · refine ⟨hy0, ?_, ?_, ?_, ?_⟩
    · intro ω t
      exact ⟨continuousWithinAt_id.add (count_right (μ ω) t), (hmono ω).tendsto_leftLim t⟩
    · intro t
      have eq : (fun ω => count (μ ω) t.val) =
        fun ω => ((N ω) (Ioc 0 t.val ×ˢ univ)).toReal := by
        funext ω
        change (Measure.map Prod.fst (N ω) (Ioc 0 t.val)).toReal = _
        rw [Measure.map_apply measurable_fst measurableSet_Ioc]
        congr 2
        ext p
        simp
      exact measurable_const.add (eq ▸ had t)
    · unfold IsStronglyPredictable
      have eq : Function.uncurry (fun t : ℝ≥0 => fun ω => feedback Y t.val ω) =
        fun p => if p ∈ Ioi (0 : ℝ≥0) ×ˢ (univ : Set Ω) then (1 : ℝ) else 0 := by
        funext p
        by_cases h : 0 < p.1
        · simpa [Function.uncurry, h] using hypos p.1.val p.2 h
        · simpa [Function.uncurry, h] using hyneg p.1.val p.2 (le_of_not_gt h)
      rw [eq]
      exact (Measurable.ite (measurableSet_predictable_Ioi_prod (𝓕 := F) MeasurableSet.univ)
        measurable_const measurable_const).stronglyMeasurable
    · intro t ht ω
      have eq1 : EqOn (fun s => 2 * feedback Y s ω) (fun _ => (2 : ℝ)) (Ioc 0 t) :=
        fun s hs => by simp [hypos s ω hs.1]
      have eq2 : EqOn (fun p : ℝ × ℝ => feedback Y p.1 ω) (fun _ => (1 : ℝ)) (jumpWindow t) :=
        fun p hs => hypos p.1 ω hs.1.1
      have hn : N ω (jumpWindow t) ≠ ∞ := by
        rw [window_eq _ (hmark ω)]
        exact measure_Ioc_lt_top.ne
      have hi : intensity (jumpWindow t) ≠ ∞ := by rw [intensity_eq]; simp
      refine ⟨⟨(integrableOn_congr_fun eq1 measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne),
        (integrableOn_congr_fun eq2 (window_meas t)).2 (integrableOn_const hn),
        (integrableOn_congr_fun eq2 (window_meas t)).2 (integrableOn_const hi)⟩, ?_⟩
      unfold jumpIntegral
      rw [setIntegral_congr_fun measurableSet_Ioc eq1, setIntegral_congr_fun (window_meas t) eq2,
        setIntegral_congr_fun (window_meas t) eq2]
      simp [setIntegral_const, measureReal_def, Real.volume_Ioc, intensity_eq, window_eq _ (hmark ω),
        Y, count, μ, ENNReal.toReal_ofReal ht]
      ring
  · intro h
    have hf : ∀ᵐ ω ∂P, False := h.mono fun ω he => (ne_of_lt (hdiff ω)) he
    exact IsProbabilityMeasure.ne_zero P (by simpa using hf)
