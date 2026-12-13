import OMAStatements.S_mo_149930

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-!
Independent monotone time changes of Brownian motion give martingale laws. An interval of
uniformly distributed ramp start times gives the clock marginal masses at zero and one and
a uniform component in between. Constant clocks compensate for the change in the uniform
component as the ramps shrink. The resulting path laws fail tightness because each ramp can
traverse the full Brownian path in a vanishingly short time.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace OMA.Mo149930
open OMA.S_mo_149930

noncomputable section

private abbrev Clock := C(unitInterval, unitInterval)
local instance : MeasurableSpace Clock := borel Clock
local instance : BorelSpace Clock := ⟨rfl⟩

private abbrev clamp : ℝ → unitInterval := projIcc 0 1 zero_le_one

private def clockEval (t : unitInterval) (c : Clock) : unitInterval := c t

private lemma continuous_clockEval (t : unitInterval) : Continuous (clockEval t) :=
  continuous_eval_const t

private def ramp (e x : ℝ) : Clock :=
  ⟨fun t => clamp (((t : ℝ) + x) / e),
    continuous_projIcc.comp ((continuous_subtype_val.add_const x).div_const e)⟩

private lemma ramp_continuous (e : ℝ) : Continuous (ramp e) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
    (((continuous_subtype_val.comp continuous_snd).add continuous_fst).div_const e)

private def flat (x : ℝ) : Clock := ContinuousMap.const _ (clamp x)

private lemma flat_continuous : Continuous flat := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_fst

private def clockInput (e : ℝ) : Measure Clock :=
  (1 / 2 : ℝ≥0∞) • ((volume.restrict (Ioc (-1 : ℝ) e)).map (ramp e) +
    ENNReal.ofReal (1 - e) • (volume.restrict (Ioc (0 : ℝ) 1)).map flat)

private def uniformClock : Measure unitInterval :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map clamp

private lemma clockInput_prob {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    IsProbabilityMeasure (clockInput e) := by
  constructor
  simp only [clockInput, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.map_apply (ramp_continuous e).measurable MeasurableSet.univ,
    Measure.map_apply flat_continuous.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show e - -1 + (1 - e) = 2 by ring]
  simpa only [one_div, ENNReal.ofReal_ofNat] using
    ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)

private lemma restrict_Ioc_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Ioc a c) = volume.restrict (Ioc a b) + volume.restrict (Ioc b c) := by
  have hd : Disjoint (Ioc a b) (Ioc b c) := by
    refine disjoint_left.2 ?_
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  rw [← Measure.restrict_union hd measurableSet_Ioc]
  rw [Ioc_union_Ioc_eq_Ioc hab hbc]

private lemma affine_volume {e : ℝ} (he : 0 < e) (t : ℝ) :
    (volume.restrict (Ioc (-t) (e - t))).map (fun x => (t + x) / e) =
      ENNReal.ofReal e • volume.restrict (Ioc 0 1) := by
  let f : ℝ → ℝ := fun x => (t + x) / e
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hpre : f ⁻¹' Ioc 0 1 = Ioc (-t) (e - t) := by
    ext x
    simp only [mem_preimage, mem_Ioc, f, lt_div_iff₀ he, div_le_iff₀ he, zero_mul,
      one_mul]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  change (volume.restrict _).map f = _
  rw [← hpre, ← Measure.restrict_map hf measurableSet_Ioc]
  have hmap : volume.map f = ENNReal.ofReal e • (volume : Measure ℝ) := by
    rw [show f = (fun x : ℝ => e⁻¹ * x) ∘ (fun x : ℝ => t + x) by
      ext x; simp [f, div_eq_mul_inv, mul_comm]]
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_add_left (volume : Measure ℝ) t).map_eq,
      Real.map_volume_mul_left (inv_ne_zero he.ne')]
    simp [abs_of_pos he]
  rw [hmap, Measure.restrict_smul]

private lemma ramp_marginal {e : ℝ} (he : 0 < e) (t : unitInterval) :
    ((volume.restrict (Ioc (-1 : ℝ) e)).map (ramp e)).map (clockEval t) =
      ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac 0 +
      ENNReal.ofReal e • uniformClock +
      ENNReal.ofReal (t : ℝ) • Measure.dirac 1 := by
  let a : ℝ := t
  have ha₀ : 0 ≤ a := t.2.1
  have ha₁ : a ≤ 1 := t.2.2
  rw [Measure.map_map (continuous_clockEval t).measurable (ramp_continuous e).measurable]
  have hf : Measurable (fun x : ℝ => clamp ((a + x) / e)) := by
    exact continuous_projIcc.measurable.comp (by fun_prop)
  change (volume.restrict (Ioc (-1 : ℝ) e)).map (fun x => clamp ((a + x) / e)) = _
  rw [restrict_Ioc_split (b := e - a) (by linarith) (by linarith),
    restrict_Ioc_split (a := -1) (b := -a) (by linarith) (by linarith)]
  simp only [Measure.map_add _ _ hf]
  have hleft : (fun x : ℝ => clamp ((a + x) / e)) =ᵐ[volume.restrict (Ioc (-1) (-a))]
      fun _ => (0 : unitInterval) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact projIcc_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) he.le)
  have hright : (fun x : ℝ => clamp ((a + x) / e)) =ᵐ[volume.restrict (Ioc (e - a) e)]
      fun _ => (1 : unitInterval) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact projIcc_eq_one.mpr ((le_div_iff₀ he).mpr (by linarith [hx.1]))
  rw [Measure.map_congr hleft, Measure.map_congr hright, Measure.map_const, Measure.map_const]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, add_comm (-a) 1]
  rw [show 1 + -a = 1 - a by ring, show e - (e - a) = a by ring]
  congr 2
  change (volume.restrict (Ioc (-a) (e - a))).map
    (clamp ∘ fun x => (a + x) / e) = _
  rw [← Measure.map_map (show Measurable clamp from continuous_projIcc.measurable) (by fun_prop),
    affine_volume he a, Measure.map_smul]
  rfl

private def clockMarginal (t : unitInterval) : Measure unitInterval :=
  (1 / 2 : ℝ≥0∞) • (ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac 0 +
    uniformClock + ENNReal.ofReal (t : ℝ) • Measure.dirac 1)

private lemma clockInput_map {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (t : unitInterval) :
    (clockInput e).map (clockEval t) = clockMarginal t := by
  rw [clockInput, Measure.map_smul, Measure.map_add _ _ (continuous_clockEval t).measurable,
    ramp_marginal he, Measure.map_smul,
    Measure.map_map (continuous_clockEval t).measurable flat_continuous.measurable]
  change (1 / 2 : ℝ≥0∞) • (_ + ENNReal.ofReal (1 - e) • uniformClock) = _
  unfold clockMarginal
  congr 1
  rw [add_right_comm, add_assoc (_ • Measure.dirac _), ← add_smul,
    ← ENNReal.ofReal_add he.le (sub_nonneg.mpr he₁), add_sub_cancel, ENNReal.ofReal_one, one_smul]

private lemma clockInput_mono {e : ℝ} (he : 0 < e) :
    ∀ᵐ c : Clock ∂clockInput e, Monotone (fun t => c t) := by
  have hm : MeasurableSet {c : Clock | Monotone (fun t => c t)} := by
    refine (isClosed_iInter fun (s : unitInterval) => isClosed_iInter fun (t : unitInterval) =>
      isClosed_iInter fun (_ : s ≤ t) =>
        isClosed_le (continuous_clockEval s) (continuous_clockEval t)).measurableSet.congr ?_
    ext c
    simp only [mem_iInter, mem_ofPred_eq, Monotone, clockEval]
  unfold clockInput
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  constructor
  · apply (ae_map_iff (ramp_continuous e).measurable.aemeasurable hm).2
    refine ae_of_all _ fun x s t hst => ?_
    exact monotone_projIcc (zero_le_one : (0 : ℝ) ≤ 1) (div_le_div_of_nonneg_right
      (add_le_add_left (show (s : ℝ) ≤ t from hst) x) he.le)
  · refine Measure.ae_smul_measure ?_ _
    apply (ae_map_iff flat_continuous.measurable.aemeasurable hm).2
    exact ae_of_all _ fun _ _ _ _ => le_rfl

private def runClock (p : Clock × Path) : Path := p.2.comp p.1

private lemma runClock_continuous : Continuous runClock := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
    ((continuous_snd.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private lemma coord_continuous (t : unitInterval) : Continuous (coord t) :=
  continuous_eval_const t

private abbrev pathFiltration :=
  Filtration.natural coord (fun t => (coord_continuous t).stronglyMeasurable)

private lemma martingale_of_integrals {W : Measure Path} [IsFiniteMeasure W]
    (hI : ∀ t, Integrable (coord t) W)
    (h : ∀ s t, s ≤ t → ∀ A, MeasurableSet[pathFiltration s] A →
      ∫ w in A, coord s w ∂W = ∫ w in A, coord t w ∂W) :
    Martingale coord pathFiltration W := by
  have ha := Filtration.stronglyAdapted_natural (u := coord)
    (fun t => (coord_continuous t).stronglyMeasurable)
  refine ⟨ha, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) (hI t)
    (fun _ _ _ => (hI s).integrableOn) (fun A hA _ => h s t hst A hA)
    (ha s).aestronglyMeasurable).symm

private lemma runClock_past (s : unitInterval) {A : Set Path}
    (hA : MeasurableSet[pathFiltration s] A)
    {c : Clock} (hc : Monotone (fun t => c t)) :
    MeasurableSet[pathFiltration (c s)] ((fun w => runClock (c, w)) ⁻¹' A) := by
  rw [Filtration.natural_eq_comap] at hA ⊢
  obtain ⟨B, hB, rfl⟩ := hA
  let f (z : Iic (c s) → ℝ) (r : Iic s) : ℝ := z ⟨c r, hc r.2⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact ⟨f ⁻¹' B, hB.preimage hf, rfl⟩

private def timeChanged (W : ProbabilityMeasure Path) (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ProbabilityMeasure Path := by
  letI := clockInput_prob he he₁
  exact ProbabilityMeasure.map ⟨(clockInput e).prod W.toMeasure, inferInstance⟩
    runClock_continuous.measurable.aemeasurable

private lemma timeChanged_martingale (W : ProbabilityMeasure Path)
    (hW : Martingale coord pathFiltration W.toMeasure)
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hBound : ∀ t, ∫⁻ w, ‖coord t w‖ₑ ∂W.toMeasure ≤ M)
    {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    Martingale coord pathFiltration (timeChanged W e he he₁).toMeasure := by
  let := clockInput_prob he he₁
  let R := (clockInput e).prod W.toMeasure
  have hmeas (t : unitInterval) : Measurable (coord t ∘ runClock) :=
    (coord_continuous t).measurable.comp runClock_continuous.measurable
  have hint (t : unitInterval) : Integrable (coord t ∘ runClock) R := by
    refine ⟨(hmeas t).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [lintegral_prod _ (hmeas t).enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : Clock, M ∂clockInput e := lintegral_mono fun c => hBound (c t)
      _ < ∞ := by simpa using hM.lt_top
  change Martingale coord pathFiltration (R.map runClock)
  apply martingale_of_integrals
  · intro t
    exact (integrable_map_measure (coord_continuous t).measurable.aestronglyMeasurable
      runClock_continuous.measurable.aemeasurable).2 (hint t)
  intro s t hst A hA
  have hAm := pathFiltration.le s A hA
  have hpre := hAm.preimage runClock_continuous.measurable
  have hsplit (r : unitInterval) :
      ∫ w in A, coord r w ∂(R.map runClock) =
        ∫ c, ∫ w in (fun w => runClock (c, w)) ⁻¹' A, coord (c r) w ∂W.toMeasure
          ∂clockInput e := by
    rw [← integral_indicator hAm, integral_map runClock_continuous.measurable.aemeasurable
      ((coord_continuous r).measurable.indicator hAm).aestronglyMeasurable]
    change integral R ((runClock ⁻¹' A).indicator (coord r ∘ runClock)) = _
    rw [integral_prod _ ((hint r).indicator hpre)]
    apply integral_congr_ae
    refine ae_of_all _ fun c => ?_
    have hcm : MeasurableSet ((fun w => runClock (c, w)) ⁻¹' A) :=
      hAm.preimage (runClock_continuous.measurable.comp (measurable_const.prodMk measurable_id))
    dsimp only
    rw [← integral_indicator hcm]
    rfl
  rw [hsplit s, hsplit t]
  apply integral_congr_ae
  filter_upwards [clockInput_mono he] with c hc
  exact hW.setIntegral_eq (hc hst) (runClock_past s hA hc)

private lemma timeChanged_marginal (W : ProbabilityMeasure Path) {e : ℝ}
    (he : 0 < e) (he₁ : e ≤ 1) (t : unitInterval) :
    (timeChanged W e he he₁).toMeasure.map (coord t) =
      ((clockMarginal t).prod W.toMeasure).map (fun p : unitInterval × Path => p.2 p.1) := by
  let := clockInput_prob he he₁
  change (((clockInput e).prod W.toMeasure).map runClock).map (coord t) = _
  have hp := Measure.map_prod_map (clockInput e) W.toMeasure
    (continuous_clockEval t).measurable (measurable_id (α := Path))
  rw [Measure.map_id, clockInput_map he he₁] at hp
  have hm : Measurable (fun p : unitInterval × Path => p.2 p.1) :=
    (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).measurable
  rw [Measure.map_map (coord_continuous t).measurable runClock_continuous.measurable,
    hp, Measure.map_map hm ((continuous_clockEval t).measurable.prodMap measurable_id)]
  rfl

private def fastClocks (e : ℝ) : Set Clock := ramp e '' Icc (e - 1) 0

private lemma fastClocks_compact (e : ℝ) : IsCompact (fastClocks e) :=
  isCompact_Icc.image (ramp_continuous e)

private lemma fastClocks_mass {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1/2) :
    (1 / 4 : ℝ≥0∞) ≤ clockInput e (fastClocks e) := by
  have hA := (fastClocks_compact e).isClosed.measurableSet
  have hsub : Ioc (e - 1) 0 ⊆ (ramp e ⁻¹' fastClocks e) ∩ Ioc (-1) e := by
    intro x hx
    exact ⟨⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩, ⟨by linarith [hx.1], hx.2.trans he.le⟩⟩
  have hmass : ENNReal.ofReal (1 - e) ≤
      ((volume.restrict (Ioc (-1 : ℝ) e)).map (ramp e)) (fastClocks e) := by
    rw [Measure.map_apply (ramp_continuous e).measurable hA,
      Measure.restrict_apply (hA.preimage (ramp_continuous e).measurable),
      ← show volume (Ioc (e - 1) 0) = ENNReal.ofReal (1 - e) by
        rw [Real.volume_Ioc]; congr 1; ring]
    exact measure_mono hsub
  calc
    (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1/2 : ℝ) := by
      have h₂ : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h₂, ← ENNReal.ofReal_mul (by norm_num),
        show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    _ ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 - e) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    _ ≤ _ := by
      simp only [clockInput, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
      exact mul_le_mul' le_rfl (hmass.trans le_self_add)

private lemma fastClocks_endpoints {e : ℝ} (he : 0 < e) {c : Clock} (hc : c ∈ fastClocks e) :
    ∃ s t : unitInterval, dist s t = e ∧ c s = 0 ∧ c t = 1 := by
  obtain ⟨x, hx, rfl⟩ := hc
  let s : unitInterval := ⟨-x, by constructor <;> linarith [hx.1, hx.2]⟩
  let t : unitInterval := ⟨e - x, by constructor <;> linarith [hx.1, hx.2]⟩
  refine ⟨s, t, ?_, ?_, ?_⟩
  · change |(-x) - (e - x)| = e
    rw [show -x - (e - x) = -e by ring, abs_neg, abs_of_pos he]
  · change clamp ((-x + x) / e) = 0
    simp
  · change clamp ((e - x + x) / e) = 1
    rw [sub_add_cancel, div_self he.ne']
    simp

private def endpointEvent (a : ℝ) : Set Path := {w | a ≤ dist (w 0) (w 1)}

private lemma endpointEvent_measurable (a : ℝ) : MeasurableSet (endpointEvent a) :=
  (isClosed_le continuous_const ((coord_continuous 0).dist (coord_continuous 1))).measurableSet

private lemma counterexample (W : ProbabilityMeasure Path)
    (hW : Martingale coord pathFiltration W.toMeasure)
    {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hBound : ∀ t, ∫⁻ w, ‖coord t w‖ₑ ∂W.toMeasure ≤ M)
    {a : ℝ} (ha : 0 < a) (haW : 0 < W.toMeasure (endpointEvent a)) :
    ∃ μ : unitInterval → ProbabilityMeasure ℝ, (laws μ).Nonempty ∧ ¬ IsCompact (laws μ) := by
  let μ (t : unitInterval) : ProbabilityMeasure ℝ :=
    ProbabilityMeasure.map (timeChanged W (1/2) (by norm_num) (by norm_num))
      (coord_continuous t).measurable.aemeasurable
  have hmem {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) : timeChanged W e he he₁ ∈ laws μ := by
    refine ⟨timeChanged_martingale W hW hM hBound he he₁, fun t => ?_⟩
    change (timeChanged W e he he₁).toMeasure.map (coord t) =
      (timeChanged W (1/2) (by norm_num) (by norm_num)).toMeasure.map (coord t)
    rw [timeChanged_marginal W he he₁, timeChanged_marginal]
  refine ⟨μ, ⟨_, hmem (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩, ?_⟩
  intro hcompact
  have htight := isTightMeasureSet_of_isCompact_closure hcompact.closure
  let m := (1 / 4 : ℝ≥0∞) * W.toMeasure (endpointEvent a)
  have hm : 0 < m := by
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩) haW.ne')
  have hmfin : m ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have hhalf : m / 2 < m := by
    exact ENNReal.half_lt_self hm.ne' hmfin
  obtain ⟨K, hK, hKl⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (m / 2) (ENNReal.div_pos hm.ne' (by norm_num))
  have hu : UniformContinuousOn (fun p : Path × unitInterval => p.1 p.2) (K ×ˢ univ) :=
    (hK.prod isCompact_univ).uniformContinuousOn_of_continuous continuous_eval.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu a ha
  let e := min (δ / 2) (1 / 2)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1/2 := min_le_right _ _
  have heδ : e < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have he₂ : e ≤ 1 := he₁.trans (by norm_num)
  let := clockInput_prob he he₂
  have hsub : fastClocks e ×ˢ endpointEvent a ⊆ runClock ⁻¹' Kᶜ := by
    rintro ⟨c, w⟩ ⟨hc, hw⟩ hwK
    obtain ⟨s, t, hst, hs, ht⟩ := fastClocks_endpoints he hc
    have hdist : dist (runClock (c, w), s) (runClock (c, w), t) < δ := by
      rw [Prod.dist_eq, dist_self, hst, max_eq_right he.le]
      exact heδ
    have hsmall := hmod (runClock (c, w), s) ⟨hwK, mem_univ _⟩
      (runClock (c, w), t) ⟨hwK, mem_univ _⟩ hdist
    exact (not_lt_of_ge hw) (by simpa [runClock, hs, ht] using hsmall)
  have hlower : m ≤ (timeChanged W e he he₂).toMeasure Kᶜ := calc
    m ≤ clockInput e (fastClocks e) * W.toMeasure (endpointEvent a) :=
      mul_le_mul' (fastClocks_mass he he₁) le_rfl
    _ = ((clockInput e).prod W.toMeasure) (fastClocks e ×ˢ endpointEvent a) :=
      (Measure.prod_prod _ _).symm
    _ ≤ _ := by
      change _ ≤ (((clockInput e).prod W.toMeasure).map runClock) Kᶜ
      rw [Measure.map_apply runClock_continuous.measurable hK.isClosed.measurableSet.compl]
      exact measure_mono hsub
  exact (not_le_of_gt hhalf) (hlower.trans (hKl _ ⟨_, hmem he he₂, rfl⟩))

/-!
The Gaussian finite-dimensional laws give a probability measure on the compact product of extended
real lines. The fourth-moment estimate on nested grids gives a continuous modification on the unit
interval.
-/

open ProbabilityTheory.BrownianReal

private abbrev Sample := ℝ≥0 → EReal
local instance : MeasurableSpace Sample := borel Sample
local instance : BorelSpace Sample := ⟨rfl⟩

private def extended (I : Finset ℝ≥0) (x : I → ℝ) (i : I) : EReal := x i

private lemma continuous_extended (I : Finset ℝ≥0) : Continuous (extended I) :=
  continuous_pi fun i => continuous_coe_real_ereal.comp (continuous_apply i)

private def finiteLaw (I : Finset ℝ≥0) : ProbabilityMeasure (I → EReal) :=
  ProbabilityMeasure.map ⟨projectiveFamily I, inferInstance⟩
    (continuous_extended I).measurable.aemeasurable

private def restriction (I : Finset ℝ≥0) (w : Sample) : I → EReal := fun i => w i

private lemma continuous_restriction (I : Finset ℝ≥0) : Continuous (restriction I) :=
  continuous_pi fun i => continuous_apply (i : ℝ≥0)

private def cylinders (I : Finset ℝ≥0) : Set (ProbabilityMeasure Sample) :=
  {P | P.map (continuous_restriction I).measurable.aemeasurable = finiteLaw I}

private lemma cylinders_closed (I : Finset ℝ≥0) : IsClosed (cylinders I) :=
  isClosed_eq (ProbabilityMeasure.continuous_map (continuous_restriction I)) continuous_const

private lemma cylinders_nonempty (I : Finset ℝ≥0) : (cylinders I).Nonempty := by
  classical
  let f (x : I → ℝ) (i : ℝ≥0) : EReal := if hi : i ∈ I then x ⟨i, hi⟩ else 0
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ I
    · simp only [f, dif_pos hi]
      exact continuous_coe_real_ereal.comp (continuous_apply (⟨i, hi⟩ : I))
    · simpa only [f, dif_neg hi] using (continuous_const : Continuous fun _ : I → ℝ => (0 : EReal))
  refine ⟨ProbabilityMeasure.map ⟨projectiveFamily I, inferInstance⟩
    hf.measurable.aemeasurable, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((projectiveFamily I).map f).map (restriction I) = (projectiveFamily I).map (extended I)
  rw [Measure.map_map (continuous_restriction I).measurable hf.measurable]
  congr 1
  funext x i
  simp [f, restriction, extended]

private lemma cylinders_mono {I J : Finset ℝ≥0} (hIJ : I ⊆ J) :
    cylinders J ⊆ cylinders I := by
  intro P hP
  let f : (J → EReal) → (I → EReal) := Finset.restrict₂ (π := fun _ => _) hIJ
  have hf : Measurable f := Finset.measurable_restrict₂ _
  have hP' : P.toMeasure.map (restriction J) = (projectiveFamily J).map (extended J) :=
    congrArg ProbabilityMeasure.toMeasure hP
  apply ProbabilityMeasure.toMeasure_injective
  change P.toMeasure.map (restriction I) = (projectiveFamily I).map (extended I)
  -- Restricting the grid commutes with the inclusion of real coordinates.
  calc
    _ = (P.toMeasure.map (restriction J)).map f :=
      (Measure.map_map hf (continuous_restriction J).measurable).symm
    _ = ((projectiveFamily J).map (extended J)).map f := by rw [hP']
    _ = ((projectiveFamily J).map (Finset.restrict₂ (π := fun _ => _) hIJ)).map (extended I) := by
      rw [Measure.map_map hf (continuous_extended J).measurable,
        Measure.map_map (continuous_extended I).measurable (Finset.measurable_restrict₂ _)]
      rfl
    _ = _ := by rw [(measurePreserving_restrict_projectiveFamily hIJ).map_eq]

private def rawBrownian (t : ℝ≥0) (w : Sample) : ℝ := (w t).toReal

private lemma rawBrownian_measurable (t : ℝ≥0) : Measurable (rawBrownian t) :=
  measurable_ereal_toReal.comp (continuous_apply t).measurable

private lemma preBrownian_exists :
    ∃ P : ProbabilityMeasure Sample, IsPreBrownianReal rawBrownian P.toMeasure := by
  classical
  have hd : Directed (fun A B : Set (ProbabilityMeasure Sample) => A ⊇ B) cylinders :=
    fun I J => ⟨I ∪ J, cylinders_mono Finset.subset_union_left,
      cylinders_mono Finset.subset_union_right⟩
  obtain ⟨P, hP⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    cylinders hd cylinders_nonempty (fun I => (cylinders_closed I).isCompact) cylinders_closed
  refine ⟨P, ⟨fun I => ?_⟩⟩
  have hPI : P.toMeasure.map (restriction I) = (projectiveFamily I).map (extended I) :=
    congrArg ProbabilityMeasure.toMeasure (mem_iInter.mp hP I)
  let f (x : I → EReal) (i : I) : ℝ := (x i).toReal
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    measurable_ereal_toReal.comp (measurable_pi_apply i)
  refine ⟨(measurable_pi_lambda _ fun i : I => rawBrownian_measurable i).aemeasurable, ?_⟩
  change P.toMeasure.map (f ∘ restriction I) = projectiveFamily I
  rw [← Measure.map_map hf (continuous_restriction I).measurable, hPI,
    Measure.map_map hf (continuous_extended I).measurable]
  have hid : f ∘ extended I = id := by funext x i; exact EReal.toReal_coe _
  rw [hid, Measure.map_id]

private def fourthMoment : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 1

private lemma fourthMoment_ne_top : fourthMoment ≠ ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).integrable_enorm_pow'
  have h' : Integrable (fun x : ℝ => ‖x‖ₑ ^ (4 : ℕ)) (gaussianReal 0 1) := by
    simpa using h
  exact (hasFiniteIntegral_iff_enorm.mp h'.2).ne

private lemma gaussian_scale (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact Subtype.ext (Real.sq_sqrt v.2)

private lemma gaussian_fourth (v : ℝ≥0) :
    ∫⁻ x : ℝ, ‖x‖ₑ ^ (4 : ℕ) ∂gaussianReal 0 v = (v : ℝ≥0∞)^2 * fourthMoment := by
  rw [← gaussian_scale v, lintegral_map (by fun_prop) (by fun_prop)]
  have hsqrt : ‖Real.sqrt v‖ₑ ^ (4 : ℕ) = (v : ℝ≥0∞)^2 := by
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rw [show (Real.sqrt (v : ℝ)) ^ 4 = ((v : ℝ)) ^ 2 by
      calc
        _ = ((Real.sqrt (v : ℝ)) ^ 2)^2 := by ring
        _ = _ := congrArg (fun r : ℝ => r ^ 2) (Real.sq_sqrt v.2)]
    simp
  simp_rw [enorm_mul, mul_pow, hsqrt,
    lintegral_const_mul _ (by fun_prop : Measurable fun x : ℝ => ‖x‖ₑ ^ (4 : ℕ))]
  rfl

private def gridTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (32 : ℝ≥0)^n

private def timeNN (t : unitInterval) : ℝ≥0 := ⟨t, t.2.1⟩

private def gridIndex (n : ℕ) (t : unitInterval) : ℕ := ⌊(32 : ℝ)^n * (t : ℝ)⌋₊

private def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n

private lemma gridIndex_le (n : ℕ) (t : unitInterval) : gridIndex n t ≤ 32^n := by
  unfold gridIndex
  exact (Nat.floor_mono (show (32 : ℝ)^n * (t : ℝ) ≤ ((32^n : ℕ) : ℝ) by
    push_cast; simpa using mul_le_mul_of_nonneg_left t.2.2 (by positivity : 0 ≤ (32 : ℝ)^n))).trans
    (Nat.floor_natCast (R := ℝ) (32^n)).le

private lemma gridTime_refine (n k : ℕ) : gridTime (n + 1) (32*k) = gridTime n k := by
  apply Subtype.ext
  change ((32*k : ℕ) : ℝ) / (32 : ℝ)^(n+1) = (k : ℝ) / (32 : ℝ)^n
  push_cast
  rw [pow_succ]
  field_simp

private lemma gridIndex_refine (n : ℕ) (t : unitInterval) :
    32 * gridIndex n t ≤ gridIndex (n+1) t ∧
      gridIndex (n+1) t ≤ 32 * gridIndex n t + 32 := by
  let x : ℝ := (32 : ℝ)^n * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) t.2.1
  have hs : (32 : ℝ)^(n+1) * (t : ℝ) = 32 * x := by rw [pow_succ]; dsimp [x]; ring
  change 32 * ⌊x⌋₊ ≤ ⌊_⌋₊ ∧ ⌊_⌋₊ ≤ 32 * ⌊x⌋₊ + 32
  rw [hs, Nat.le_floor_iff (by positivity)]
  constructor
  · push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num)
  · apply Nat.le_of_lt
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one x]

private lemma gridIndex_close (n : ℕ) {s t : unitInterval} (hst : s ≤ t)
    (hd : dist s t < ((32 : ℝ)^n)⁻¹) :
    gridIndex n s ≤ gridIndex n t ∧ gridIndex n t ≤ gridIndex n s + 1 := by
  let x : ℝ := (32 : ℝ)^n
  have hx : 0 < x := by dsimp [x]; positivity
  have hst' : (s : ℝ) ≤ t := hst
  have hs : 0 ≤ x * (s : ℝ) := mul_nonneg hx.le s.2.1
  have ht : 0 ≤ x * (t : ℝ) := mul_nonneg hx.le t.2.1
  have hgap : x * (t : ℝ) < x * (s : ℝ) + 1 := by
    change |(s : ℝ) - (t : ℝ)| < x⁻¹ at hd
    rw [abs_of_nonpos (sub_nonpos.mpr hst'), neg_sub] at hd
    have hmul := (lt_div_iff₀ hx).mp (show (t : ℝ) - s < 1 / x by simpa [one_div] using hd)
    linarith [sub_mul (t : ℝ) (s : ℝ) x, mul_comm x (t : ℝ), mul_comm x (s : ℝ)]
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hst' hx.le), ?_⟩
  apply Nat.lt_succ_iff.mp
  change ⌊x * (t : ℝ)⌋₊ < (⌊x * (s : ℝ)⌋₊ + 1).succ
  rw [Nat.floor_lt ht]
  push_cast
  linarith [Nat.lt_floor_add_one (x * (s : ℝ)), hgap]

private lemma gridTime_adjacent (n k : ℕ) :
    (nndist (gridTime n k) (gridTime n (k+1)) : ℝ) = (1/32 : ℝ)^n := by
  change |(k : ℝ) / (32 : ℝ)^n - ((k+1 : ℕ) : ℝ) / (32 : ℝ)^n| = _
  push_cast
  rw [← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one,
    abs_of_pos (by positivity : 0 < (32 : ℝ)^n), div_pow, one_pow]

private lemma gridTime_error (n : ℕ) (t : unitInterval) :
    (nndist (gridTime n (gridIndex n t)) (timeNN t) : ℝ) ≤ (1/32 : ℝ)^n := by
  let x : ℝ := (32 : ℝ)^n
  have hx : 0 < x := by dsimp [x]; positivity
  have hxt : 0 ≤ x * (t : ℝ) := mul_nonneg hx.le t.2.1
  change |(⌊x * (t : ℝ)⌋₊ : ℝ) / x - (t : ℝ)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hx).mpr (by
    exact (Nat.floor_le hxt).trans_eq (mul_comm _ _)))), neg_sub, div_pow, one_pow]
  change (t : ℝ) - (⌊x * (t : ℝ)⌋₊ : ℝ) / x ≤ 1 / x
  have ht := Nat.lt_floor_add_one (x * (t : ℝ))
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hx, mul_comm]
  exact ht.le.trans_eq (add_comm _ _)

private lemma increment_measure {P : Measure Sample} (hB : IsPreBrownianReal rawBrownian P)
    (n : ℕ) {s t : ℝ≥0} (hst : (nndist s t : ℝ) ≤ (1/32 : ℝ)^n) :
    P {w | scale n ≤ dist (rawBrownian s w) (rawBrownian t w)} ≤
      fourthMoment * ENNReal.ofReal ((1/64 : ℝ)^n) := by
  let f (w : Sample) : ℝ≥0∞ := ‖rawBrownian s w - rawBrownian t w‖ₑ ^ (4 : ℕ)
  let d := ENNReal.ofReal (scale n ^ 4)
  have hdpos : 0 < scale n ^ 4 := by unfold scale; positivity
  have hf : Measurable f := ((rawBrownian_measurable s).sub (rawBrownian_measurable t)).enorm.pow_const _
  have hmeas : P {w | scale n ≤ dist (rawBrownian s w) (rawBrownian t w)} ≤
      (∫⁻ w, f w ∂P) / d := by
    refine (measure_mono (t := {w | d ≤ f w}) ?_).trans
      (meas_ge_le_lintegral_div hf.aemeasurable ((ENNReal.ofReal_pos.mpr hdpos).ne')
        ENNReal.ofReal_ne_top)
    intro w hw
    change scale n ≤ dist (rawBrownian s w) (rawBrownian t w) at hw
    change ENNReal.ofReal (scale n ^ 4) ≤ ‖rawBrownian s w - rawBrownian t w‖ₑ ^ (4 : ℕ)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by unfold scale; positivity) hw _)
  have hInt : (∫⁻ w, f w ∂P) = ((nndist s t : ℝ≥0) : ℝ≥0∞)^2 * fourthMoment := by
    exact ((hB.hasLaw_sub s t).lintegral_comp (f := fun x => ‖x‖ₑ ^ (4 : ℕ))
      (by fun_prop)).trans (gaussian_fourth _)
  refine hmeas.trans ?_
  rw [hInt, ENNReal.div_le_iff_le_mul (Or.inl ((ENNReal.ofReal_pos.mpr hdpos).ne'))
      (Or.inl ENNReal.ofReal_ne_top)]
  have hfactor : ENNReal.ofReal ((1/64 : ℝ)^n) * d = ENNReal.ofReal (((1/32 : ℝ)^n)^2) := by
    rw [show d = ENNReal.ofReal (scale n ^ 4) from rfl, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold scale
    calc
      _ = ((1/64 : ℝ) * (1/2)^4)^n := by rw [mul_pow, pow_right_comm (1/2 : ℝ) 4 n]
      _ = ((1/32 : ℝ)^2)^n := by norm_num
      _ = _ := pow_right_comm _ _ _
  rw [mul_assoc, hfactor, mul_comm fourthMoment]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hst _)

private def gridBad (n : ℕ) : Set Sample :=
  ⋃ k : Fin (32^n), {w | scale n ≤
    dist (rawBrownian (gridTime n k) w) (rawBrownian (gridTime n (k+1)) w)}

private lemma gridBad_measurable (n : ℕ) : MeasurableSet (gridBad n) :=
  MeasurableSet.iUnion fun _ => measurableSet_le measurable_const
    ((rawBrownian_measurable _).dist (rawBrownian_measurable _))

private lemma gridBad_measure {P : Measure Sample} (hB : IsPreBrownianReal rawBrownian P)
    (n : ℕ) : P (gridBad n) ≤ fourthMoment * ENNReal.ofReal (scale n) := by
  calc
    _ ≤ ∑' k : Fin (32^n), P {w | scale n ≤
      dist (rawBrownian (gridTime n k) w) (rawBrownian (gridTime n (k+1)) w)} :=
      measure_iUnion_le _
    _ ≤ ∑' _ : Fin (32^n), fourthMoment * ENNReal.ofReal ((1/64 : ℝ)^n) :=
      ENNReal.tsum_le_tsum fun k => increment_measure hB n ((gridTime_adjacent n k).le)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      push_cast
      rw [← mul_pow]
      norm_num [scale]

private lemma geometric_measure_summable {P : Measure Sample} {E : ℕ → Set Sample}
    (hE : ∀ n, P (E n) ≤ fourthMoment * ENNReal.ofReal (scale n)) :
    ∑' n, P (E n) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
  simp_rw [scale, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top fourthMoment_ne_top ?_
  have h : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  rw [h, ENNReal.tsum_geometric_two]
  norm_num

private def goodSamples : Set Sample := {w | ∀ᶠ n in atTop, w ∉ gridBad n}

private lemma goodSamples_measurable : MeasurableSet goodSamples := by
  have heq : goodSamples = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (gridBad n)ᶜ := by
    ext w
    simp only [goodSamples, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, mem_compl_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (gridBad_measurable _).compl

private lemma ae_goodSamples {P : Measure Sample} (hB : IsPreBrownianReal rawBrownian P) :
    ∀ᵐ w ∂P, w ∈ goodSamples :=
  ae_eventually_notMem (geometric_measure_summable (gridBad_measure hB))

private lemma grid_dist {w : Sample} {n i j : ℕ} (hw : w ∉ gridBad n)
    (hij : i ≤ j) (hj : j ≤ 32^n) :
    dist (rawBrownian (gridTime n i) w) (rawBrownian (gridTime n j) w) ≤
      (j - i : ℕ) * scale n := by
  calc
    _ ≤ ∑ _k ∈ Finset.Ico i j, scale n := by
      refine dist_le_Ico_sum_of_dist_le (f := fun k => rawBrownian (gridTime n k) w) hij ?_
      intro k _ hkj
      have hk' : k < 32^n := hkj.trans_le hj
      exact (lt_of_not_ge fun h => hw (mem_iUnion.mpr ⟨⟨k, hk'⟩, h⟩)).le
    _ = _ := by simp [Nat.card_Ico, nsmul_eq_mul]

private def approx (w : Sample) (t : unitInterval) (n : ℕ) : ℝ :=
  rawBrownian (gridTime n (gridIndex n t)) w

private lemma approx_step (w : Sample) (t : unitInterval) (n : ℕ) (hw : w ∉ gridBad (n+1)) :
    dist (approx w t n) (approx w t (n+1)) ≤ 32 * scale (n+1) := by
  obtain ⟨h₁,h₂⟩ := gridIndex_refine n t
  have h := grid_dist hw h₁ (gridIndex_le (n+1) t)
  rw [gridTime_refine] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by unfold scale; positivity))
  norm_cast
  omega

private lemma approx_close (w : Sample) (n : ℕ) (hw : w ∉ gridBad n)
    (s t : unitInterval) (h : dist s t < ((32 : ℝ)^n)⁻¹) :
    dist (approx w s n) (approx w t n) ≤ scale n := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this t s (by rwa [dist_comm]) (le_of_not_ge hst)
  obtain ⟨h₁, h₂⟩ := gridIndex_close n hst h
  refine (grid_dist hw h₁ (gridIndex_le n t)).trans ?_
  have hle : ((gridIndex n t - gridIndex n s : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle (by unfold scale; positivity)

private def pathValue (w : Sample) (t : unitInterval) : ℝ := by
  classical
  exact if w ∈ goodSamples then atTop.limUnder (approx w t) else 0

private lemma approx_tail_step (w : Sample) (t : unitInterval) (n : ℕ)
    (hn : ∀ i ≥ n, w ∉ gridBad i) (j : ℕ) :
    dist (approx w t (j+n)) (approx w t (j+1+n)) ≤
      (32 * scale (n+1)) * (1/2 : ℝ)^j := by
  rw [show j+1+n = j+n+1 by omega]
  have h := approx_step w t (j+n) (hn _ (by omega))
  rw [show j+n+1 = n+1+j by omega, show scale (n+1+j) =
    scale (n+1) * (1/2 : ℝ)^j from pow_add _ _ _, ← mul_assoc] at h
  rwa [show n+1+j = j+n+1 by omega] at h

private lemma approx_limit (w : Sample) (hw : w ∈ goodSamples) (t : unitInterval) :
    Tendsto (approx w t) atTop (𝓝 (pathValue w t)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  have hc := cauchySeq_of_le_geometric (1/2 : ℝ) (32 * scale (N+1))
    (by norm_num) (approx_tail_step w t N hN)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  rw [pathValue, if_pos hw]
  exact tendsto_nhds_limUnder ⟨l, (tendsto_add_atTop_iff_nat N).mp hl⟩

private lemma approx_limit_bound (w : Sample) (hw : w ∈ goodSamples)
    (t : unitInterval) (n : ℕ) (hn : ∀ i ≥ n, w ∉ gridBad i) :
    dist (approx w t n) (pathValue w t) ≤ 32 * scale n := by
  have ht := (tendsto_add_atTop_iff_nat n).mpr (approx_limit w hw t)
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2 : ℝ) (32 * scale (n+1))
    (by norm_num) (approx_tail_step w t n hn) ht
  simp only [zero_add] at h
  convert h using 1
  unfold scale
  rw [pow_succ]
  ring

private lemma scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma pathValue_continuous (w : Sample) : Continuous (pathValue w) := by
  classical
  by_cases hw : w ∈ goodSamples
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hw
    apply UniformContinuous.continuous
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have hlim : Tendsto (fun n => (65:ℝ) * scale n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul scale_tendsto
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    let n := max N N'
    have htail (i : ℕ) (hi : n ≤ i) : w ∉ gridBad i :=
      hN i ((le_max_left _ _).trans hi)
    refine ⟨((32 : ℝ)^n)⁻¹, by positivity, fun s t hst => ?_⟩
    have hs := approx_limit_bound w hw s n htail
    have ht := approx_limit_bound w hw t n htail
    have hst' := approx_close w n (htail n le_rfl) s t hst
    have hbig : 65 * scale n < ε := hN' n (le_max_right _ _)
    have htri := dist_triangle (pathValue w s) (approx w s n) (pathValue w t)
    have htri' := dist_triangle (approx w s n) (approx w t n) (pathValue w t)
    rw [dist_comm (pathValue w s) (approx w s n)] at htri
    linarith
  · have hzero : pathValue w = fun _ => 0 := by funext t; simp [pathValue, hw]
    rw [hzero]
    exact continuous_const

private def brownianPath (w : Sample) : Path :=
  ⟨pathValue w, pathValue_continuous w⟩

private lemma pathValue_measurable (t : unitInterval) :
    Measurable (fun w => pathValue w t) := by
  classical
  let f (n : ℕ) (w : Sample) : ℝ := if w ∈ goodSamples then approx w t n else 0
  refine measurable_of_tendsto_metrizable (f := f) (fun n =>
    (rawBrownian_measurable _).ite goodSamples_measurable measurable_const) ?_
  apply tendsto_pi_nhds.mpr
  intro w
  by_cases hw : w ∈ goodSamples
  · simpa only [f, if_pos hw] using approx_limit w hw t
  · simpa only [f, pathValue, if_neg hw] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

private lemma brownianPath_measurable : Measurable brownianPath := by
  let f (w : Path) (n : ℕ) : ℝ := w (denseSeq unitInterval n)
  have hf : Continuous f := continuous_pi fun _ => continuous_eval_const _
  have hinj : Function.Injective f := by
    intro w v hwv
    apply ContinuousMap.ext
    have heq : (w : unitInterval → ℝ) = v :=
      w.continuous.ext_on (denseRange_denseSeq unitInterval) v.continuous
        (by rintro _ ⟨n, rfl⟩; exact congrFun hwv n)
    exact congrFun heq
  exact (hf.measurableEmbedding hinj).measurable_comp_iff.mp
    (measurable_pi_lambda _ fun n => pathValue_measurable (denseSeq unitInterval n))

private lemma pathValue_ae_eq {P : Measure Sample} (hB : IsPreBrownianReal rawBrownian P)
    (t : unitInterval) : rawBrownian (timeNN t) =ᵐ[P] fun w => pathValue w t := by
  let E (n : ℕ) : Set Sample := {w | scale n ≤ dist (approx w t n) (rawBrownian (timeNN t) w)}
  have hE (n : ℕ) : P (E n) ≤ fourthMoment * ENNReal.ofReal (scale n) :=
    (increment_measure hB n (gridTime_error n t)).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (1/64 : ℝ) ≤ 1/2) n)))
  filter_upwards [ae_goodSamples hB, ae_eventually_notMem (geometric_measure_summable hE)] with w hw he
  have ht : Tendsto (approx w t) atTop (𝓝 (rawBrownian (timeNN t) w)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he, scale_tendsto.eventually (gt_mem_nhds hε)] with n hn hnε
    exact (lt_of_not_ge hn).trans hnε
  exact tendsto_nhds_unique ht (approx_limit w hw t)

private def fullBrownian (t : ℝ≥0) (w : Sample) : ℝ :=
  if ht : (t : ℝ) ∈ unitInterval then pathValue w ⟨t, ht⟩ else rawBrownian t w

private lemma fullBrownian_of_mem (t : ℝ≥0) (ht : (t : ℝ) ∈ unitInterval) :
    fullBrownian t = fun w => pathValue w ⟨t, ht⟩ := by
  funext w
  exact dif_pos ht

private lemma fullBrownian_of_notMem (t : ℝ≥0) (ht : (t : ℝ) ∉ unitInterval) :
    fullBrownian t = rawBrownian t := by
  funext w
  exact dif_neg ht

private lemma fullBrownian_eval (t : unitInterval) (w : Sample) :
    fullBrownian (timeNN t) w = coord t (brownianPath w) := by
  rw [fullBrownian_of_mem (timeNN t) t.2]
  rfl

private lemma fullBrownian_measurable (t : ℝ≥0) : Measurable (fullBrownian t) := by
  by_cases ht : (t : ℝ) ∈ unitInterval
  · rw [fullBrownian_of_mem t ht]
    exact pathValue_measurable ⟨t, ht⟩
  · rw [fullBrownian_of_notMem t ht]
    exact rawBrownian_measurable t

private lemma fullBrownian_isPreBrownian {P : Measure Sample}
    (hB : IsPreBrownianReal rawBrownian P) : IsPreBrownianReal fullBrownian P := by
  apply hB.congr
  intro t
  by_cases ht : (t : ℝ) ∈ unitInterval
  · rw [fullBrownian_of_mem t ht]
    exact pathValue_ae_eq hB ⟨t, ht⟩
  · rw [fullBrownian_of_notMem t ht]

private lemma brownianPath_martingale (P : ProbabilityMeasure Sample)
    (hB : IsPreBrownianReal fullBrownian P.toMeasure) :
    Martingale coord pathFiltration (P.toMeasure.map brownianPath) := by
  let : IsProbabilityMeasure (P.toMeasure.map brownianPath) :=
    Measure.isProbabilityMeasure_map brownianPath_measurable.aemeasurable
  have hc (t : unitInterval) : (coord t ∘ brownianPath) = fullBrownian (timeNN t) :=
    funext fun w => (fullBrownian_eval t w).symm
  apply martingale_of_integrals
  · intro t
    rw [integrable_map_measure (coord_continuous t).measurable.aestronglyMeasurable
      brownianPath_measurable.aemeasurable, hc]
    exact hB.integrable_eval _
  intro s t hst A hA
  have hAm := pathFiltration.le s A hA
  rw [setIntegral_map hAm (coord_continuous s).measurable.aestronglyMeasurable
      brownianPath_measurable.aemeasurable,
    setIntegral_map hAm (coord_continuous t).measurable.aestronglyMeasurable
      brownianPath_measurable.aemeasurable]
  simp_rw [← fullBrownian_eval]
  let past (w : Sample) (r : Iic s) : ℝ := fullBrownian (timeNN r) w
  have hpast : Measurable past := measurable_pi_lambda _ fun _ => fullBrownian_measurable _
  have hA' : MeasurableSet[MeasurableSpace.comap past inferInstance] (brownianPath ⁻¹' A) := by
    rw [Filtration.natural_eq_comap] at hA
    obtain ⟨B, hBm, rfl⟩ := hA
    refine ⟨B, hBm, ?_⟩
    ext w
    simp only [mem_preimage, past, fullBrownian_eval]
  let D (w : Sample) : ℝ := fullBrownian (timeNN t) w - fullBrownian (timeNN s) w
  have hD : Measurable D := (fullBrownian_measurable _).sub (fullBrownian_measurable _)
  let slice (z : Iic (timeNN s) → ℝ) (r : Iic s) : ℝ := z ⟨timeNN r, r.2⟩
  have hs : timeNN s + (timeNN t - timeNN s) = timeNN t :=
    add_tsub_cancel_of_le (show timeNN s ≤ timeNN t from hst)
  have hind : IndepFun D past P.toMeasure := by
    simpa only [Function.comp_def, hs] using
      (hB.indepFun_shift (timeNN s)).comp (measurable_pi_apply (timeNN t - timeNN s))
        (measurable_pi_lambda slice fun _ => measurable_pi_apply _)
  have hset := Indep.setIntegral_eq_mul (f := id) hpast.comap_le
    (show Indep (MeasurableSpace.comap past inferInstance) (MeasurableSpace.comap D inferInstance)
      P.toMeasure from hind.symm) hD.aemeasurable hA' measurable_id.aestronglyMeasurable
  have hzero : (∫ w in brownianPath ⁻¹' A, D w ∂P.toMeasure) = 0 := by
    calc
      _ = P.toMeasure.real (brownianPath ⁻¹' A) * ∫ w, D w ∂P.toMeasure := hset
      _ = 0 := by
        dsimp only [D]
        rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
          hB.integral_eval, hB.integral_eval, sub_self, mul_zero]
  dsimp only [D] at hzero
  rw [integral_sub (hB.integrable_eval _).integrableOn (hB.integrable_eval _).integrableOn] at hzero
  exact (sub_eq_zero.mp hzero).symm

private lemma brownianPath_bound (P : ProbabilityMeasure Sample)
    (hB : IsPreBrownianReal fullBrownian P.toMeasure) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ t,
      (∫⁻ w, ‖coord t w‖ₑ ∂(P.toMeasure.map brownianPath)) ≤ M := by
  refine ⟨∫⁻ x : ℝ, ‖x‖ₑ ∂gaussianReal 0 1, ?_, ?_⟩
  · have hI : Integrable id (gaussianReal 0 1) := IsGaussian.integrable_id
    exact (hasFiniteIntegral_iff_enorm.mp hI.2).ne
  intro t
  rw [lintegral_map (coord_continuous t).measurable.enorm brownianPath_measurable]
  simp_rw [← fullBrownian_eval]
  rw [(hB.hasLaw_eval (timeNN t)).lintegral_comp (f := fun x => ‖x‖ₑ) (by fun_prop)]
  rw [← gaussian_scale (timeNN t), lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_mono
  intro x
  change ‖Real.sqrt (timeNN t) * x‖ₑ ≤ ‖x‖ₑ
  rw [enorm_mul]
  refine mul_le_mul' ?_ le_rfl |>.trans_eq (one_mul _)
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr t.2.2)

private lemma brownianPath_endpoint (P : ProbabilityMeasure Sample)
    (hB : IsPreBrownianReal fullBrownian P.toMeasure) :
    0 < (P.toMeasure.map brownianPath) (endpointEvent 1) := by
  have hz : ∀ᵐ w ∂P.toMeasure, fullBrownian (timeNN 0) w = 0 :=
    hB.eval_zero_ae_eq_zero
  have hLaw : HasLaw (fullBrownian (timeNN 1)) (gaussianReal 0 1) P.toMeasure :=
    hB.hasLaw_eval 1
  let B : Set ℝ := {x | 1 ≤ |x|}
  have hBm : MeasurableSet B := measurableSet_le measurable_const measurable_abs
  have hBeq : (fullBrownian (timeNN 1) ⁻¹' B) =ᵐ[P.toMeasure]
      (brownianPath ⁻¹' endpointEvent 1) := by
    filter_upwards [hz] with w hw
    apply propext
    change (1 : ℝ) ≤ |fullBrownian (timeNN 1) w| ↔
      1 ≤ dist (coord 0 (brownianPath w)) (coord 1 (brownianPath w))
    rw [← fullBrownian_eval 0 w, ← fullBrownian_eval 1 w, hw, Real.dist_eq, zero_sub, abs_neg]
  rw [Measure.map_apply brownianPath_measurable (endpointEvent_measurable 1),
    ← measure_congr hBeq, ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable hBm, hLaw.map_eq]
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hzero' := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hzero
  have hsub : Icc (1 : ℝ) 2 ⊆ B := fun x hx => hx.1.trans (le_abs_self x)
  have h' := (measure_mono (μ := volume) hsub).trans_eq hzero'
  norm_num [Real.volume_Icc] at h'

private theorem exists_noncompact_laws :
    ∃ μ : unitInterval → ProbabilityMeasure ℝ, (laws μ).Nonempty ∧ ¬ IsCompact (laws μ) := by
  obtain ⟨P, hP⟩ := preBrownian_exists
  have hB := fullBrownian_isPreBrownian hP
  obtain ⟨M, hM, hbound⟩ := brownianPath_bound P hB
  let W := P.map brownianPath_measurable.aemeasurable
  exact counterexample W (brownianPath_martingale P hB) hM hbound
    (by norm_num) (brownianPath_endpoint P hB)

end
end OMA.Mo149930

theorem OMA.solution : type_of% @OMA.S_mo_149930.main :=
  OMA.Mo149930.exists_noncompact_laws
