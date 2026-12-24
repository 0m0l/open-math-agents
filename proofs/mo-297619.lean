import OMAStatements.S_mo_297619

/-
Crux. For every d : ℕ with 0 < d, every R : Realization.{u} d,
every α : ℝ with 0 < α and α < 2, every measurable b : State d → State d,
and every ξ : State d, if R satisfies SolvesMartingaleProblem R α b, then
  Martingale (normalizedCharacter (innovation R b) α ξ) R.filtration R.measure.
Here innovation R b is the process obtained by subtracting R.process 0 and
the pathwise primitive of b from R.process, and normalizedCharacter multiplies
its character at ξ by exp (t * ‖ξ‖ ^ α).
-/

open OMA.S_mo_297619 MeasureTheory ProbabilityTheory Filter
open scoped ContDiff FourierTransform NNReal ENNReal Topology SchwartzMap InnerProductSpace RealInnerProductSpace

universe u

noncomputable section

private def character {d : ℕ} (ξ x : State d) : ℂ :=
  Complex.exp (↑(⟪x, ξ⟫_ℝ) * Complex.I)

private theorem continuous_character {d : ℕ} (ξ : State d) :
    Continuous (character ξ) := by
  unfold character
  fun_prop

private theorem charFun_pushforward {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {Y : Ω → State d} (hY : Measurable Y) (ξ : State d) :
    charFun (μ.map Y) ξ = ∫ sample, character ξ (Y sample) ∂μ :=
  integral_map hY.aemeasurable (continuous_character ξ).measurable.aestronglyMeasurable

private theorem indep_of_character {Ω : Type u} [m : MeasurableSpace Ω]
    {mPast : MeasurableSpace Ω} (hPast : mPast ≤ m)
    {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {d : ℕ}
    {Y : Ω → State d} (hY : @Measurable Ω (State d) m _ Y)
    (h : letI : MeasurableSpace Ω := m
      ∀ s, MeasurableSet[mPast] s → ∀ ξ : State d,
      (∫ sample in s, character ξ (Y sample) ∂μ) =
        (μ s).toReal • charFun (μ.map Y) ξ) :
    @Indep Ω mPast (MeasurableSpace.comap Y inferInstance) m μ := by
  letI : MeasurableSpace Ω := m
  rw [Indep_iff]
  intro s t hs ht
  obtain ⟨B, hB, rfl⟩ := ht
  have heq : (μ.restrict s).map Y = μ s • μ.map Y := by
    letI := (μ.map Y).smul_finite (measure_ne_top μ s)
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_pushforward hY, charFun_apply, integral_smul_measure]
    exact h s hs ξ
  have heqB := congrArg (fun ν : Measure (State d) => ν B) heq
  simpa [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), Set.inter_comm] using heqB

set_option maxHeartbeats 800000 in
private theorem stable_noise_of_character {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} {Z : ℝ≥0 → R.Ω → State d}
    (hZ : StronglyAdapted R.filtration Z)
    (hpath : ∀ᵐ sample ∂ R.measure, Z 0 sample = 0 ∧ Cadlag (fun t => Z t sample))
    (h : letI := R.measurableSpace
      ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[R.filtration s] A →
        ∀ ξ : State d,
          (∫ sample in A, character ξ (Z t sample - Z s sample) ∂ R.measure) =
            (R.measure A).toReal •
              (Real.exp (-((t : ℝ) - (s : ℝ)) * ‖ξ‖ ^ α) : ℂ)) :
    IsStableNoise R α Z := by
  letI : MeasurableSpace R.Ω := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  unfold IsStableNoise
  refine ⟨hZ, hpath, ?_⟩
  intro s t hst
  let Y : R.Ω → State d := fun sample => Z t sample - Z s sample
  have hY : Measurable Y :=
    ((hZ t).measurable.mono (R.filtration.le t) le_rfl).sub
      ((hZ s).measurable.mono (R.filtration.le s) le_rfl)
  have hc (ξ : State d) : charFun (R.measure.map Y) ξ =
      (Real.exp (-((t : ℝ) - (s : ℝ)) * ‖ξ‖ ^ α) : ℂ) := by
    rw [charFun_pushforward hY]
    simpa [Y] using h s t hst Set.univ MeasurableSet.univ ξ
  change Indep (R.filtration s) (MeasurableSpace.comap Y inferInstance) R.measure ∧ _
  refine ⟨indep_of_character (μ := R.measure) (R.filtration.le s) hY ?_, hc⟩
  intro A hA ξ
  rw [hc]
  exact h s t hst A hA ξ

private def stablePart {d : ℕ} (α : ℝ) (f : State d → ℝ) (x : State d) : ℝ :=
  generator α (fun _ => 0) f x

private theorem generator_split {d : ℕ} (α : ℝ) (b : State d → State d)
    (f : State d → ℝ) (x : State d) :
    generator α b f x = stablePart α f x + fderiv ℝ f x (b x) := by
  simp [generator, stablePart]

private def multiplier {d : ℕ} (α : ℝ) (f : State d → ℝ) (ξ : State d) : ℂ :=
  -(((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) * (𝓕 fun y => (f y : ℂ)) ξ

private theorem integrable_multiplier {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (multiplier α f) := by
  let fc : State d → ℂ := fun x => (f x : ℂ)
  have hs : HasCompactSupport fc := hc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fc := by
    exact Complex.ofRealCLM.contDiff.comp hf
  let F := 𝓕 (hs.toSchwartzMap hd)
  have hF (x : State d) : F x = (𝓕 fc) x := rfl
  let C := (2 * Real.pi) ^ α
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hi : Integrable (fun x : State d => C * (‖F x‖ + ‖x‖ ^ 2 * ‖F x‖)) :=
    (F.integrable.norm.add (F.integrable_pow_mul volume 2)).const_mul C
  apply hi.mono'
  · have hh : Continuous (fun x : State d => (𝓕 fc) x) := F.continuous
    have hr : Continuous (fun x : State d => (2 * Real.pi * ‖x‖) ^ α) :=
      Continuous.rpow_const (by fun_prop) fun _ => Or.inr hα
    exact (((Complex.continuous_ofReal.comp hr).neg).mul hh).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    have hb : ‖x‖ ^ α ≤ 1 + ‖x‖ ^ 2 := by
      by_cases hx : 1 ≤ ‖x‖
      · have hr := Real.rpow_le_rpow_of_exponent_le hx hα₂
        rw [Real.rpow_two] at hr
        linarith
      · have hr := Real.rpow_le_one (norm_nonneg x) (le_of_not_ge hx) hα
        linarith [sq_nonneg ‖x‖]
    simp only [multiplier, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) (norm_nonneg x)]
    rw [abs_of_nonneg hC, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    change (C * ‖x‖ ^ α) * ‖F x‖ ≤ C * (‖F x‖ + ‖x‖ ^ 2 * ‖F x‖)
    calc
      _ ≤ (C * (1 + ‖x‖ ^ 2)) * ‖F x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) (norm_nonneg _)
      _ = _ := by ring

private theorem stablePart_formula {d : ℕ} (α : ℝ) (f : State d → ℝ) :
    stablePart α f = fun x => ((𝓕⁻ (multiplier α f)) x).re := by
  funext x
  simp only [stablePart, generator, map_zero, add_zero]
  rfl

private theorem stablePart_continuous_bounded {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Continuous (stablePart α f) ∧ ∃ C : ℝ, ∀ x, ‖stablePart α f x‖ ≤ C := by
  have hi := integrable_multiplier hα hα₂ hf hc
  rw [stablePart_formula]
  refine ⟨?_, ∫ ξ, ‖multiplier α f ξ‖, ?_⟩
  · have hF : Continuous (𝓕 (multiplier α f)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hi
    simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg] using
      (Complex.continuous_re.comp (hF.comp continuous_neg))
  · intro x
    change ‖((𝓕⁻ (multiplier α f)) x).re‖ ≤ _
    rw [Real.fourierInv_eq]
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    simp only [Circle.norm_smul]

private theorem cadlag_bounded {d : ℕ} {x : ℝ≥0 → State d} (hx : Cadlag x) (T : ℝ≥0) :
    ∃ n : ℕ, ∀ t ≤ T, ‖x t‖ < (n : ℝ) + 1 := by
  classical
  have localBound (t : ℝ≥0) : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖x s‖ < C := by
    have hr : ∀ᶠ s in 𝓝[>] t, ‖x s‖ < ‖x t‖ + 1 :=
      (hx.1 t).norm.eventually (gt_mem_nhds (by linarith))
    have hl : ∃ L : ℝ, ∀ᶠ s in 𝓝[<] t, ‖x s‖ < L := by
      by_cases ht : 0 < t
      · obtain ⟨l, hl⟩ := hx.2 t ht
        exact ⟨‖l‖ + 1, hl.norm.eventually (gt_mem_nhds (by linarith))⟩
      · have he : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
        subst t
        simp
    obtain ⟨L, hL⟩ := hl
    refine ⟨max L (‖x t‖ + 1), ?_⟩
    have hu : Set.Iio t ∪ (Set.Ioi t ∪ {t}) = Set.univ := by
      ext s
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      rcases lt_trichotomy s t with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    rw [← nhdsWithin_univ t, ← hu, nhdsWithin_union, nhdsWithin_union,
      nhdsWithin_singleton, Filter.eventually_sup, Filter.eventually_sup]
    refine ⟨hL.mono fun s h => h.trans_le (le_max_left _ _),
      hr.mono fun s h => h.trans_le (le_max_right _ _),
      ?_⟩
    simp only [Filter.eventually_pure]
    exact (show ‖x t‖ < ‖x t‖ + 1 by linarith).trans_le (le_max_right _ _)
  choose C hC using localBound
  obtain ⟨F, _, hF⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).elim_nhds_subcover
    (fun t => {s | ‖x s‖ < C t}) (fun t _ => hC t)
  obtain ⟨B, hB⟩ := (F.finite_toSet.image C).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨n, fun t ht => ?_⟩
  obtain ⟨s, hs, hts⟩ := Set.mem_iUnion₂.1 (hF ⟨zero_le, ht⟩)
  exact (show ‖x t‖ < C s from hts).trans_le
    ((hB ⟨s, hs, rfl⟩).trans (by linarith))

private def coordinateBump (d n : ℕ) : ContDiffBump (0 : State d) where
  rIn := (n : ℝ) + 1
  rOut := (n : ℝ) + 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

private def coordinateTest (d n : ℕ) (i : Fin d) (x : State d) : ℝ :=
  coordinateBump d n x * EuclideanSpace.proj i x

private theorem coordinateTest_smooth (d n : ℕ) (i : Fin d) :
    ContDiff ℝ ∞ (coordinateTest d n i) :=
  (coordinateBump d n).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).contDiff

private theorem coordinateTest_compact (d n : ℕ) (i : Fin d) :
    HasCompactSupport (coordinateTest d n i) :=
  (coordinateBump d n).hasCompactSupport.mul_right

private theorem coordinateTest_deriv {d n : ℕ} (i : Fin d) {x : State d}
    (hx : ‖x‖ < (n : ℝ) + 1) :
    fderiv ℝ (coordinateTest d n i) x = EuclideanSpace.proj i := by
  have he : (coordinateBump d n : State d → ℝ) =ᶠ[𝓝 x] 1 :=
    (coordinateBump d n).eventuallyEq_one_of_mem_ball (by
      simpa [coordinateBump, Metric.mem_ball, dist_zero_right] using hx)
  have he' : coordinateTest d n i =ᶠ[𝓝 x] (EuclideanSpace.proj i : State d → ℝ) := by
    filter_upwards [he] with y hy
    simp [coordinateTest, hy]
  rw [he'.fderiv_eq, ContinuousLinearMap.fderiv]

private def roundUpTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private def roundUpIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌈(t : ℝ) * ((n : ℝ) + 1)⌉₊

private theorem measurable_roundUpIndex (n : ℕ) : Measurable (roundUpIndex n) :=
  (Nat.ceil_mono : Monotone (Nat.ceil : ℝ → ℕ)).measurable.comp (by
    exact measurable_coe_nnreal_real.mul_const _)

private theorem roundUpTime_bounds (n : ℕ) (t : ℝ≥0) :
    t ≤ roundUpTime n (roundUpIndex n t) ∧
    (roundUpTime n (roundUpIndex n t) : ℝ) ≤ (t : ℝ) + 1 / ((n : ℝ) + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hl := Nat.le_ceil ((t : ℝ) * ((n : ℝ) + 1))
  have hu := Nat.ceil_lt_add_one (mul_nonneg t.coe_nonneg hn.le)
  constructor
  · change (t : ℝ) ≤ (roundUpTime n (roundUpIndex n t) : ℝ)
    simpa only [roundUpTime, roundUpIndex, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, le_div_iff₀ hn] using hl
  · simp only [roundUpTime, roundUpIndex, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one]
    calc
      _ ≤ ((t : ℝ) * ((n : ℝ) + 1) + 1) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hu.le hn.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hn.ne']

private theorem measurable_capped_process {Ω : Type u} {m : MeasurableSpace Ω}
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} {T : ℝ≥0} (hX : ∀ t ≤ T, Measurable (X t))
    (hpath : ∀ sample t, Tendsto (fun r => X r sample) (𝓝[>] t) (𝓝 (X t sample))) :
    Measurable (fun p : ℝ≥0 × Ω => X (min p.1 T) p.2) := by
  let V (n : ℕ) (p : ℝ≥0 × Ω) := X (min (roundUpTime n (roundUpIndex n (min p.1 T))) T) p.2
  apply measurable_of_tendsto_metrizable (f := V)
  · intro n
    have hF : Measurable (fun p : ℕ × Ω => X (min (roundUpTime n p.1) T) p.2) :=
      measurable_from_prod_countable_right (fun k : ℕ =>
        hX (min (roundUpTime n k) T) (min_le_right _ _))
    have hG : Measurable (fun p : ℝ≥0 × Ω =>
        (roundUpIndex n (min p.1 T), p.2)) :=
      ((measurable_roundUpIndex n).comp (measurable_fst.min measurable_const)).prodMk
        measurable_snd
    simpa only [V, Function.comp_def] using hF.comp hG
  · apply tendsto_pi_nhds.2
    intro p
    let t := min p.1 T
    have ht : t ≤ T := min_le_right _ _
    have hround : Tendsto (fun n => roundUpTime n (roundUpIndex n t)) atTop (𝓝 t) := by
      apply NNReal.tendsto_coe.1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (h := fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact fun n => (roundUpTime_bounds n t).1
      · exact fun n => (roundUpTime_bounds n t).2
    have hconv : Tendsto (fun n => min (roundUpTime n (roundUpIndex n t)) T) atTop
        (𝓝[≥] t) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa [min_eq_left ht] using hround.min (tendsto_const_nhds (x := T))
      · exact Eventually.of_forall fun n => le_min (roundUpTime_bounds n t).1 ht
    have hright : ContinuousWithinAt (fun r => X r p.2) (Set.Ici t) t := by
      have he : insert t (Set.Ioi t) = Set.Ici t := by
        ext r
        simp [le_iff_lt_or_eq, eq_comm, or_comm]
      rw [← he, continuousWithinAt_insert_self]
      exact hpath p.2 t
    exact Tendsto.comp hright hconv

private def goodPaths {d : ℕ} (R : Realization.{u} d) : Set R.Ω :=
  {sample | Cadlag (fun t => R.process t sample)}

private theorem measurable_goodPaths {d : ℕ} (R : Realization.{u} d) (T : ℝ≥0) :
    MeasurableSet[R.filtration T] (goodPaths R) := by
  have hnull : R.measure (goodPaths R)ᶜ = 0 := ae_iff.1 R.cadlag
  have hm := R.completeAtZero _ hnull
  exact (R.filtration.mono (show 0 ≤ T from zero_le)) _ hm.of_compl

private def regularProcess {d : ℕ} (R : Realization.{u} d) (t : ℝ≥0) : R.Ω → State d :=
  (goodPaths R).indicator (R.process t)

private theorem regularProcess_good {d : ℕ} (R : Realization.{u} d) {sample : R.Ω}
    (h : sample ∈ goodPaths R) (t : ℝ≥0) :
    regularProcess R t sample = R.process t sample :=
  Set.indicator_of_mem h _

private theorem regularProcess_cadlag {d : ℕ} (R : Realization.{u} d) (sample : R.Ω) :
    Cadlag (fun t => regularProcess R t sample) := by
  by_cases h : sample ∈ goodPaths R
  · have hc : Cadlag (fun t => R.process t sample) := h
    simpa only [regularProcess_good R h] using hc
  · simp only [regularProcess, Set.indicator_of_notMem h]
    exact ⟨fun _ => tendsto_const_nhds, fun _ _ => ⟨0, tendsto_const_nhds⟩⟩

private theorem measurable_regularProcess {d : ℕ} (R : Realization.{u} d) (T : ℝ≥0) :
    @Measurable (ℝ≥0 × R.Ω) (State d) ((inferInstance : MeasurableSpace ℝ≥0).prod (R.filtration T)) _
      (fun p => regularProcess R (min p.1 T) p.2) := by
  letI := R.filtration T
  apply measurable_capped_process
  · intro t ht
    exact ((R.adapted t).measurable.mono (R.filtration.mono ht) le_rfl).indicator
      (measurable_goodPaths R T)
  · exact fun sample => (regularProcess_cadlag R sample).1

private theorem measurable_capped_real_process {d : ℕ} (R : Realization.{u} d) (T : ℝ≥0) :
    @Measurable (R.Ω × ℝ) (State d) ((R.filtration T).prod inferInstance) _
      (fun p => regularProcess R (min p.2.toNNReal T) p.1) := by
  letI := R.filtration T
  exact (measurable_regularProcess R T).comp
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

private def driftIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Realization.{u} d) (b : State d → E) (t : ℝ≥0) (sample : R.Ω) : E :=
  ∫ r in (0 : ℝ)..(t : ℝ), b (regularProcess R r.toNNReal sample)

private theorem driftIntegral_adapted {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (R : Realization.{u} d) {b : State d → E}
    (hb : Measurable b) : StronglyAdapted R.filtration (driftIntegral R b) := by
  intro t
  letI := R.filtration t
  have hm := (hb.comp (measurable_capped_real_process R t)).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (t : ℝ)))
  have he : driftIntegral R b t = fun sample =>
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), b (regularProcess R (min r.toNNReal t) sample) := by
    funext sample
    simp only [driftIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).2 hr.2
    simp only [min_eq_left hrt]
  rw [he]
  exact hi

private theorem path_measurable {d : ℕ} (R : Realization.{u} d) {sample : R.Ω}
    (hs : sample ∈ goodPaths R) :
    Measurable (fun r : ℝ => R.process r.toNNReal sample) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun r : ℝ => regularProcess R (min r.toNNReal (n : ℝ≥0)) sample)
  · intro n
    letI := R.filtration (n : ℝ≥0)
    exact (measurable_capped_real_process R (n : ℝ≥0)).comp
      (measurable_prodMk_left (x := sample))
  · apply tendsto_pi_nhds.2
    intro r
    obtain ⟨n, hn⟩ := exists_nat_ge r.toNNReal
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [min_eq_left (hn.trans (Nat.cast_le.mpr hm)), regularProcess_good R hs]

private theorem stablePart_intervalIntegrable {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {f : State d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {sample : R.Ω}
    (hs : sample ∈ goodPaths R) (T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => stablePart α f (R.process r.toNNReal sample)) volume
      0 (T : ℝ) := by
  obtain ⟨hm, C, hC⟩ := stablePart_continuous_bounded hα hα₂ hf hc
  refine (intervalIntegrable_const (c := C)).mono_fun' ?_ (ae_of_all _ fun _ => hC _)
  exact (hm.measurable.comp (path_measurable R hs)).aestronglyMeasurable

private theorem martingaleProblem_drift_integrable {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    (hM : SolvesMartingaleProblem R α b) :
    ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => b (R.process r.toNNReal sample)) volume 0 (t : ℝ) := by
  have hall : ∀ᵐ sample ∂ R.measure, ∀ p : ℕ × Fin d, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun r : ℝ => generator α b (coordinateTest d p.1 p.2) (R.process r.toNNReal sample))
        volume 0 (t : ℝ) := by
    rw [ae_all_iff]
    rintro ⟨n, i⟩
    exact (hM _ (coordinateTest_smooth d n i) (coordinateTest_compact d n i)).1
  filter_upwards [R.cadlag, hall] with sample hpath hsample
  intro t
  obtain ⟨n, hn⟩ := cadlag_bounded hpath t
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
  apply integrable_piLp_iff.2
  intro i
  have hd := hsample (n, i) t
  have hsp := stablePart_intervalIntegrable hα hα₂ (coordinateTest_smooth d n i)
    (coordinateTest_compact d n i) hpath t
  have hi := hd.sub hsp
  have hp : IntervalIntegrable
      (fun r : ℝ => EuclideanSpace.proj i (b (R.process r.toNNReal sample))) volume 0 (t : ℝ) := by
    apply hi.congr
    intro r hr
    have hrt : r.toNNReal ≤ t :=
      (Real.toNNReal_le_iff_le_coe).2 ((Set.uIoc_of_le t.coe_nonneg ▸ hr).2)
    simp only [Pi.sub_apply, generator_split, add_sub_cancel_left,
      coordinateTest_deriv i (hn _ hrt)]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1 hp

private theorem generator_intervalIntegrable {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hInt : ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => b (R.process r.toNNReal sample)) volume 0 (t : ℝ)) :
    ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => generator α b f (R.process r.toNNReal sample))
        volume 0 (t : ℝ) := by
  have hf' := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hf'
  filter_upwards [R.cadlag, hInt] with sample hpath hs
  intro t
  simp only [generator_split]
  apply (stablePart_intervalIntegrable hα hα₂ hf hc hpath t).add
  have hm := path_measurable R hpath
  have hgm := (hf.continuous_fderiv_apply (by simp)).measurable.comp
    (hm.prodMk (hb.comp hm))
  apply ((hs t).norm.const_mul C).mono_fun'
  · exact hgm.aestronglyMeasurable
  · exact ae_of_all _ fun r =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

private theorem continuous_drift_primitive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}
    (h : ∀ t : ℝ≥0, IntervalIntegrable g volume 0 (t : ℝ))
    (hneg : ∀ r ≤ 0, g r = g 0) :
    Continuous (fun t : ℝ≥0 => ∫ r in (0 : ℝ)..(t : ℝ), g r) := by
  have hall (r : ℝ) : IntervalIntegrable g volume 0 r := by
    by_cases hr : 0 ≤ r
    · simpa only [Real.coe_toNNReal _ hr] using h r.toNNReal
    · refine (intervalIntegrable_const (c := g 0)).congr ?_
      intro v hv
      rw [Set.uIoc_of_ge (le_of_not_ge hr)] at hv
      exact (hneg _ hv.2).symm
  have hi := intervalIntegral.continuous_primitive
    (fun a b => (hall a).symm.trans (hall b)) 0
  exact hi.comp NNReal.continuous_coe

private def innovation {d : ℕ} (R : Realization.{u} d) (b : State d → State d)
    (t : ℝ≥0) (sample : R.Ω) : State d :=
  R.process t sample - R.process 0 sample - driftIntegral R b t sample

private theorem innovation_adapted {d : ℕ} (R : Realization.{u} d) {b : State d → State d}
    (hb : Measurable b) : StronglyAdapted R.filtration (innovation R b) := by
  intro t
  exact ((R.adapted t).sub ((R.adapted 0).mono (R.filtration.mono zero_le))).sub
    (driftIntegral_adapted R hb t)

private theorem driftIntegral_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Realization.{u} d} {sample : R.Ω}
    (hs : sample ∈ goodPaths R) (b : State d → E) (t : ℝ≥0) :
    driftIntegral R b t sample =
      ∫ r in (0 : ℝ)..(t : ℝ), b (R.process r.toNNReal sample) := by
  simp only [driftIntegral, regularProcess_good R hs]

private theorem innovation_cadlag {d : ℕ} (R : Realization.{u} d) {b : State d → State d}
    (hInt : ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => b (R.process r.toNNReal sample)) volume 0 (t : ℝ)) :
    ∀ᵐ sample ∂ R.measure, innovation R b 0 sample = 0 ∧
      Cadlag (fun t => innovation R b t sample) := by
  filter_upwards [R.cadlag, hInt] with sample hs hI
  have hc : Continuous (fun t => driftIntegral R b t sample) := by
    simp only [driftIntegral_eq hs]
    apply continuous_drift_primitive hI
    intro r hr
    simp [Real.toNNReal_of_nonpos hr]
  refine ⟨by simp [innovation, driftIntegral], ?_, ?_⟩
  · intro t
    exact ((hs.1 t).sub tendsto_const_nhds).sub
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · intro t ht
    obtain ⟨l, hl⟩ := hs.2 t ht
    exact ⟨l - R.process 0 sample - driftIntegral R b t sample,
      (hl.sub tendsto_const_nhds).sub (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩

private theorem measurable_full_event {d : ℕ} (R : Realization.{u} d)
    {E : Set R.Ω} (hE : ∀ᵐ sample ∂ R.measure, sample ∈ E) (t : ℝ≥0) :
    MeasurableSet[R.filtration t] E := by
  have hnull : R.measure Eᶜ = 0 := ae_iff.1 hE
  exact R.filtration.mono (zero_le : 0 ≤ t) _ (R.completeAtZero _ hnull).of_compl

private def integrablePaths {d : ℕ} (R : Realization.{u} d) (b : State d → State d) :
    Set R.Ω :=
  {sample | sample ∈ goodPaths R ∧ ∀ t : ℝ≥0,
    IntervalIntegrable (fun r : ℝ => b (R.process r.toNNReal sample)) volume 0 (t : ℝ)}

private def driftVariation {d : ℕ} (R : Realization.{u} d) (b : State d → State d)
    (t : ℝ≥0) : R.Ω → ℝ :=
  (integrablePaths R b).indicator (driftIntegral R (fun x => ‖b x‖) t)

private theorem driftVariation_eq {d : ℕ} {R : Realization.{u} d} {b : State d → State d}
    {sample : R.Ω} (hs : sample ∈ integrablePaths R b) (t : ℝ≥0) :
    driftVariation R b t sample = ∫ r in (0 : ℝ)..(t : ℝ), ‖b (R.process r.toNNReal sample)‖ := by
  rw [driftVariation, Set.indicator_of_mem hs, driftIntegral_eq hs.1]

private theorem driftVariation_properties {d : ℕ} (R : Realization.{u} d) (b : State d → State d)
    (sample : R.Ω) :
    Continuous (fun t => driftVariation R b t sample) ∧
      Monotone (fun t => driftVariation R b t sample) ∧ driftVariation R b 0 sample = 0 := by
  by_cases hs : sample ∈ integrablePaths R b
  · simp only [driftVariation_eq hs]
    refine ⟨?_, ?_, by simp⟩
    · apply continuous_drift_primitive (fun t => (hs.2 t).norm)
      intro r hr
      simp [Real.toNNReal_of_nonpos hr]
    · intro s t hst
      apply intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg (by exact_mod_cast hst)
      · exact ae_of_all _ (fun r => norm_nonneg (b (R.process r.toNNReal sample)))
      · exact (hs.2 t).norm
  · simp only [driftVariation, Set.indicator_of_notMem hs]
    exact ⟨continuous_const, monotone_const, trivial⟩

private def variationStop {Ω : Type u} (V : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingAfter V (Set.Ici ((n : ℝ) + 1)) 0

private theorem variationStop_le_iff {Ω : Type u} {V : ℝ≥0 → Ω → ℝ}
    {sample : Ω} (hc : Continuous (fun t => V t sample)) (hm : Monotone (fun t => V t sample))
    (n : ℕ) (t : ℝ≥0) :
    variationStop V n sample ≤ (t : WithTop ℝ≥0) ↔ (n : ℝ) + 1 ≤ V t sample := by
  classical
  unfold variationStop
  simp only [hittingAfter_def, zero_le, true_and, Set.mem_Ici]
  let S := {r : ℝ≥0 | (n : ℝ) + 1 ≤ V r sample}
  by_cases hs : ∃ j : ℝ≥0, (n : ℝ) + 1 ≤ V j sample
  · rw [if_pos hs, WithTop.coe_le_coe]
    have hmS : sInf S ∈ S :=
      (isClosed_le continuous_const hc).csInf_mem hs (OrderBot.bddBelow S)
    exact ⟨fun h => le_trans hmS (hm h), fun h => csInf_le (OrderBot.bddBelow S) h⟩
  · simp only [if_neg hs, WithTop.top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun h => hs ⟨t, h⟩

private theorem variationStop_localizing {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ}
    (hV : StronglyAdapted F V)
    (hc : ∀ sample, Continuous (fun t => V t sample))
    (hm : ∀ sample, Monotone (fun t => V t sample)) :
    IsLocalizingSequence F (variationStop V) μ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n t
    have he : {sample | variationStop V n sample ≤ (t : WithTop ℝ≥0)} =
        {sample | (n : ℝ) + 1 ≤ V t sample} :=
      Set.ext (fun sample => variationStop_le_iff (hc sample) (hm sample) n t)
    rw [he]
    exact stronglyMeasurable_const.measurableSet_le (hV t)
  · refine ae_of_all _ fun sample => (WithTop.tendsto_nhds_top_iff _).2 ?_
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (V t sample)
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [lt_iff_not_ge, variationStop_le_iff (hc sample) (hm sample)]
    have hk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  · refine ae_of_all _ fun sample n k hnk => ?_
    by_contra! h
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [← ht] at h
    have hn := (variationStop_le_iff (hc sample) (hm sample) n t).2
      ((show (n : ℝ) + 1 ≤ (k : ℝ) + 1 by
        have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
        linarith).trans
        ((variationStop_le_iff (hc sample) (hm sample) k t).1 ht.ge))
    exact (not_lt_of_ge hn) h

private theorem measurable_ae_congr_realization {d : ℕ} (R : Realization.{u} d)
    {E : Type*} [MeasurableSpace E] {f g : R.Ω → E} {t : ℝ≥0}
    (hf : Measurable[R.filtration t] f) (hfg : f =ᵐ[R.measure] g) :
    Measurable[R.filtration t] g := by
  intro S hS
  have hn : R.measure {sample | f sample ≠ g sample} = 0 := ae_iff.1 hfg
  have hnmeas (U : Set R.Ω) (hU : U ⊆ {sample | f sample ≠ g sample}) :
      MeasurableSet[R.filtration t] U := by
    apply R.filtration.mono (show 0 ≤ t from zero_le) _ (R.completeAtZero _ ?_)
    exact measure_mono_null hU hn
  have hSet : g ⁻¹' S = (f ⁻¹' S \ (f ⁻¹' S \ g ⁻¹' S)) ∪ (g ⁻¹' S \ f ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_diff]
    tauto
  rw [hSet]
  refine ((hf hS).diff (hnmeas _ ?_)).union (hnmeas _ ?_)
  · intro sample hs he
    apply hs.2
    change g sample ∈ S
    rw [← he]
    exact hs.1
  · intro sample hs he
    apply hs.2
    change f sample ∈ S
    rw [he]
    exact hs.1

private theorem stoppedProcess_adapted_rightContinuous {d : ℕ} (R : Realization.{u} d)
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Zero E] {M : ℝ≥0 → R.Ω → E}
    (hM : StronglyAdapted R.filtration M)
    (hpath : ∀ᵐ sample ∂ R.measure, ∀ t,
      Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)))
    {τ : R.Ω → WithTop ℝ≥0} (hτ : IsStoppingTime R.filtration τ) :
    StronglyAdapted R.filtration (stoppedProcess M τ) := by
  intro t
  let G : Set R.Ω := {sample | ∀ r, Tendsto (fun v => M v sample) (𝓝[>] r) (𝓝 (M r sample))}
  let X : ℝ≥0 → R.Ω → E := fun r => G.indicator (M r)
  letI := R.filtration t
  have hX (r : ℝ≥0) (hr : r ≤ t) : Measurable (X r) :=
    ((hM r).mono (R.filtration.mono hr)).measurable.indicator
      (measurable_full_event R hpath t)
  have hRight (sample : R.Ω) (r : ℝ≥0) :
      Tendsto (fun v => X v sample) (𝓝[>] r) (𝓝 (X r sample)) := by
    by_cases hs : sample ∈ G
    · simpa only [X, Set.indicator_of_mem hs] using hs r
    · simp only [X, Set.indicator_of_notMem hs]
      exact tendsto_const_nhds
  have hm := measurable_capped_process hX hRight
  have hMin : Measurable (fun sample => (min (t : WithTop ℝ≥0) (τ sample)).untopA) := by
    have hstop : IsStoppingTime R.filtration (fun sample => min (t : WithTop ℝ≥0) (τ sample)) :=
      (isStoppingTime_const _ t).min hτ
    exact (hstop.measurable_of_le (fun _ => min_le_left _ _)).untopA
  have hC : Measurable (fun sample =>
      X (min (min (t : WithTop ℝ≥0) (τ sample)).untopA t) sample) :=
    hm.comp (hMin.prodMk measurable_id)
  apply (measurable_ae_congr_realization R hC ?_).stronglyMeasurable
  filter_upwards [hpath] with sample hs
  have hh : (min (t : WithTop ℝ≥0) (τ sample)).untopA ≤ t :=
    WithTop.untopA_le (min_le_left _ _)
  change X (min (min (t : WithTop ℝ≥0) (τ sample)).untopA t) sample = _
  rw [min_eq_left hh]
  exact Set.indicator_of_mem (show sample ∈ G from hs) _

private theorem driftVariation_adapted {d : ℕ} (R : Realization.{u} d) {b : State d → State d}
    (hb : Measurable b) (hGood : ∀ᵐ sample ∂ R.measure, sample ∈ integrablePaths R b) :
    StronglyAdapted R.filtration (driftVariation R b) := by
  intro t
  exact (driftIntegral_adapted R hb.norm t).indicator (measurable_full_event R hGood t)

private theorem variationStop_positive {Ω : Type u} {V : ℝ≥0 → Ω → ℝ}
    {sample : Ω} (hc : Continuous (fun t => V t sample)) (hm : Monotone (fun t => V t sample))
    (h0 : V 0 sample = 0) (n : ℕ) :
    (0 : WithTop ℝ≥0) < variationStop V n sample := by
  rw [← WithTop.coe_zero, lt_iff_not_ge, variationStop_le_iff hc hm, h0]
  exact not_le_of_gt (by positivity)

private theorem variationStop_bound {Ω : Type u} {V : ℝ≥0 → Ω → ℝ}
    {sample : Ω} (hc : Continuous (fun t => V t sample)) (hm : Monotone (fun t => V t sample))
    (h0 : V 0 sample = 0) (n : ℕ) (t : ℝ≥0) :
    stoppedProcess V (variationStop V n) t sample ≤ (n : ℝ) + 1 := by
  let T := min (t : WithTop ℝ≥0) (variationStop V n sample)
  have hT : T ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  change V T.untopA sample ≤ (n : ℝ) + 1
  by_contra! h
  obtain ⟨r, hr, hrV⟩ := intermediate_value_Ico (zero_le : 0 ≤ T.untopA)
    hc.continuousOn (show (n : ℝ) + 1 ∈ Set.Ico (V 0 sample) (V T.untopA sample) from
      ⟨h0 ▸ by positivity, h⟩)
  have hrle := (variationStop_le_iff hc hm n r).2 hrV.ge
  have hrt : (r : WithTop ℝ≥0) < T := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hT
    rw [← ha, WithTop.coe_lt_coe]
    have hT' : T.untopA = a := by
      rw [← ha]
      rfl
    rw [hT'] at hr
    exact hr.2
  exact (not_lt_of_ge hrle) (hrt.trans_le (min_le_right _ _))

private theorem norm_character {d : ℕ} (ξ x : State d) : ‖character ξ x‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re]

private theorem character_add {d : ℕ} (ξ x y : State d) :
    character ξ (x + y) = character ξ x * character ξ y := by
  simp only [character, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem character_zero {d : ℕ} (ξ : State d) : character ξ 0 = 1 := by
  simp [character]

private def normalizedCharacter {d : ℕ} {Ω : Type u} (Z : ℝ≥0 → Ω → State d)
    (α : ℝ) (ξ : State d) (t : ℝ≥0) (sample : Ω) : ℂ :=
  (Real.exp ((t : ℝ) * ‖ξ‖ ^ α) : ℂ) * character ξ (Z t sample)

private theorem normalizedCharacter_adapted {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → State d}
    (hZ : StronglyAdapted F Z) (α : ℝ) (ξ : State d) :
    StronglyAdapted F (normalizedCharacter Z α ξ) := by
  intro t
  exact stronglyMeasurable_const.mul ((continuous_character ξ).comp_stronglyMeasurable (hZ t))

private theorem normalizedCharacter_integrable {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → State d}
    (hZ : StronglyAdapted F Z) (α : ℝ) (ξ : State d) (t : ℝ≥0) :
    Integrable (normalizedCharacter Z α ξ t) μ := by
  apply (integrable_const (Real.exp ((t : ℝ) * ‖ξ‖ ^ α))).mono'
  · exact ((normalizedCharacter_adapted hZ α ξ t).mono (F.le t)).aestronglyMeasurable
  · exact ae_of_all _ fun sample => by
      simp [normalizedCharacter, norm_character, Complex.norm_exp, Complex.mul_re]

private theorem martingale_of_setIntegral {Ω : Type u} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → E}
    (hM : StronglyAdapted F M) (hI : ∀ t, Integrable (M t) μ)
    (h : ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[F s] A →
        (∫ sample in A, M s sample ∂μ) = ∫ sample in A, M t sample ∂μ) :
    Martingale M F μ := by
  refine ⟨hM, fun s t hst => ?_⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (F.le s)
  · exact fun _ _ _ => integrable_condExp.integrableOn
  · exact fun _ _ _ => (hI s).integrableOn
  · intro A hA _
    rw [setIntegral_condExp (F.le s) (hI t) hA]
    exact (h s t hst A hA).symm
  · exact stronglyMeasurable_condExp.aestronglyMeasurable
  · exact (hM s).aestronglyMeasurable

private theorem normalizedCharacter_martingale {d : ℕ} {R : Realization.{u} d}
    {Z : ℝ≥0 → R.Ω → State d} {α : ℝ} (hZ : IsStableNoise R α Z)
    (ξ : State d) :
    Martingale (normalizedCharacter Z α ξ) R.filtration R.measure := by
  letI : MeasurableSpace R.Ω := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  refine martingale_of_setIntegral (normalizedCharacter_adapted hZ.1 α ξ)
    (normalizedCharacter_integrable hZ.1 α ξ) ?_
  intro s t hst A hA
  let Y : R.Ω → State d := fun sample => Z t sample - Z s sample
  let U : R.Ω → ℂ := A.indicator (character ξ ∘ Z s)
  have hU : Measurable[R.filtration s] U :=
    ((continuous_character ξ).measurable.comp (hZ.1 s).measurable).indicator hA
  have hY : Measurable Y :=
    ((hZ.1 t).measurable.mono (R.filtration.le t) le_rfl).sub
      ((hZ.1 s).measurable.mono (R.filtration.le s) le_rfl)
  obtain ⟨hind, hc⟩ := hZ.2.2 s t hst
  have hInd : IndepFun U Y R.measure := by
    rw [IndepFun_iff_Indep, Indep_iff]
    intro C D hC hD
    obtain ⟨B, hB, rfl⟩ := hC
    exact (Indep_iff _ _ _).1 hind _ _ (hU hB) hD
  have hEq := hInd.integral_fun_comp_mul_comp (f := id) (g := character ξ)
    (hU.mono (R.filtration.le s) le_rfl).aemeasurable hY.aemeasurable
    measurable_id.aestronglyMeasurable (continuous_character ξ).measurable.aestronglyMeasurable
  simp only [id_eq] at hEq
  have hProd : (fun sample => U sample * character ξ (Y sample)) =
      A.indicator (character ξ ∘ Z t) := by
    funext sample
    by_cases hs : sample ∈ A
    · simp only [U, Y, Set.indicator_of_mem hs, Function.comp_apply, ← character_add,
        add_sub_cancel]
    · simp [U, Set.indicator_of_notMem hs]
  rw [hProd, integral_indicator (R.filtration.le s _ hA), show
    (∫ sample, U sample ∂ R.measure) = ∫ sample in A, character ξ (Z s sample) ∂ R.measure
      from integral_indicator (R.filtration.le s _ hA),
    ← charFun_pushforward hY, hc] at hEq
  have hEq' : (∫ sample in A, character ξ (Z t sample) ∂ R.measure) =
      (∫ sample in A, character ξ (Z s sample) ∂ R.measure) *
        (Real.exp (-((t : ℝ) - (s : ℝ)) * ‖ξ‖ ^ α) : ℂ) := hEq
  have hExp : (Real.exp ((t : ℝ) * ‖ξ‖ ^ α) : ℂ) *
      (Real.exp (-((t : ℝ) - (s : ℝ)) * ‖ξ‖ ^ α) : ℂ) =
        (Real.exp ((s : ℝ) * ‖ξ‖ ^ α) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp only [normalizedCharacter, integral_const_mul, hEq']
  calc
    _ = (∫ sample in A, character ξ (Z s sample) ∂ R.measure) *
        (Real.exp ((s : ℝ) * ‖ξ‖ ^ α) : ℂ) := mul_comm _ _
    _ = _ := by rw [← hExp, mul_left_comm]


private theorem weighted_character_of_normalized_martingale {d : ℕ} {R : Realization.{u} d}
    {Z : ℝ≥0 → R.Ω → State d} (hZ : StronglyAdapted R.filtration Z)
    {α : ℝ} {ξ : State d}
    (hM : Martingale (normalizedCharacter Z α ξ) R.filtration R.measure) :
    letI := R.measurableSpace
    ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[R.filtration s] A →
      (∫ sample in A, character ξ (Z t sample - Z s sample) ∂ R.measure) =
        (R.measure A).toReal • (Real.exp (-((t : ℝ) - (s : ℝ)) * ‖ξ‖ ^ α) : ℂ) := by
  letI : MeasurableSpace R.Ω := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  intro s t hst A hA
  let W : R.Ω → ℂ := fun sample => character ξ (-Z s sample)
  have hW : StronglyMeasurable[R.filtration s] W :=
    (continuous_character ξ).comp_stronglyMeasurable (hZ s).neg
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hInt : Integrable (fun sample => B (W sample) (normalizedCharacter Z α ξ t sample))
      R.measure := by
    apply (hM.integrable t).norm.mono'
    · exact ((hW.mono (R.filtration.le s)).mul
        (hM.stronglyMeasurable t |>.mono (R.filtration.le t))).aestronglyMeasurable
    · exact ae_of_all _ fun sample => by simp [B, W, norm_mul, norm_character]
  have hCond := condExp_bilin_of_stronglyMeasurable_left B hW hInt (hM.integrable t)
  have hEq : _ =ᵐ[R.measure] (fun sample => B (W sample) (normalizedCharacter Z α ξ s sample)) :=
    hCond.trans ((hM.condExp_ae_eq hst).mono fun sample heq => congrArg (B (W sample)) heq)
  have hSet :
      (∫ sample in A, B (W sample) (normalizedCharacter Z α ξ t sample) ∂ R.measure) =
        ∫ sample in A, B (W sample) (normalizedCharacter Z α ξ s sample) ∂ R.measure := by
    rw [← setIntegral_condExp (R.filtration.le s) hInt hA]
    exact setIntegral_congr_ae (R.filtration.le s _ hA) (hEq.mono fun _ h _ => h)
  have hProd (r : ℝ≥0) (sample : R.Ω) :
      B (W sample) (normalizedCharacter Z α ξ r sample) =
        (Real.exp ((r : ℝ) * ‖ξ‖ ^ α) : ℂ) * character ξ (Z r sample - Z s sample) := by
    simp only [B, ContinuousLinearMap.mul_apply', W, normalizedCharacter]
    rw [mul_left_comm, ← character_add, sub_eq_neg_add]
  simp only [hProd, sub_self, character_zero, mul_one, integral_const_mul, setIntegral_const] at hSet
  have he : (Real.exp ((t : ℝ) * ‖ξ‖ ^ α) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_ne_zero ((t : ℝ) * ‖ξ‖ ^ α))
  apply mul_left_cancel₀ he
  change _ = _ * (R.measure.real A • _)
  rw [hSet, Algebra.mul_smul_comm, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring


private theorem stopped_compensated_bound {d : ℕ} (R : Realization.{u} d)
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hGood : ∀ᵐ sample ∂ R.measure, sample ∈ integrablePaths R b)
    (n : ℕ) (T : ℝ≥0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᵐ sample ∂ R.measure, ∀ t ≤ T,
      ‖stoppedProcess (fun t sample => f (R.process t sample) - f (R.process 0 sample) -
          ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample))
        (variationStop (driftVariation R b) n) t sample‖ ≤ K := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  obtain ⟨_, D, hD⟩ := stablePart_continuous_bounded hα hα₂ hf hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨2 * B + D * (T : ℝ) + C * ((n : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hGood] with sample hs
  intro t ht
  let U := (min (t : WithTop ℝ≥0) (variationStop (driftVariation R b) n sample)).untopA
  have hU : U ≤ t := WithTop.untopA_le (min_le_left _ _)
  have hV := driftVariation_properties R b sample
  have hStop := variationStop_bound hV.1 hV.2.1 hV.2.2 n t
  change driftVariation R b U sample ≤ _ at hStop
  rw [driftVariation_eq hs] at hStop
  have hBound : ‖∫ r in (0 : ℝ)..(U : ℝ), generator α b f (R.process r.toNNReal sample)‖ ≤
      D * (t : ℝ) + C * ((n : ℝ) + 1) := by
    let g : ℝ → ℝ := fun r => generator α b f (R.process r.toNNReal sample)
    let k : ℝ → ℝ := fun r => D + C * ‖b (R.process r.toNNReal sample)‖
    have hki : IntervalIntegrable k volume 0 (U : ℝ) :=
      intervalIntegrable_const.add ((hs.2 U).norm.const_mul C)
    have hkn (r : ℝ) : ‖g r‖ ≤ k r := by
      change ‖generator α b f (R.process r.toNNReal sample)‖ ≤ _
      rw [generator_split]
      exact (norm_add_le _ _).trans (add_le_add (hD _)
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))))
    rw [intervalIntegral.integral_of_le U.coe_nonneg]
    refine (norm_integral_le_of_norm_le hki.1 (ae_of_all _ hkn)).trans ?_
    rw [← intervalIntegral.integral_of_le U.coe_nonneg]
    change (∫ r in (0 : ℝ)..(U : ℝ), (fun _ : ℝ => D) r + C *
      ‖b (R.process r.toNNReal sample)‖) ≤ _
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hs.2 U).norm.const_mul C)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    linarith [mul_le_mul_of_nonneg_right (show (U : ℝ) ≤ (t : ℝ) from hU) hD0,
      mul_le_mul_of_nonneg_left hStop hC0]
  change ‖f (R.process U sample) - f (R.process 0 sample) -
    ∫ r in (0 : ℝ)..(U : ℝ), generator α b f (R.process r.toNNReal sample)‖ ≤ _
  have hF := (norm_sub_le (f (R.process U sample)) (f (R.process 0 sample))).trans
    (add_le_add (hB _) (hB _))
  have hDT := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (T : ℝ) from ht) hD0
  exact (norm_sub_le _ _).trans (by linarith only [hF, hBound, hDT])

private theorem stopped_compensated_integrable {d : ℕ} (R : Realization.{u} d)
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hGood : ∀ᵐ sample ∂ R.measure, sample ∈ integrablePaths R b)
    (n : ℕ) (t : ℝ≥0)
    (hAdapt : letI := R.measurableSpace
      StronglyMeasurable
      (stoppedProcess (fun t sample => f (R.process t sample) - f (R.process 0 sample) -
          ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample))
        (variationStop (driftVariation R b) n) t)) :
    Integrable (stoppedProcess (fun t sample => f (R.process t sample) - f (R.process 0 sample) -
          ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample))
        (variationStop (driftVariation R b) n) t) R.measure := by
  letI : MeasurableSpace R.Ω := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  obtain ⟨K, _, hK⟩ := stopped_compensated_bound R hα hα₂ hf hc hGood n t
  exact (integrable_const K).mono' hAdapt.aestronglyMeasurable
    (hK.mono fun _ hh => hh t le_rfl)

private theorem integrate_martingale_terminal {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m} {M v : ℝ≥0 → Ω → ℂ}
    (hM : Martingale M F μ) (hv : StronglyAdapted F v)
    {s t : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[F s] A)
    (hTerm : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M t p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hDiag : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ)) :
    (∫ sample in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample * M t sample) ∂μ) =
      ∫ sample in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample *
        M r.toNNReal sample) ∂μ := by
  have hle : (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod (μ.restrict A) ≤
      (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  refine (integral_integral_swap (hTerm.mono_measure hle)).symm.trans
    ((Eq.trans ?_ (integral_integral_swap (hDiag.mono_measure hle))))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hTerm.prod_right_ae, hDiag.prod_right_ae]
    with r hr hi hj
  have hsr : s ≤ r.toNNReal := by
    exact_mod_cast hr.1.le.trans (Real.le_coe_toNNReal r)
  have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
  have hAr : MeasurableSet[F r.toNNReal] A := F.mono hsr _ hA
  have hc := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) (hv r.toNNReal) hi (hM.integrable t)
  have he : μ[fun x => v r.toNNReal x * M t x | F r.toNNReal] =ᵐ[μ]
      (fun x => v r.toNNReal x * M r.toNNReal x) := by
    refine hc.trans ?_
    filter_upwards [hM.condExp_ae_eq hrt] with x hx
    simp only [ContinuousLinearMap.mul_apply', hx]
  rw [← setIntegral_condExp (F.le _) hi hAr]
  exact setIntegral_congr_ae (F.le _ _ hAr) (he.mono (fun _ h _ => h))

private theorem roundUpTime_le_iff (n : ℕ) (a v : ℝ≥0) :
    roundUpTime n (roundUpIndex n a) ≤ v ↔
      a ≤ roundUpTime n ⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊ := by
  change ((roundUpIndex n a : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ v ↔
    a ≤ (⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe (r₁ := a * _)]
  push_cast
  rw [← Nat.le_floor_iff (by positivity), roundUpIndex, Nat.ceil_le]

private theorem coe_untopA_eq {a : WithTop ℝ≥0} (ha : a ≠ ⊤) :
    (a.untopA : WithTop ℝ≥0) = a := by
  obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.1 ha
  rfl

private theorem cappedTime_le {a : WithTop ℝ≥0} {T v : ℝ≥0} (hv : v < T) :
    (min (T : WithTop ℝ≥0) a).untopA ≤ v ↔ a ≤ (v : WithTop ℝ≥0) := by
  have ht : min (T : WithTop ℝ≥0) a ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  rw [← WithTop.coe_le_coe, coe_untopA_eq ht, min_le_iff]
  simp only [WithTop.coe_le_coe, hv.not_ge, false_or]

private theorem roundUpStop {Ω : Type u} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (T : ℝ≥0) (n : ℕ) :
    IsStoppingTime F (fun sample => ↑(min (roundUpTime n
      (roundUpIndex n (min (T : WithTop ℝ≥0) (τ sample)).untopA)) T : ℝ≥0)) := by
  intro v
  by_cases hv : T ≤ v
  · convert @MeasurableSet.univ Ω (F v) using 1
    exact Set.eq_univ_of_forall fun sample => WithTop.coe_le_coe.2 ((min_le_right _ _).trans hv)
  · have hv' : v < T := lt_of_not_ge hv
    let q := roundUpTime n ⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊
    have hq : q ≤ v := by
      change (⌊(v : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ v
      rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
      push_cast
      exact Nat.floor_le (by positivity)
    convert F.mono hq _ (hτ q) using 1
    ext sample
    simp only [Set.mem_setOf_eq, WithTop.coe_le_coe, min_le_iff, hv, or_false]
    rw [roundUpTime_le_iff, cappedTime_le (hq.trans_lt hv')]

private theorem sample_at_bounded_stop {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℝ≥0 → Ω → E} (hM : Martingale M F μ)
    (hRight : ∀ᵐ sample ∂μ, ∀ t, Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    {T : ℝ≥0} (hT : ∀ sample, τ sample ≤ (T : WithTop ℝ≥0)) :
    Integrable (stoppedValue M τ) μ ∧
      ∀ B, MeasurableSet[hτ.measurableSpace] B →
        (∫ sample in B, stoppedValue M τ sample ∂μ) = ∫ sample in B, M T sample ∂μ := by
  let q (n : ℕ) (sample : Ω) : WithTop ℝ≥0 := (min (roundUpTime n
    (roundUpIndex n (min (T : WithTop ℝ≥0) (τ sample)).untopA)) T : ℝ≥0)
  have hq (n : ℕ) : IsStoppingTime F (q n) := roundUpStop hτ T n
  have hqT (n : ℕ) (sample : Ω) : q n sample ≤ (T : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.2 (min_le_right _ _)
  have hτq (n : ℕ) : τ ≤ q n := by
    intro sample
    have hn : τ sample ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hT sample)
    change τ sample ≤ ((min (roundUpTime n
      (roundUpIndex n (min (T : WithTop ℝ≥0) (τ sample)).untopA)) T : ℝ≥0) : WithTop ℝ≥0)
    have he := coe_untopA_eq hn
    rw [min_eq_right (hT sample)]
    have hle : (τ sample).untopA ≤ min (roundUpTime n (roundUpIndex n (τ sample).untopA)) T :=
      le_min (roundUpTime_bounds n _).1 (WithTop.untopA_le (hT sample))
    exact he ▸ (WithTop.coe_le_coe.2 hle)
  let G (n : ℕ) := (hq n).measurableSpace
  have hG (n : ℕ) : G n ≤ m := (hq n).measurableSpace_le
  let V (n : ℕ) := stoppedValue M (q n)
  have hEq (n : ℕ) : V n =ᵐ[μ] μ[M T | G n] := by
    apply hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hq n) (hqT n)
    refine (Set.countable_range (fun k : ℕ =>
      ((min (roundUpTime n k) T : ℝ≥0) : WithTop ℝ≥0))).mono ?_
    rintro _ ⟨sample, rfl⟩
    exact ⟨roundUpIndex n (min (T : WithTop ℝ≥0) (τ sample)).untopA, rfl⟩
  have hInt (n : ℕ) : Integrable (V n) μ := integrable_condExp.congr (hEq n).symm
  let W (n : ℕ) := μ[(fun sample => ‖M T sample‖) | G n]
  have hW : UniformIntegrable W 1 μ :=
    (hM.integrable T).norm.uniformIntegrable_condExp hG
  have hDom (n : ℕ) : (fun sample => ‖V n sample‖) ≤ᵐ[μ] fun sample => ‖W n sample‖ := by
    filter_upwards [hEq n, norm_condExp_le (m := G n) (μ := μ) (M T)] with sample he hn
    rw [he]
    exact hn.trans (le_abs_self _)
  have hUI : UnifIntegrable V 1 μ := by
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := hW.2.1 hε
    refine ⟨δ, hd, fun n B hB hμB => ?_⟩
    refine (eLpNorm_mono_ae ?_).trans (hδ n B hB hμB)
    filter_upwards [hDom n] with sample hsample
    by_cases hsampleB : sample ∈ B
    · simpa only [Set.indicator_of_mem hsampleB] using hsample
    · simp only [Set.indicator_of_notMem hsampleB, norm_zero, le_refl]
  have hLim : ∀ᵐ sample ∂μ, Tendsto (fun n => V n sample) atTop (𝓝 (stoppedValue M τ sample)) := by
    filter_upwards [hRight] with sample hsample
    let a := (τ sample).untopA
    have ha : a ≤ T := WithTop.untopA_le (hT sample)
    have hround : Tendsto (fun n => roundUpTime n (roundUpIndex n a)) atTop (𝓝 a) := by
      apply NNReal.tendsto_coe.1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (h := fun n : ℕ => (a : ℝ) + 1 / ((n : ℝ) + 1)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact fun n => (roundUpTime_bounds n a).1
      · exact fun n => (roundUpTime_bounds n a).2
    have hconv : Tendsto (fun n => min (roundUpTime n (roundUpIndex n a)) T) atTop
        (𝓝[≥] a) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa [min_eq_left ha] using hround.min (tendsto_const_nhds (x := T))
      · exact Eventually.of_forall fun n => le_min (roundUpTime_bounds n a).1 ha
    have hrc : ContinuousWithinAt (fun r => M r sample) (Set.Ici a) a := by
      have he : insert a (Set.Ioi a) = Set.Ici a := by
        ext r
        simp [le_iff_lt_or_eq, eq_comm, or_comm]
      rw [← he, continuousWithinAt_insert_self]
      exact hsample a
    simp only [V, q, stoppedValue, min_eq_right (hT sample)]
    exact hrc.tendsto.comp hconv
  have hMem : MemLp (stoppedValue M τ) 1 μ := by
    have hU : UniformIntegrable V 1 μ := by
      refine ⟨fun n => (hInt n).1, hUI, ?_⟩
      obtain ⟨C, hC⟩ := hW.2.2
      exact ⟨C, fun n => (eLpNorm_mono_ae (hDom n)).trans (hC n)⟩
    exact hU.memLp_of_ae_tendsto hLim
  refine ⟨memLp_one_iff_integrable.1 hMem, fun B hB => ?_⟩
  have hLp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hInt n).1) hMem hUI hLim
  have hConv := tendsto_setIntegral_of_L1' (stoppedValue M τ) hMem.1
    (Eventually.of_forall hInt) hLp B
  have hSame (n : ℕ) : (∫ sample in B, V n sample ∂μ) = ∫ sample in B, M T sample ∂μ := by
    have hBG : MeasurableSet[G n] B := hτ.measurableSpace_mono (hq n) (hτq n) _ hB
    exact (integral_congr_ae (ae_restrict_of_ae (hEq n))).trans
      (setIntegral_condExp (hG n) (hM.integrable T) hBG)
  simp_rw [hSame] at hConv
  exact tendsto_nhds_unique hConv tendsto_const_nhds

private theorem stopped_martingale_rightContinuous {d : ℕ} (R : Realization.{u} d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℝ≥0 → R.Ω → E} (hM : Martingale M R.filtration R.measure)
    (hRight : ∀ᵐ sample ∂ R.measure, ∀ t, Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)))
    {τ : R.Ω → WithTop ℝ≥0} (hτ : IsStoppingTime R.filtration τ) :
    Martingale (stoppedProcess M τ) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  have hi (t : ℝ≥0) : Integrable (stoppedProcess M τ t) R.measure :=
    (sample_at_bounded_stop hM hRight
      ((isStoppingTime_const _ t).min hτ) (T := t) (fun _ => min_le_left _ _)).1
  refine martingale_of_setIntegral
    (stoppedProcess_adapted_rightContinuous R hM.stronglyAdapted hRight hτ) hi ?_
  intro s t hst A hA
  symm
  let B := A ∩ {sample | (s : WithTop ℝ≥0) ≤ τ sample}
  let C := A \ B
  have hAs : MeasurableSet[(isStoppingTime_const R.filtration s).measurableSpace] A := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hB₀ := IsStoppingTime.measurableSet_inter_le (isStoppingTime_const R.filtration s) hτ A hAs
  have hBσ : MeasurableSet[((isStoppingTime_const R.filtration s).min hτ).measurableSpace] B := hB₀
  have hBτ : MeasurableSet[((isStoppingTime_const R.filtration t).min hτ).measurableSpace] B :=
    IsStoppingTime.measurableSpace_mono _ _ (fun _ => min_le_min_right _ (WithTop.coe_le_coe.2 hst)) _ hBσ
  have hB : MeasurableSet B := ((isStoppingTime_const R.filtration s).min hτ).measurableSpace_le _ hBσ
  have hC : MeasurableSet C := (R.filtration.le _ _ hA).diff hB
  have hUnion : B ∪ C = A := Set.union_diff_cancel (Set.inter_subset_left)
  have hDis : Disjoint B C := Set.disjoint_sdiff_right
  have hEq : (∫ sample in C, stoppedProcess M τ t sample ∂ R.measure) =
      ∫ sample in C, stoppedProcess M τ s sample ∂ R.measure := by
    apply setIntegral_congr_fun hC
    intro sample hsample
    have h : τ sample ≤ (s : WithTop ℝ≥0) := by
      apply le_of_not_ge
      exact fun hh => hsample.2 ⟨hsample.1, hh⟩
    rw [stoppedProcess, stoppedProcess, min_eq_right h, min_eq_right
      (h.trans (WithTop.coe_le_coe.2 hst))]
  rw [← hUnion, setIntegral_union hDis hC (hi t).integrableOn (hi t).integrableOn,
    setIntegral_union hDis hC (hi s).integrableOn (hi s).integrableOn, hEq]
  congr 1
  have ht' := (sample_at_bounded_stop hM hRight
    ((isStoppingTime_const R.filtration t).min hτ) (T := t) (fun _ => min_le_left _ _)).2 B hBτ
  have hs' := (sample_at_bounded_stop hM hRight
    ((isStoppingTime_const R.filtration s).min hτ) (T := t)
      (fun _ => (min_le_left _ _).trans (WithTop.coe_le_coe.2 hst))).2 B hBσ
  exact ht'.trans hs'.symm

private theorem stopped_rightContinuous {Ω : Type*} {E : Type*} [TopologicalSpace E]
    {M : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0} {sample : Ω}
    (hM : ∀ t, Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample))) :
    ∀ t, Tendsto (fun r => stoppedProcess M τ r sample) (𝓝[>] t)
      (𝓝 (stoppedProcess M τ t sample)) := by
  intro t
  by_cases hτ : τ sample ≤ (t : WithTop ℝ≥0)
  · rw [stoppedProcess_eq_of_ge hτ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (a := t) (s := Set.Ioi t)] with r hr
    exact (stoppedProcess_eq_of_ge (hτ.trans (WithTop.coe_le_coe.2 hr.le))).symm
  · rw [stoppedProcess_eq_of_le (le_of_not_ge hτ)]
    refine (hM t).congr' ?_
    by_cases htop : τ sample = ⊤
    · exact Filter.Eventually.of_forall fun r => (stoppedProcess_eq_of_le (by rw [htop]; exact le_top)).symm
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 htop
      have hat : t < a := WithTop.coe_lt_coe.1 (ha ▸ lt_of_not_ge hτ)
      filter_upwards [(eventually_lt_nhds hat).filter_mono nhdsWithin_le_nhds] with r hr
      exact (stoppedProcess_eq_of_le (ha ▸ WithTop.coe_le_coe.2 hr.le)).symm

private theorem bounded_stop_of_local_martingale {d : ℕ} (R : Realization.{u} d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℝ≥0 → R.Ω → E}
    (hM : StronglyAdapted R.filtration M)
    (hRight : ∀ᵐ sample ∂ R.measure, ∀ t, Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)))
    (hLocal : Locally (fun N => Martingale N R.filtration R.measure ∧
      ∀ t, Integrable (N t) R.measure) R.filtration M R.measure)
    {τ : R.Ω → WithTop ℝ≥0} (hτ : IsStoppingTime R.filtration τ)
    (hBound : ∀ T : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ sample ∂ R.measure, ∀ t ≤ T, ‖stoppedProcess M τ t sample‖ ≤ B) :
    Martingale (stoppedProcess M τ) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  let L := stoppedProcess M τ
  have hL := stoppedProcess_adapted_rightContinuous R hM hRight hτ
  have hLi (t : ℝ≥0) : Integrable (L t) R.measure := by
    obtain ⟨B, _, hB⟩ := hBound t
    exact (integrable_const B).mono' ((hL t).mono (R.filtration.le t)).aestronglyMeasurable
      (hB.mono fun _ h => h t le_rfl)
  obtain ⟨σ, hσ, hσM⟩ := hLocal
  let N := fun n => stoppedProcess (fun t => {sample | ⊥ < σ n sample}.indicator (M t)) (σ n)
  let Q := fun n => stoppedProcess (N n) τ
  have hQ (n : ℕ) : Martingale (Q n) R.filtration R.measure := by
    apply stopped_martingale_rightContinuous R (hσM n).1 ?_ hτ
    filter_upwards [hRight] with sample hs
    apply stopped_rightContinuous
    by_cases hp : sample ∈ {sample | ⊥ < σ n sample}
    · simpa only [Set.indicator_of_mem hp] using hs
    · simpa only [Set.indicator_of_notMem hp] using
        (fun t : ℝ≥0 => (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : E)) (𝓝[>] t) (𝓝 0)))
  have hQeq (n : ℕ) (t : ℝ≥0) (sample : R.Ω) :
      Q n t sample = {sample | ⊥ < σ n sample}.indicator
        (stoppedProcess L (σ n) t) sample := by
    simp only [Q, N, L, stoppedProcess_indicator_comm', stoppedProcess_stoppedProcess, inf_comm]
  refine martingale_of_setIntegral hL hLi ?_
  intro s t hst A hA
  have hLim (r : ℝ≥0) : Tendsto (fun n => ∫ sample in A, Q n r sample ∂ R.measure) atTop
      (𝓝 (∫ sample in A, L r sample ∂ R.measure)) := by
    obtain ⟨B, hB0, hB⟩ := hBound r
    apply tendsto_integral_of_dominated_convergence (fun _ : R.Ω => B)
      (fun n => ((hQ n).integrable r).aestronglyMeasurable.restrict) (integrable_const _)
    · intro n
      refine ae_restrict_of_ae (hB.mono fun sample hs => ?_)
      rw [hQeq]
      by_cases hp : sample ∈ {sample | ⊥ < σ n sample}
      · rw [Set.indicator_of_mem hp]
        exact hs _ (WithTop.untopA_le (min_le_left _ _))
      · simpa only [Set.indicator_of_notMem hp, norm_zero] using hB0
    · refine ae_restrict_of_ae (hσ.tendsto_top.mono fun sample hs => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(WithTop.tendsto_nhds_top_iff _).1 hs r] with n hn
      rw [hQeq, Set.indicator_of_mem, stoppedProcess_eq_of_le hn.le]
      exact (show (⊥ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) from bot_le).trans_lt hn
  apply tendsto_nhds_unique (hLim s)
  exact (hLim t).congr fun n => ((hQ n).setIntegral_eq hst hA).symm

private def fourierCharacter {d : ℕ} (ξ x : State d) : ℂ :=
  character ((2 * Real.pi) • ξ) x

private theorem fourierCharacter_eq {d : ℕ} (ξ x : State d) :
    fourierCharacter ξ x = Complex.exp ((↑(2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) := by
  simp [fourierCharacter, character, real_inner_smul_right]

private theorem fourier_eq_character {d : ℕ} (g : State d → ℂ) (ξ : State d) :
    𝓕 g ξ = ∫ x, fourierCharacter (-ξ) x * g x := by
  simp only [Real.fourier_eq', fourierCharacter_eq, inner_neg_right, mul_neg, neg_mul, smul_eq_mul]

private theorem fourierInv_eq_character {d : ℕ} (g : State d → ℂ) (x : State d) :
    𝓕⁻ g x = ∫ ξ, fourierCharacter ξ x * g ξ := by
  simp only [Real.fourierInv_eq', fourierCharacter_eq, real_inner_comm, smul_eq_mul]

private theorem fourierCharacter_add_frequency {d : ℕ} (ξ η x : State d) :
    fourierCharacter (ξ + η) x = fourierCharacter ξ x * fourierCharacter η x := by
  simp only [fourierCharacter_eq, inner_add_right, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]

private theorem fourierCharacter_smul {d : ℕ} (a : ℝ) (ξ x : State d) :
    fourierCharacter ξ (a • x) = fourierCharacter (a • ξ) x := by
  simp only [fourierCharacter_eq, real_inner_smul_left, real_inner_smul_right]

private theorem fourier_modulate_dilate {d : ℕ} (g : State d → ℂ) {R : ℝ} (hR : 0 < R)
    (ξ η : State d) :
    (𝓕 (fun x => fourierCharacter ξ x * g (R⁻¹ • x))) η =
      (R ^ Module.finrank ℝ (State d)) • (𝓕 g) (R • (η - ξ)) := by
  rw [fourier_eq_character, fourier_eq_character, ← Measure.integral_comp_inv_smul_of_nonneg
    volume _ hR.le]
  congr 1
  funext x
  rw [← mul_assoc, ← fourierCharacter_add_frequency, fourierCharacter_smul,
    ← smul_neg, smul_smul]
  suffices h : -η + ξ = -(η - ξ) by rw [h, inv_mul_cancel₀ hR.ne', one_smul]
  abel

private theorem fourier_inverse_smooth {d : ℕ} {f : State d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (𝓕⁻ (𝓕 f)) = f := by
  exact hf.continuous.fourierInv_fourier_eq (hc.toSchwartzMap hf).integrable
    (𝓕 (hc.toSchwartzMap hf)).integrable

private theorem inverse_smooth_derivative {d : ℕ} {f : State d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x v : State d) :
    fderiv ℝ f x v =
      ∫ ξ, fourierCharacter ξ x *
        ((↑(2 * Real.pi * ⟪ξ, v⟫_ℝ) : ℂ) * Complex.I * (𝓕 f) ξ) := by
  let F := 𝓕 (hc.toSchwartzMap hf)
  let L := -(innerSL ℝ : State d →L[ℝ] State d →L[ℝ] ℝ)
  have hF (ξ : State d) : F ξ = (𝓕 f) ξ := rfl
  have hFI : Integrable (𝓕 f) := F.integrable
  have hF1 : Integrable (fun ξ => ‖ξ‖ * ‖(𝓕 f) ξ‖) := by
    simpa only [pow_one, hF] using F.integrable_pow_mul volume 1
  have heq : (𝓕⁻ (𝓕 f)) =
      VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ (𝓕 f) := by
    rfl
  conv_lhs => rw [← fourier_inverse_smooth hf hc, heq,
    VectorFourier.fderiv_fourierIntegral L hFI hF1]
  have hInt : Integrable (fun ξ => Real.fourierChar (-L ξ x) •
      VectorFourier.fourierSMulRight L (𝓕 f) ξ) := by
    apply ((hF1.const_mul (2 * Real.pi * ‖L‖)).mono' ?_ ?_)
    · exact ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).fun_smul
        hFI.aestronglyMeasurable.fourierSMulRight
    · refine ae_of_all _ fun ξ => ?_
      rw [Circle.norm_smul (Real.fourierChar (-L ξ x))
        (VectorFourier.fourierSMulRight L (𝓕 f) ξ), ← mul_assoc]
      exact VectorFourier.norm_fourierSMulRight_le L (𝓕 f) ξ
  change (∫ ξ, Real.fourierChar (-L ξ x) • VectorFourier.fourierSMulRight L (𝓕 f) ξ) v = _
  refine (ContinuousLinearMap.integral_apply hInt v).trans ?_
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [L, ContinuousLinearMap.neg_apply, neg_neg, VectorFourier.fourierSMulRight,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_neg,
    neg_smul, innerSL_apply_apply ℝ, real_inner_comm ξ x, Circle.smul_def, Real.fourierChar_apply,
    fourierCharacter_eq, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private def spectralDrift {d : ℕ} (α : ℝ) (ξ v : State d) : ℂ :=
  -(((2 * Real.pi * ‖ξ‖) ^ α : ℝ) : ℂ) +
    (↑(2 * Real.pi * ⟪ξ, v⟫_ℝ) : ℂ) * Complex.I

set_option maxHeartbeats 1600000 in
private theorem generator_fourier_formula {d : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hα₂ : α ≤ 2) (b : State d → State d)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : State d) :
    generator α b f x =
      (∫ ξ, (fourierCharacter ξ x * spectralDrift α ξ (b x)) *
        (𝓕 fun y => (f y : ℂ)) ξ).re := by
  let fc : State d → ℂ := fun y => (f y : ℂ)
  have hs : HasCompactSupport fc := hc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp hf
  let F := 𝓕 (hs.toSchwartzMap hd)
  have hF (ξ : State d) : F ξ = (𝓕 fc) ξ := rfl
  let v := b x
  let B : State d → ℂ := fun ξ => fourierCharacter ξ x *
    ((↑(2 * Real.pi * ⟪ξ, v⟫_ℝ) : ℂ) * Complex.I * (𝓕 fc) ξ)
  let A : State d → ℂ := fun ξ => fourierCharacter ξ x * multiplier α f ξ
  have hA : Integrable A := by
    apply (integrable_multiplier hα hα₂ hf hc).norm.mono'
    · exact ((by
        simp only [fourierCharacter_eq]
        fun_prop : Continuous (fun ξ => fourierCharacter ξ x)).aestronglyMeasurable.mul
        (integrable_multiplier hα hα₂ hf hc).aestronglyMeasurable)
    · exact ae_of_all _ fun ξ => by simp [A, fourierCharacter, norm_mul, norm_character]
  have hB : Integrable B := by
    have h := (F.integrable_pow_mul volume 1).const_mul (2 * Real.pi * ‖v‖)
    apply h.mono'
    · have hCont : Continuous B := by
        change Continuous (fun ξ => fourierCharacter ξ x *
          ((↑(2 * Real.pi * ⟪ξ, v⟫_ℝ) : ℂ) * Complex.I * F ξ))
        simp only [fourierCharacter_eq]
        fun_prop (disch := exact F.continuous)
      exact hCont.aestronglyMeasurable
    · refine ae_of_all _ fun ξ => ?_
      have hh := abs_real_inner_le_norm ξ v
      simp only [B, fourierCharacter, norm_mul, norm_character, one_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ 2 * Real.pi from by positivity), pow_one, hF]
      rw [abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      calc
        2 * Real.pi * |⟪ξ, v⟫_ℝ| * ‖𝓕 fc ξ‖ ≤
            2 * Real.pi * (‖ξ‖ * ‖v‖) * ‖𝓕 fc ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (norm_nonneg _)
        _ = 2 * Real.pi * ‖v‖ * (‖ξ‖ * ‖𝓕 fc ξ‖) := by ring
  have hD : (fderiv ℝ fc x v).re = fderiv ℝ f x v := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt
    rw [show fc = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
    rfl
  have he : (fun ξ => (fourierCharacter ξ x * spectralDrift α ξ v) * (𝓕 fc) ξ) = A + B := by
    funext ξ
    simp only [A, B, spectralDrift, multiplier, Pi.add_apply, fc]
    ring
  change generator α b f x = (∫ ξ, (fourierCharacter ξ x * spectralDrift α ξ v) * (𝓕 fc) ξ).re
  rw [he]
  change generator α b f x = (∫ ξ, A ξ + B ξ).re
  rw [integral_add hA hB, Complex.add_re, generator_split, stablePart_formula]
  change (𝓕⁻ (multiplier α f) x).re + fderiv ℝ f x v = _
  rw [fourierInv_eq_character]
  change (∫ ξ, A ξ).re + fderiv ℝ f x v = (∫ ξ, A ξ).re + (∫ ξ, B ξ).re
  rw [← hD, inverse_smooth_derivative hd hs]

private theorem continuous_spectralDrift {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun p : State d × State d => spectralDrift α p.1 p.2) := by
  have hr : Continuous (fun p : State d × State d => (2 * Real.pi * ‖p.1‖) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hα
  unfold spectralDrift
  exact (Complex.continuous_ofReal.comp hr).neg.add (by fun_prop)

private theorem continuous_spectralDrift_frequency {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (v : State d) : Continuous (fun ξ : State d => spectralDrift α ξ v) := by
  have hr : Continuous (fun ξ : State d => (2 * Real.pi * ‖ξ‖) ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hα
  unfold spectralDrift
  exact (Complex.continuous_ofReal.comp hr).neg.add (by fun_prop)

private theorem norm_spectralDrift_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    (ξ v : State d) :
    ‖spectralDrift α ξ v‖ ≤ (1 + (2 * Real.pi * ‖ξ‖)^2) + 2 * Real.pi * (‖ξ‖ * ‖v‖) := by
  let q := 2 * Real.pi * ‖ξ‖
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : q ^ α ≤ 1 + q^2 := by
    by_cases h : 1 ≤ q
    · have hh := Real.rpow_le_rpow_of_exponent_le h hα₂
      rw [Real.rpow_two] at hh
      linarith
    · have hh := Real.rpow_le_one hq (le_of_not_ge h) hα
      linarith [sq_nonneg q]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ?_
  · change ‖-((q ^ α : ℝ) : ℂ)‖ ≤ _
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg hq α), q] using hp
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ v) (by positivity)

private theorem norm_translated_spectralDrift {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    (ξ η v : State d) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖spectralDrift α (ξ + a • η) v‖ ≤
      ((1 + 2 * (2 * Real.pi)^2 * (‖ξ‖^2 + 1)) +
         2 * Real.pi * (‖ξ‖ + 1) * ‖v‖) * (1 + ‖η‖^2) := by
  have hp : 0 ≤ 2 * Real.pi := by positivity
  have hnorm : ‖ξ + a • η‖ ≤ ‖ξ‖ + ‖η‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha'
  have hnorm2 : ‖ξ + a • η‖^2 ≤ 2 * (‖ξ‖^2 + ‖η‖^2) := by
    calc
      _ ≤ (‖ξ‖ + ‖η‖)^2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖ξ‖ - ‖η‖)]
  have hnorm1 : ‖ξ‖ + ‖η‖ ≤ (‖ξ‖ + 1) * (1 + ‖η‖^2) := by
    have he : ‖η‖ ≤ 1 + ‖η‖^2 := by nlinarith [sq_nonneg (‖η‖ - 1)]
    nlinarith [mul_nonneg (norm_nonneg ξ) (sq_nonneg ‖η‖)]
  refine (norm_spectralDrift_le hα hα₂ _ _).trans ?_
  rw [mul_pow, add_mul]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ 1 + (2 * Real.pi)^2 * (2 * (‖ξ‖^2 + ‖η‖^2)) := by gcongr
      _ ≤ _ := by
        have hh := mul_nonneg (sq_nonneg (2 * Real.pi)) (sq_nonneg ‖ξ‖)
        nlinarith [mul_nonneg hh (sq_nonneg ‖η‖), sq_nonneg ‖η‖]
  · calc
      _ ≤ 2 * Real.pi * (((‖ξ‖ + 1) * (1 + ‖η‖^2)) * ‖v‖) := by gcongr; exact hnorm.trans hnorm1
      _ = _ := by ring

private def spectralIntegral {d : ℕ} (α : ℝ) (g : State d → ℂ) (x v : State d) : ℂ :=
  ∫ η, (fourierCharacter η x * spectralDrift α η v) * (𝓕 g) η

private theorem spectralIntegral_modulated {d : ℕ} (α : ℝ) (g : State d → ℂ)
    {a : ℝ} (ha : 0 < a) (ξ x v : State d) :
    spectralIntegral α (fun y => fourierCharacter ξ y * g (a⁻¹ • y)) x v =
      ∫ η, (fourierCharacter (ξ + a⁻¹ • η) x * spectralDrift α (ξ + a⁻¹ • η) v) *
        (𝓕 g) η := by
  let H : State d → ℂ := fun η =>
    (fourierCharacter (ξ + a⁻¹ • η) x * spectralDrift α (ξ + a⁻¹ • η) v) * (𝓕 g) η
  let J : State d → ℂ := fun η => (fourierCharacter η x * spectralDrift α η v) *
    (𝓕 g) (a • (η - ξ))
  have hJ (η : State d) : J (η + ξ) = H (a • η) := by
    simp [J, H, inv_smul_smul₀ ha.ne', add_comm]
  unfold spectralIntegral
  simp_rw [fourier_modulate_dilate g ha]
  have he : (fun η => fourierCharacter η x * spectralDrift α η v *
      (a ^ Module.finrank ℝ (State d) • (𝓕 g) (a • (η - ξ)))) = fun η => a ^ Module.finrank ℝ (State d) • J η := by
    funext η
    change (_ : ℂ) * (_ : ℝ) • (_ : ℂ) = _
    exact mul_smul_comm _ _ _
  rw [he, integral_smul, ← integral_add_right_eq_self J ξ]
  simp_rw [hJ]
  have hh := Measure.integral_comp_smul_of_nonneg volume H a (hR := ha.le)
  rw [hh, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]

set_option maxHeartbeats 1200000 in
private theorem spectralIntegral_cutoff_bound_limit {d : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (hα₂ : α ≤ 2) {g : State d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (g0 : g 0 = 1) (ξ : State d) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n : ℕ, ∀ x v : State d,
      ‖spectralIntegral α (fun y => fourierCharacter ξ y * g (((n : ℝ) + 1)⁻¹ • y)) x v‖
      ≤ C * (1 + ‖v‖)) ∧
    ∀ x v : State d, Tendsto (fun n : ℕ =>
      spectralIntegral α (fun y => fourierCharacter ξ y * g (((n : ℝ) + 1)⁻¹ • y)) x v)
      atTop (𝓝 (fourierCharacter ξ x * spectralDrift α ξ v)) := by
  let F := 𝓕 (hc.toSchwartzMap hg)
  let B : State d → ℝ := fun η => ‖F η‖ + ‖η‖^2 * ‖F η‖
  have hBi : Integrable B := F.integrable.norm.add (F.integrable_pow_mul volume 2)
  let C₀ := 1 + 2 * (2 * Real.pi)^2 * (‖ξ‖^2 + 1) + 2 * Real.pi * (‖ξ‖ + 1)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have h₀ (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have h₁ (n : ℕ) : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    exact Or.inr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  let S (x v : State d) (a : ℝ) (η : State d) :=
    (fourierCharacter (ξ + a • η) x * spectralDrift α (ξ + a • η) v) * F η
  have hInt (x v : State d) : Integrable (fun η => (C₀ * (1 + ‖v‖)) * B η) :=
    hBi.const_mul _
  have hBd (x v : State d) (n : ℕ) (η : State d) :
      ‖S x v (((n : ℝ) + 1)⁻¹) η‖ ≤ C₀ * (1 + ‖v‖) * B η := by
    dsimp [S]
    simp only [norm_mul, fourierCharacter, norm_character, one_mul]
    refine (mul_le_mul_of_nonneg_right
      (norm_translated_spectralDrift hα hα₂ ξ η v (inv_nonneg.mpr (h₀ n).le) (h₁ n))
      (norm_nonneg _)).trans ?_
    have hh : (1 + 2 * (2 * Real.pi)^2 * (‖ξ‖^2 + 1)) +
        2 * Real.pi * (‖ξ‖ + 1) * ‖v‖ ≤ C₀ * (1 + ‖v‖) := by
      dsimp [C₀]
      have hA : 0 ≤ 1 + 2 * (2 * Real.pi)^2 * (‖ξ‖^2 + 1) := by positivity
      have hB : 0 ≤ 2 * Real.pi * (‖ξ‖ + 1) := by positivity
      nlinarith [mul_nonneg hA (norm_nonneg v)]
    calc
      _ ≤ (C₀ * (1 + ‖v‖) * (1 + ‖η‖^2)) * ‖F η‖ := by gcongr
      _ = _ := by dsimp [B]; ring
  have hS (x v : State d) (a : ℝ) : Continuous (S x v a) := by
    have hχ : Continuous (fun η : State d => fourierCharacter (ξ + a • η) x) := by
      simp only [fourierCharacter_eq]
      fun_prop
    have hκ : Continuous (fun η : State d => (ξ + a • η, v)) := by fun_prop
    exact (hχ.mul ((continuous_spectralDrift hα).comp hκ)).mul F.continuous
  have hMn (η : State d) : 0 ≤ B η := by dsimp [B]; positivity
  refine ⟨C₀ * (∫ η, B η), mul_nonneg hC₀ (integral_nonneg hMn), ?_, ?_⟩
  · intro n x v
    rw [spectralIntegral_modulated α g (h₀ n)]
    change ‖∫ η, S x v (((n : ℝ) + 1)⁻¹) η‖ ≤ _
    refine (norm_integral_le_of_norm_le (hInt x v) (ae_of_all _ (hBd x v n))).trans_eq ?_
    rw [integral_const_mul]
    ring
  · intro x v
    simp_rw [spectralIntegral_modulated α g (h₀ _)]
    change Tendsto (fun n : ℕ => ∫ η, S x v (((n : ℝ) + 1)⁻¹) η) atTop _
    have hLim (η : State d) : Tendsto (fun n : ℕ => S x v (((n : ℝ) + 1)⁻¹) η)
        atTop (𝓝 (fourierCharacter ξ x * spectralDrift α ξ v * F η)) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hη : Tendsto (fun n : ℕ => ξ + ((n : ℝ) + 1)⁻¹ • η) atTop (𝓝 ξ) := by
        simpa only [one_div, zero_smul, add_zero] using (tendsto_const_nhds (x := ξ)).add
          (h.smul (tendsto_const_nhds (x := η)))
      have hχ : Continuous (fun ζ => fourierCharacter ζ x) := by
        simp only [fourierCharacter_eq]
        fun_prop
      have hκ : Continuous (fun ζ => spectralDrift α ζ v) :=
        continuous_spectralDrift_frequency hα v
      exact ((hχ.continuousAt.tendsto.comp hη).mul (hκ.continuousAt.tendsto.comp hη)).mul
        tendsto_const_nhds
    have hD := tendsto_integral_of_dominated_convergence _ (fun n => (hS x v _).aestronglyMeasurable)
      (hInt x v) (fun n => ae_of_all _ (hBd x v n)) (ae_of_all _ hLim)
    have he : (∫ η, F η) = 1 := by
      have h := congrFun (fourier_inverse_smooth hg hc) (0 : State d)
      rw [fourierInv_eq_character] at h
      change (∫ η, (𝓕 g) η) = 1
      simpa [fourierCharacter, character, g0] using h
    simpa only [integral_const_mul, he, mul_one] using hD

private theorem martingale_product_integral {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m}
    {M W v : ℝ≥0 → Ω → ℂ}
    (hM : Martingale M F μ) (hW : StronglyAdapted F W) (hv : StronglyAdapted F v)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (hCoeff : ∀ᵐ sample ∂μ, W t sample = W s sample +
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample)
    (hCross : Integrable (fun sample => W s sample * M t sample) μ)
    (hDiag : Integrable (fun sample => W s sample * M s sample) μ)
    (hTerm : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M t p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hInt : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ)) :
    (∫ sample in A, W t sample * M t sample ∂μ) =
      (∫ sample in A, W s sample * M s sample ∂μ) +
      ∫ sample in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample *
        M r.toNNReal sample) ∂μ := by
  have hSet : (∫ sample in A, W s sample * M t sample ∂μ) =
      ∫ sample in A, W s sample * M s sample ∂μ := by
    have hCond := condExp_bilin_of_stronglyMeasurable_left
      (ContinuousLinearMap.mul ℝ ℂ) (hW s) hCross (hM.integrable t)
    rw [← setIntegral_condExp (F.le s) hCross hA]
    apply setIntegral_congr_ae (F.le s _ hA)
    filter_upwards [hCond, hM.condExp_ae_eq hst] with sample hc he _
    simpa only [ContinuousLinearMap.mul_apply', he] using hc
  calc
    _ = ∫ sample in A, W s sample * M t sample +
        (∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample * M t sample) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hCoeff] with sample hs
      rw [hs, add_mul, integral_mul_const]
    _ = _ := by
      have hI : Integrable (fun sample =>
        ∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal sample * M t sample) μ :=
        hTerm.swap.integral_prod_left
      rw [integral_add hCross.integrableOn hI.integrableOn, hSet,
        integrate_martingale_terminal hM hv hA hTerm hInt]

private theorem ac_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ r in c..x, f r) a b := by
  let F (x : ℝ) := ∫ r in c..x, f r
  let G (x : ℝ) := ∫ r in c..x, ‖f r‖
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  have hle (x y : ℝ) (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
      dist (F x) (F y) ≤ dist (G x) (G y) := by
    have hcx : IntervalIntegrable f volume c x := hf.mono_set (Set.uIcc_subset_uIcc hc hx)
    have hcy : IntervalIntegrable f volume c y := hf.mono_set (Set.uIcc_subset_uIcc hc hy)
    simp only [dist_eq_norm, F, G, intervalIntegral.integral_interval_sub_left hcx hcy,
      intervalIntegral.integral_interval_sub_left hcx.norm hcy.norm, Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hG ε hε
  refine ⟨δ, hδ, fun p hp hp' => lt_of_le_of_lt ?_ (h p hp hp')⟩
  exact Finset.sum_le_sum fun i hi => hle _ _ (hp.1 i hi).1 (hp.1 i hi).2

private theorem ac_cexp {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun r => Complex.exp (f r)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hs (x : ℝ) (hx : x ∈ Set.uIcc a b) : f x ∈ Metric.closedBall (0 : ℂ) C := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hC x hx
  have hcd : ContDiffOn ℝ 1 Complex.exp (Metric.closedBall (0 : ℂ) C) :=
    ((Complex.contDiff_exp : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ).contDiffOn
  obtain ⟨K, hl⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hf (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun p hp hp' => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range p.1, (K : ℝ) * dist (f (p.2 i).1) (f (p.2 i).2) :=
      Finset.sum_le_sum fun i hi => hl.dist_le_mul _ (hs _ (hp.1 i hi).1) _ (hs _ (hp.1 i hi).2)
    _ = (K : ℝ) * ∑ i ∈ Finset.range p.1, dist (f (p.2 i).1) (f (p.2 i).2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hh p hp hp').le K.coe_nonneg
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

private theorem ac_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F g : ℝ → E} {a b : ℝ} (hF : AbsolutelyContinuousOnInterval F a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ r ∂volume, r ∈ Set.uIcc a b → HasDerivAt F (g r) r) :
    F b - F a = ∫ r in a..b, g r := by
  have hzero : ∀ᵐ r ∂volume, r ∈ Set.uIcc a b →
      HasDerivAt (fun x => F x - ∫ v in a..x, g v) 0 r := by
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with r hr hi hmem
    have hv := (hr hmem).sub (hi hmem a (by simp))
    rw [sub_self] at hv
    exact hv
  obtain ⟨C, hC⟩ := (hF.sub (ac_integral hg (by simp))).const_of_ae_hasDerivAt_zero hzero
  have ha := hC a (by simp)
  have hb := hC b (by simp)
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at ha hb
  rw [← ha] at hb
  exact (sub_eq_iff_eq_add.2 (by rw [← hb]; abel))

private theorem exponential_primitive_product {k g : ℝ → ℂ} {T s t : ℝ}
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hk : IntervalIntegrable k volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (w c : ℂ) :
    let W (r : ℝ) := w * Complex.exp (∫ v in (0 : ℝ)..r, k v)
    let B (r : ℝ) := c + ∫ v in (0 : ℝ)..r, g v
    W t * B t - W s * B s =
      ∫ r in s..t, W r * g r + W r * k r * B r := by
  dsimp
  let W (r : ℝ) := w * Complex.exp (∫ v in (0 : ℝ)..r, k v)
  let B (r : ℝ) := c + ∫ v in (0 : ℝ)..r, g v
  change W t * B t - W s * B s = _
  have hW : AbsolutelyContinuousOnInterval W 0 T :=
    (ac_cexp (ac_integral hk (by simp))).const_smul w
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  have hB : AbsolutelyContinuousOnInterval B 0 T := hc.add (ac_integral hg (by simp))
  have hi : IntervalIntegrable (fun r => W r * g r + W r * k r * B r) volume 0 T :=
    (hg.continuousOn_mul hW.continuousOn).add
      ((hk.continuousOn_mul hW.continuousOn).mul_continuousOn hB.continuousOn)
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc hs ht
  apply ac_ftc ((show AbsolutelyContinuousOnInterval (fun r => W r * B r) 0 T
    from hW.smul hB).mono hsub) (hi.mono_set hsub)
  filter_upwards [hk.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral] with r hr hgr hmem
  have hkw : HasDerivAt W (W r * k r) r := by
    convert (hr (hsub hmem) 0 (by simp)).cexp.const_mul w using 1
    all_goals first | rfl | (try dsimp [W]; ring)
  have hbg : HasDerivAt B (g r) r := (hgr (hsub hmem) 0 (by simp)).const_add c
  convert hkw.mul hbg using 1 <;> first | rfl | ring

private theorem compensated_regular {d : ℕ} (R : Realization.{u} d)
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    (hb : Measurable b) {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hGen : ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
      IntervalIntegrable (fun r : ℝ => generator α b f (R.process r.toNNReal sample))
        volume 0 (t : ℝ)) :
    let M : ℝ≥0 → R.Ω → ℝ := fun t sample =>
      f (R.process t sample) - f (R.process 0 sample) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample)
    StronglyAdapted R.filtration M ∧
      ∀ᵐ sample ∂ R.measure, ∀ t, Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)) := by
  letI := R.measurableSpace
  intro M
  have hgm : Measurable (generator α b f) := by
    change Measurable (fun x => generator α b f x)
    simp only [generator_split]
    exact (stablePart_continuous_bounded hα hα₂ hf hc).1.measurable.add
      ((hf.continuous_fderiv_apply (by simp)).measurable.comp (measurable_id.prodMk hb))
  have hM : StronglyAdapted R.filtration M := by
    intro t
    have hReg := ((hf.continuous.comp_stronglyMeasurable (R.adapted t)).sub
      ((hf.continuous.comp_stronglyMeasurable (R.adapted 0)).mono
        (R.filtration.mono zero_le))).sub (driftIntegral_adapted R hgm t)
    apply (measurable_ae_congr_realization R hReg.measurable ?_).stronglyMeasurable
    filter_upwards [R.cadlag] with sample hs
    exact congrArg (fun v : ℝ => f (R.process t sample) - f (R.process 0 sample) - v)
      (driftIntegral_eq hs _ t)
  have hRight : ∀ᵐ sample ∂ R.measure, ∀ t,
      Tendsto (fun r => M r sample) (𝓝[>] t) (𝓝 (M t sample)) := by
    filter_upwards [R.cadlag, hGen] with sample hs hgi
    have hC := continuous_drift_primitive hgi (fun r hr => by simp [Real.toNNReal_of_nonpos hr])
    intro t
    exact (((hf.continuous.continuousAt.tendsto).comp (hs.1 t)).sub tendsto_const_nhds).sub
      (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨hM, hRight⟩

private theorem compact_test_stopped_martingale {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    (hb : Measurable b) (hMP : SolvesMartingaleProblem R α b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Martingale (stoppedProcess (fun t sample => f (R.process t sample) - f (R.process 0 sample) -
          ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample))
        (variationStop (driftVariation R b) n)) R.filtration R.measure := by
  have hInt := martingaleProblem_drift_integrable hα hα₂ hMP
  have hGood : ∀ᵐ sample ∂ R.measure, sample ∈ integrablePaths R b := by
    filter_upwards [R.cadlag, hInt] with sample hpath hi using And.intro hpath hi
  obtain ⟨hGen, hLocal⟩ := hMP f hf hc
  obtain ⟨hAdapt, hRight⟩ := compensated_regular R hα hα₂ hb hf hc hGen
  have hV sample := driftVariation_properties R b sample
  have hτ := variationStop_localizing (μ := R.measure) (driftVariation_adapted R hb hGood)
    (fun sample => (hV sample).1) (fun sample => (hV sample).2.1)
  exact bounded_stop_of_local_martingale R hAdapt hRight hLocal (hτ.isStoppingTime n)
    (stopped_compensated_bound R hα hα₂ hf hc hGood n)

private theorem joint_rightContinuous {d : ℕ} (R : Realization.{u} d)
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Zero E] {M : ℝ≥0 → R.Ω → E}
    (hM : StronglyAdapted R.filtration M)
    (hRight : ∀ᵐ a ∂ R.measure, ∀ t, Tendsto (fun r => M r a) (𝓝[>] t) (𝓝 (M t a)))
    (s t : ℝ≥0) : letI := R.measurableSpace
    AEStronglyMeasurable (fun p : ℝ × R.Ω => M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  let G : Set R.Ω := {a | ∀ t, Tendsto (fun r => M r a) (𝓝[>] t) (𝓝 (M t a))}
  have hG : MeasurableSet G := R.filtration.le t _ (measurable_full_event R hRight t)
  let Y (v : ℝ≥0) := G.indicator (M v)
  have hm : Measurable (fun p : ℝ≥0 × R.Ω => Y (min p.1 t) p.2) := by
    apply measurable_capped_process
    · exact fun r _ => ((hM r).mono (R.filtration.le r)).measurable.indicator hG
    · intro a r
      by_cases ha : a ∈ G
      · exact (by simpa only [Y, Set.indicator_of_mem ha] using ha r)
      · simp only [Y, Set.indicator_of_notMem ha]
        exact tendsto_const_nhds
  apply (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
    measurable_snd)).aestronglyMeasurable.congr
  have he : ∀ᵐ p ∂(volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure,
      p.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) ∧ p.2 ∈ G :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod hG)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hRight.mono fun _ ha => ⟨hr, ha⟩)
  filter_upwards [he] with p hp
  change Y (min p.1.toNNReal t) p.2 = _
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hp.1.2)]
  exact Set.indicator_of_mem hp.2 _

private def beforeStop {Ω : Type*} {E : Type*} [Zero E] (τ : Ω → WithTop ℝ≥0)
    (M : ℝ≥0 → Ω → E) (t : ℝ≥0) : Ω → E :=
  {a | (t : WithTop ℝ≥0) ≤ τ a}.indicator (M t)

private theorem beforeStop_adapted {d : ℕ} {R : Realization.{u} d} {E : Type*}
    [TopologicalSpace E] [Zero E] {τ : R.Ω → WithTop ℝ≥0} (hτ : IsStoppingTime R.filtration τ)
    {M : ℝ≥0 → R.Ω → E} (hM : StronglyAdapted R.filtration M) :
    StronglyAdapted R.filtration (beforeStop τ M) :=
  fun t => (hM t).indicator (hτ.measurableSet_ge t)

private theorem joint_beforeStop {d : ℕ} {R : Realization.{u} d} {E : Type*}
    [TopologicalSpace E] [Zero E] {τ : R.Ω → WithTop ℝ≥0} (hτ : IsStoppingTime R.filtration τ)
    {M : ℝ≥0 → R.Ω → E} {s t : ℝ≥0}
    (hM : letI := R.measurableSpace
      AEStronglyMeasurable (fun p : ℝ × R.Ω => M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure)) : letI := R.measurableSpace
    AEStronglyMeasurable (fun p : ℝ × R.Ω => beforeStop τ M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
  letI := R.measurableSpace
  let S : Set (ℝ × R.Ω) := {p | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2}
  have hS : MeasurableSet S :=
    measurableSet_le (WithTop.measurable_coe.comp (measurable_real_toNNReal.comp measurable_fst))
      (hτ.measurable'.comp measurable_snd)
  convert hM.indicator hS using 1
  funext p
  change {a | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a}.indicator (M p.1.toNNReal) p.2 = _
  by_cases h : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ p.2
  · rw [Set.indicator_of_mem (show p.2 ∈ {a | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a} from h), Set.indicator_of_mem (show p ∈ S from h)]
  · rw [Set.indicator_of_notMem (show p.2 ∉ {a | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a} from h), Set.indicator_of_notMem (show p ∉ S from h)]

private theorem integral_beforeStop {Ω : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → E}
    (a : Ω) (t : ℝ≥0) :
    (∫ r in (0 : ℝ)..(t : ℝ), beforeStop τ M r.toNNReal a) =
      ∫ r in (0 : ℝ)..((min (t : WithTop ℝ≥0) (τ a)).untopA : ℝ), M r.toNNReal a := by
  let u := (min (t : WithTop ℝ≥0) (τ a)).untopA
  have hut : u ≤ t := WithTop.untopA_le (min_le_left _ _)
  have hu : (u : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (τ a) :=
    coe_untopA_eq (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le u.coe_nonneg]
  change (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), beforeStop τ M r.toNNReal a) = _
  have he : (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), beforeStop τ M r.toNNReal a) =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), (Set.Iic (u : ℝ)).indicator (fun r => M r.toNNReal a) r := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hh : r ≤ (u : ℝ) ↔ (r.toNNReal : WithTop ℝ≥0) ≤ τ a := by
      rw [← Real.toNNReal_le_iff_le_coe, ← WithTop.coe_le_coe, hu, le_min_iff]
      exact and_iff_right (WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2))
    change {x | (r.toNNReal : WithTop ℝ≥0) ≤ τ x}.indicator (M r.toNNReal) a = _
    by_cases ht' : r ≤ (u : ℝ)
    · rw [Set.indicator_of_mem (show a ∈ {a | (r.toNNReal : WithTop ℝ≥0) ≤ τ a} from hh.1 ht'), Set.indicator_of_mem (show r ∈ Set.Iic (u : ℝ) from ht')]
    · rw [Set.indicator_of_notMem (show a ∉ {a | (r.toNNReal : WithTop ℝ≥0) ≤ τ a} from mt hh.2 ht'), Set.indicator_of_notMem (show r ∉ Set.Iic (u : ℝ) from ht')]
  rw [he, setIntegral_indicator measurableSet_Iic]
  congr 2
  ext r
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (by exact_mod_cast hut)⟩, h.2⟩⟩

private theorem integrable_prod_of_section_bound {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℝ × Ω → ℂ} {s t : ℝ}
    (hf : AEStronglyMeasurable f ((volume.restrict (Set.Ioc s t)).prod μ))
    {C : ℝ} (hB : ∀ᵐ a ∂μ, IntegrableOn (fun r => f (r, a)) (Set.Ioc s t) ∧
      (∫ r in Set.Ioc s t, ‖f (r, a)‖) ≤ C) :
    Integrable f ((volume.restrict (Set.Ioc s t)).prod μ) := by
  apply (integrable_prod_iff' hf).2
  refine ⟨hB.mono fun _ h => h.1, (integrable_const C).mono' ?_ ?_⟩
  · exact hf.prod_swap.norm.integral_prod_right'
  · exact hB.mono fun _ h => (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le h.2

private theorem martingale_product_compensation {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m}
    {M W B v G : ℝ≥0 → Ω → ℂ}
    (hM : Martingale M F μ) (hW : StronglyAdapted F W) (hv : StronglyAdapted F v)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (hCoeff : ∀ᵐ a ∂μ, W t a = W s a + ∫ r in Set.Ioc (s : ℝ) (t : ℝ), v r.toNNReal a)
    (hPrimitive : ∀ᵐ a ∂μ, W t a * B t a - W s a * B s a =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), G r.toNNReal a - v r.toNNReal a * M r.toNNReal a)
    (hCross : Integrable (fun a => W s a * M t a) μ)
    (hMs : Integrable (fun a => W s a * M s a) μ)
    (hMt : Integrable (fun a => W t a * M t a) μ)
    (hBs : Integrable (fun a => W s a * B s a) μ)
    (hBt : Integrable (fun a => W t a * B t a) μ)
    (hTerm : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M t p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hInt : Integrable (fun p : ℝ × Ω => v p.1.toNNReal p.2 * M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hG : Integrable (fun p : ℝ × Ω => G p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ)) :
    (∫ a in A, W t a * (M t a + B t a) ∂μ) =
      (∫ a in A, W s a * (M s a + B s a) ∂μ) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), G r.toNNReal a) ∂μ := by
  let J := Set.Ioc (s : ℝ) (t : ℝ)
  let D (a : Ω) := ∫ r in J, v r.toNNReal a * M r.toNNReal a
  let U (a : Ω) := ∫ r in J, G r.toNNReal a
  have hDi : Integrable D μ := hInt.swap.integral_prod_left
  have hUi : Integrable U μ := hG.swap.integral_prod_left
  have hCoef := martingale_product_integral hM hW hv hst hA hCoeff hCross hMs hTerm hInt
  change (∫ a in A, W t a * M t a ∂μ) =
    (∫ a in A, W s a * M s a ∂μ) + (∫ a in A, D a ∂μ) at hCoef
  have hDiff : (∫ a in A, W t a * B t a ∂μ) - (∫ a in A, W s a * B s a ∂μ) =
      (∫ a in A, U a ∂μ) - (∫ a in A, D a ∂μ) := by
    rw [← integral_sub hBt.integrableOn hBs.integrableOn, ← integral_sub hUi.integrableOn hDi.integrableOn]
    apply integral_congr_ae
    refine ae_restrict_of_ae ?_
    filter_upwards [hPrimitive, hG.swap.prod_right_ae, hInt.swap.prod_right_ae] with a ha hu hd
    exact ha.trans (integral_sub hu hd)
  simp_rw [mul_add]
  rw [integral_add hMt.integrableOn hBt.integrableOn, integral_add hMs.integrableOn hBs.integrableOn,
    hCoef]
  change _ = _ + (∫ a in A, U a ∂μ)
  linear_combination hDiff

private theorem exponential_compensation {Ω : Type u} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m}
    {M W B k g : ℝ≥0 → Ω → ℂ} {w c : Ω → ℂ}
    (hM : Martingale M F μ) (hW : StronglyAdapted F W) (hk : StronglyAdapted F k)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (hPath : ∀ᵐ a ∂μ,
      IntervalIntegrable (fun r : ℝ => k r.toNNReal a) volume 0 (t : ℝ) ∧
      IntervalIntegrable (fun r : ℝ => g r.toNNReal a) volume 0 (t : ℝ) ∧
      ∀ r ≤ t, W r a = w a * Complex.exp (∫ v in (0 : ℝ)..(r : ℝ), k v.toNNReal a) ∧
        B r a = c a + ∫ v in (0 : ℝ)..(r : ℝ), g v.toNNReal a)
    (hCross : Integrable (fun a => W s a * M t a) μ)
    (hMs : Integrable (fun a => W s a * M s a) μ)
    (hMt : Integrable (fun a => W t a * M t a) μ)
    (hBs : Integrable (fun a => W s a * B s a) μ)
    (hBt : Integrable (fun a => W t a * B t a) μ)
    (hTerm : Integrable (fun p : ℝ × Ω => W p.1.toNNReal p.2 * k p.1.toNNReal p.2 * M t p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hInt : Integrable (fun p : ℝ × Ω =>
      W p.1.toNNReal p.2 * k p.1.toNNReal p.2 * M p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ))
    (hG : Integrable (fun p : ℝ × Ω => W p.1.toNNReal p.2 *
      (g p.1.toNNReal p.2 + k p.1.toNNReal p.2 * (M p.1.toNNReal p.2 + B p.1.toNNReal p.2)))
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod μ)) :
    (∫ a in A, W t a * (M t a + B t a) ∂μ) =
      (∫ a in A, W s a * (M s a + B s a) ∂μ) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), W r.toNNReal a *
        (g r.toNNReal a + k r.toNNReal a * (M r.toNNReal a + B r.toNNReal a))) ∂μ := by
  let v (r : ℝ≥0) (a : Ω) := W r a * k r a
  let G (r : ℝ≥0) (a : Ω) := W r a * (g r a + k r a * (M r a + B r a))
  have hv : StronglyAdapted F v := fun r => (hW r).mul (hk r)
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  refine martingale_product_compensation (G := G) hM hW hv hst hA ?_ ?_
    hCross hMs hMt hBs hBt hTerm hInt hG
  · filter_upwards [hPath] with a ha
    obtain ⟨hki, _, he⟩ := ha
    have hi := exponential_primitive_product t.coe_nonneg s.coe_nonneg hst' le_rfl
      hki (intervalIntegrable_const (c := (0 : ℂ))) (w a) 1
    dsimp at hi
    simp only [intervalIntegral.integral_zero, add_zero, mul_zero, mul_one, zero_add] at hi
    rw [intervalIntegral.integral_of_le hst'] at hi
    apply sub_eq_iff_eq_add'.1
    rw [(he t le_rfl).1, (he s hst).1, hi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr0 := s.coe_nonneg.trans hr.1.le
    have hrt := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [v, (he _ hrt).1, Real.coe_toNNReal r hr0]
  · filter_upwards [hPath] with a ha
    obtain ⟨hki, hgi, he⟩ := ha
    have hi := exponential_primitive_product t.coe_nonneg s.coe_nonneg hst' le_rfl
      hki hgi (w a) (c a)
    dsimp at hi
    rw [intervalIntegral.integral_of_le hst'] at hi
    rw [(he t le_rfl).1, (he t le_rfl).2, (he s hst).1, (he s hst).2, hi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr0 := s.coe_nonneg.trans hr.1.le
    have hrt := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [G, v, (he _ hrt).1, (he _ hrt).2, Real.coe_toNNReal r hr0]
    ring
private theorem martingale_of_bounded_pointwise_limit {Ω : Type u} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℝ≥0 m}
    {M : ℕ → ℝ≥0 → Ω → E} {L : ℝ≥0 → Ω → E}
    (hM : ∀ n, Martingale (M n) F μ) (hL : StronglyAdapted F L)
    (hBound : ∀ t, ∃ C : ℝ, ∀ᵐ a ∂μ, ∀ n, ‖M n t a‖ ≤ C)
    (hLim : ∀ t, ∀ᵐ a ∂μ, Tendsto (fun n => M n t a) atTop (𝓝 (L t a))) :
    Martingale L F μ := by
  refine martingale_of_setIntegral hL (fun t => ?_) ?_
  · obtain ⟨C, hC⟩ := hBound t
    apply (integrable_const (μ := μ) C).mono' ((hL t).mono (F.le t)).aestronglyMeasurable
    filter_upwards [hC, hLim t] with a ha hb
    exact le_of_tendsto hb.norm (Eventually.of_forall ha)
  · intro s t hst A hA
    have hInt (r : ℝ≥0) :
        Tendsto (fun n => ∫ a in A, M n r a ∂μ) atTop (𝓝 (∫ a in A, L r a ∂μ)) := by
      obtain ⟨C, hC⟩ := hBound r
      exact tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => ((hM n).integrable r).aestronglyMeasurable.restrict) (integrable_const _)
        (fun n => ae_restrict_of_ae (hC.mono fun a ha => ha n)) (ae_restrict_of_ae (hLim r))
    apply tendsto_nhds_unique (hInt s)
    exact (hInt t).congr fun n => ((hM n).setIntegral_eq hst hA).symm
set_option maxHeartbeats 1800000 in
private theorem fourierCharacter_neg {d : ℕ} (ξ x : State d) :
    fourierCharacter (-ξ) x = star (fourierCharacter ξ x) := by
  rw [fourierCharacter_eq, fourierCharacter_eq, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [inner_neg_right, show (starRingEnd ℂ) (2 : ℂ) = 2 by exact map_ofNat _ _]

private theorem spectralDrift_neg_frequency {d : ℕ} (α : ℝ) (ξ v : State d) :
    spectralDrift α (-ξ) v = star (spectralDrift α ξ v) := by
  simp [spectralDrift, inner_neg_left]

private theorem fourier_conj_frequency {d : ℕ} (g : State d → ℂ) (ξ : State d) :
    (𝓕 (fun x => star (g x))) (-ξ) = star ((𝓕 g) ξ) := by
  rw [fourier_eq_character, fourier_eq_character, Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [neg_neg, map_mul]
    rw [fourierCharacter_neg]
    change _ = star (star (fourierCharacter ξ x)) * _
    rw [star_star]

private theorem spectralIntegral_conj {d : ℕ} (α : ℝ) (g : State d → ℂ) (x v : State d) :
    spectralIntegral α (fun y => star (g y)) x v = star (spectralIntegral α g x v) := by
  unfold spectralIntegral
  rw [← integral_neg_eq_self, Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by
    change (fourierCharacter (-η) x * spectralDrift α (-η) v) *
      (𝓕 (fun y => star (g y))) (-η) = star (_ * (𝓕 g) η)
    rw [fourierCharacter_neg, spectralDrift_neg_frequency, fourier_conj_frequency]
    simp only [star_mul', mul_comm]

set_option maxHeartbeats 1800000 in
private theorem integrable_spectral {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {g : State d → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x v : State d) :
    Integrable (fun η => (fourierCharacter η x * spectralDrift α η v) * (𝓕 g) η) := by
  let F := 𝓕 (hc.toSchwartzMap hg)
  let C := 1 + 2 * (2 * Real.pi)^2 + 2 * Real.pi * ‖v‖
  have hi : Integrable (fun η : State d => C * (‖F η‖ + ‖η‖^2 * ‖F η‖)) :=
    (F.integrable.norm.add (F.integrable_pow_mul volume 2)).const_mul C
  have hχ : Continuous (fun η => fourierCharacter η x) := by
    simp only [fourierCharacter_eq]
    fun_prop
  have hκ := continuous_spectralDrift_frequency hα v
  have hF : Continuous (𝓕 g) := F.continuous
  apply hi.mono' ((hχ.mul hκ).mul hF).aestronglyMeasurable
  refine ae_of_all _ fun η => ?_
  change ‖(fourierCharacter η x * spectralDrift α η v) * (𝓕 g) η‖ ≤ _
  rw [norm_mul, norm_mul, fourierCharacter, norm_character, one_mul]
  have he : ‖spectralDrift α η v‖ ≤ C * (1 + ‖η‖^2) := by
    simpa [C] using norm_translated_spectralDrift hα hα₂ (0 : State d) η v
      (show 0 ≤ (1 : ℝ) by norm_num) (show (1 : ℝ) ≤ 1 by norm_num)
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg ((𝓕 g) η))).trans_eq ?_
  change C * (1 + ‖η‖^2) * ‖F η‖ = _
  ring

set_option maxHeartbeats 1800000 in
private theorem spectralIntegral_real {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (b : State d → State d) (x : State d) :
    spectralIntegral α (fun y => (f y : ℂ)) x (b x) = (generator α b f x : ℂ) := by
  have h := spectralIntegral_conj α (fun y => (f y : ℂ)) x (b x)
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  apply Complex.ext
  · exact (generator_fourier_formula hα hα₂ b hf hc x).symm
  · have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

set_option maxHeartbeats 1800000 in
private theorem spectralIntegral_complex {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {g : State d → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (b : State d → State d) (x : State d) :
    spectralIntegral α g x (b x) =
      (generator α b (fun y => (g y).re) x : ℂ) +
        Complex.I * (generator α b (fun y => (g y).im) x : ℂ) := by
  let re : State d → ℝ := fun y => (g y).re
  let im : State d → ℝ := fun y => (g y).im
  let p : State d → ℂ := fun y => (re y : ℂ)
  let q : State d → ℂ := fun y => (im y : ℂ)
  have hre : ContDiff ℝ ∞ re := Complex.reCLM.contDiff.comp hg
  have him : ContDiff ℝ ∞ im := Complex.imCLM.contDiff.comp hg
  have hcr : HasCompactSupport re := hc.comp_left Complex.zero_re
  have hci : HasCompactSupport im := hc.comp_left Complex.zero_im
  have he : g = p + Complex.I • q := by
    funext y
    change g y = ((g y).re : ℂ) + Complex.I * ((g y).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hp := integrable_spectral hα hα₂ (Complex.ofRealCLM.contDiff.comp hre)
    (hcr.comp_left Complex.ofReal_zero) x (b x)
  have hq := integrable_spectral hα hα₂ (Complex.ofRealCLM.contDiff.comp him)
    (hci.comp_left Complex.ofReal_zero) x (b x)
  change spectralIntegral α g x (b x) = (generator α b re x : ℂ) +
    Complex.I * (generator α b im x : ℂ)
  have hp0 : Integrable p := (Complex.ofRealCLM.contDiff.comp hre).continuous.integrable_of_hasCompactSupport
    (hcr.comp_left Complex.ofReal_zero)
  have hq0 : Integrable q := (Complex.ofRealCLM.contDiff.comp him).continuous.integrable_of_hasCompactSupport
    (hci.comp_left Complex.ofReal_zero)
  have hFour (η : State d) : (𝓕 (p + Complex.I • q)) η = (𝓕 p + Complex.I • 𝓕 q) η := by
    have hχ : Continuous (fourierCharacter (-η)) := continuous_character _
    have hprod (f : State d → ℂ) (hf : Integrable f) :
        Integrable (fun y => fourierCharacter (-η) y * f y) := by
      apply hf.norm.mono' (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      exact ae_of_all _ fun y => by simp [norm_mul, fourierCharacter, norm_character]
    simp only [fourier_eq_character, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, mul_left_comm (fourierCharacter (-η) _) Complex.I]
    rw [integral_add (hprod p hp0) ((hprod q hq0).const_mul _), integral_const_mul]
  rw [he, spectralIntegral]
  simp_rw [hFour]
  have hh : (fun η => (fourierCharacter η x * spectralDrift α η (b x)) *
      ((𝓕 p + Complex.I • 𝓕 q) η)) =
      (fun η => (fourierCharacter η x * spectralDrift α η (b x)) * (𝓕 p) η +
        Complex.I * ((fourierCharacter η x * spectralDrift α η (b x)) * (𝓕 q) η)) := by
    funext η
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hh]
  change Integrable (fun η => (fourierCharacter η x * spectralDrift α η (b x)) * (𝓕 p) η) at hp
  change Integrable (fun η => (fourierCharacter η x * spectralDrift α η (b x)) * (𝓕 q) η) at hq
  rw [integral_add hp (hq.const_mul _), integral_const_mul]
  change spectralIntegral α p x (b x) + Complex.I * spectralIntegral α q x (b x) = _
  rw [spectralIntegral_real hα hα₂ hre hcr, spectralIntegral_real hα hα₂ him hci]
private theorem martingale_complexify {d : ℕ} (R : Realization.{u} d)
    {M N : ℝ≥0 → R.Ω → ℝ} (hM : Martingale M R.filtration R.measure)
    (hN : Martingale N R.filtration R.measure) :
    Martingale (fun t a => (M t a : ℂ) + Complex.I * (N t a : ℂ)) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  have hMo (t : ℝ≥0) : Integrable (fun a => (M t a : ℂ)) R.measure :=
    Complex.ofRealCLM.integrable_comp (hM.integrable t)
  have hNo (t : ℝ≥0) : Integrable (fun a => (N t a : ℂ)) R.measure :=
    Complex.ofRealCLM.integrable_comp (hN.integrable t)
  refine martingale_of_setIntegral
    (fun t => (Complex.ofRealCLM.continuous.comp_stronglyMeasurable (hM.stronglyMeasurable t)).add
      (stronglyMeasurable_const.mul
        (Complex.ofRealCLM.continuous.comp_stronglyMeasurable (hN.stronglyMeasurable t))))
    (fun t => (hMo t).add ((hNo t).const_mul _)) ?_
  intro s t hst A hA
  rw [integral_add (hMo s).integrableOn ((hNo s).const_mul _).integrableOn,
    integral_add (hMo t).integrableOn ((hNo t).const_mul _).integrableOn]
  rw [integral_const_mul, integral_const_mul]
  change (∫ a in A, ((M s a : ℝ) : ℂ) ∂ R.measure) + Complex.I *
      (∫ a in A, ((N s a : ℝ) : ℂ) ∂ R.measure) = _
  simp only [integral_complex_ofReal, hM.setIntegral_eq hst hA, hN.setIntegral_eq hst hA]

private def characterCutoff {d : ℕ} (ξ : State d) (n : ℕ) (x : State d) : ℂ :=
  fourierCharacter ξ x * (coordinateBump d 0 (((n : ℝ) + 1)⁻¹ • x) : ℂ)

private theorem characterCutoff_smooth_compact {d : ℕ} (ξ : State d) (n : ℕ) :
    ContDiff ℝ ∞ (characterCutoff ξ n) ∧ HasCompactSupport (characterCutoff ξ n) := by
  let a : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (by positivity)
  have hc : ContDiff ℝ ∞ (fourierCharacter ξ) := by
    have hi : ContDiff ℝ ∞ (fun x : State d => ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      have hi' : ContDiff ℝ ∞ (fun x : State d => ⟪x, ξ⟫_ℝ) := by
        have he : (fun x : State d => ⟪x, ξ⟫_ℝ) = (innerSL ℝ ξ : State d → ℝ) := by
          funext x
          exact real_inner_comm ξ x
        rw [he]
        exact (innerSL ℝ ξ).contDiff
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi')).mul contDiff_const
    have he : fourierCharacter ξ = (fun x : State d => Complex.exp
        ((↑(2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I)) := funext (fourierCharacter_eq ξ)
    rw [he]
    exact ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp hi
  let g : State d → ℂ := fun x => (coordinateBump d 0 x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (coordinateBump d 0).contDiff
  have hcg : HasCompactSupport g := (coordinateBump d 0).hasCompactSupport.comp_left Complex.ofReal_zero
  have hl : ContDiff ℝ ∞ (fun x : State d => a • x) := by fun_prop
  refine ⟨hc.mul (hg.comp hl), ?_⟩
  exact (hcg.comp_homeomorph (Homeomorph.smul (Units.mk0 a ha))).mul_left

private theorem characterCutoff_norm {d : ℕ} (ξ x : State d) (n : ℕ) :
    ‖characterCutoff ξ n x‖ ≤ 1 := by
  rw [characterCutoff, norm_mul, fourierCharacter, norm_character, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (coordinateBump d 0).nonneg]
  exact (coordinateBump d 0).le_one

private theorem characterCutoff_tendsto {d : ℕ} (ξ x : State d) :
    Tendsto (fun n => characterCutoff ξ n x) atTop (𝓝 (fourierCharacter ξ x)) := by
  have h₀ : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : State d)) := by
    simpa only [one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x))
  have hc : Continuous (fun y : State d => (coordinateBump d 0 y : ℂ)) :=
    Complex.continuous_ofReal.comp (coordinateBump d 0).continuous
  have h := (tendsto_const_nhds (x := fourierCharacter ξ x)).mul (hc.continuousAt.tendsto.comp h₀)
  have hone : coordinateBump d 0 (0 : State d) = 1 :=
    ((coordinateBump d 0).eventuallyEq_one_of_mem_ball (by simp [coordinateBump])).self_of_nhds
  simpa [characterCutoff, hone] using h

set_option maxHeartbeats 1600000 in
-- The variation stopping times give a common integrable bound for the cutoff compensators.
private theorem stopped_kernel_limit {d : ℕ} {R : Realization.{u} d}
    {b : State d → State d} {f : ℕ → State d → ℂ} {F : State d → ℂ}
    {g : ℕ → State d → ℂ} {G : State d → ℂ} (hGm : Measurable G)
    (hFc : Continuous F) (hgm : ∀ n, Measurable (g n))
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x)))
    {B C : ℝ} (hC : 0 ≤ C) (hB : ∀ n x, ‖f n x‖ ≤ B)
    (hgb : ∀ n x, ‖g n x‖ ≤ C * (1 + ‖b x‖))
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (hτ : ∀ n, IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    (j : ℕ)
    (hM : ∀ n, Martingale (stoppedProcess (fun t a => f n (R.process t a) -
      f n (R.process 0 a) - ∫ r in (0 : ℝ)..(t : ℝ), g n (R.process r.toNNReal a))
      (variationStop (driftVariation R b) j)) R.filtration R.measure) :
    Martingale (stoppedProcess (fun t a => F (R.process t a) - F (R.process 0 a) -
      ∫ r in (0 : ℝ)..(t : ℝ), G (R.process r.toNNReal a))
      (variationStop (driftVariation R b) j)) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  have hGi x := le_of_tendsto (hg x).norm (Eventually.of_forall fun n => hgb n x)
  have hPrimitive (a : R.Ω) (ha : a ∈ integrablePaths R b) (U : ℝ≥0) :
      IntervalIntegrable (fun r : ℝ => G (R.process r.toNNReal a)) volume 0 (U : ℝ) :=
    ((intervalIntegrable_const.add (ha.2 U).norm).const_mul C).mono_fun'
      (hGm.comp (path_measurable R ha.1)).aestronglyMeasurable
      (ae_of_all _ fun r => hGi _)
  have hA : StronglyAdapted R.filtration (fun t a => F (R.process t a) - F (R.process 0 a) -
      ∫ r in (0 : ℝ)..(t : ℝ), G (R.process r.toNNReal a)) := by
    intro t
    have h := ((hFc.comp_stronglyMeasurable (R.adapted t)).sub
      ((hFc.comp_stronglyMeasurable (R.adapted 0)).mono
        (R.filtration.mono zero_le))).sub (driftIntegral_adapted R hGm t)
    apply (measurable_ae_congr_realization R h.measurable ?_).stronglyMeasurable
    filter_upwards [hGood] with a ha
    exact congrArg (fun v : ℂ => F (R.process t a) - F (R.process 0 a) - v)
      (driftIntegral_eq ha.1 _ t)
  have hRight : ∀ᵐ a ∂ R.measure, ∀ t,
      Tendsto (fun r => F (R.process r a) - F (R.process 0 a) -
        ∫ v in (0 : ℝ)..(r : ℝ), G (R.process v.toNNReal a))
        (𝓝[>] t) (𝓝 (F (R.process t a) - F (R.process 0 a) -
          ∫ v in (0 : ℝ)..(t : ℝ), G (R.process v.toNNReal a))) := by
    filter_upwards [hGood] with a ha
    intro t
    have hCont := continuous_drift_primitive (hPrimitive a ha)
      (fun r hr => by simp [Real.toNNReal_of_nonpos hr])
    exact (((hFc.continuousAt.tendsto).comp (ha.1.1 t)).sub tendsto_const_nhds).sub
      (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine martingale_of_bounded_pointwise_limit hM
    (stoppedProcess_adapted_rightContinuous R hA hRight (hτ j)) ?_ ?_
  · intro t
    refine ⟨2 * B + C * ((t : ℝ) + ((j : ℝ) + 1)), ?_⟩
    filter_upwards [hGood] with a ha
    let U := (min (t : WithTop ℝ≥0) (variationStop (driftVariation R b) j a)).untopA
    have hUt : U ≤ t := WithTop.untopA_le (min_le_left _ _)
    have hV := driftVariation_properties R b a
    have hStop := variationStop_bound hV.1 hV.2.1 hV.2.2 j t
    change driftVariation R b U a ≤ _ at hStop
    rw [driftVariation_eq ha] at hStop
    intro n
    have hD : ‖∫ r in (0 : ℝ)..(U : ℝ), g n (R.process r.toNNReal a)‖ ≤
        C * ((t : ℝ) + ((j : ℝ) + 1)) := by
      rw [intervalIntegral.integral_of_le U.coe_nonneg]
      refine (norm_integral_le_of_norm_le
        ((intervalIntegrable_const.add (ha.2 U).norm).const_mul C).1
        (ae_of_all _ fun r => hgb n _)).trans ?_
      rw [← intervalIntegral.integral_of_le U.coe_nonneg]
      change (∫ r in (0 : ℝ)..(U : ℝ), C * ((fun _ : ℝ => 1) r +
        ‖b (R.process r.toNNReal a)‖)) ≤ _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const (ha.2 U).norm]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add hUt hStop) hC
    have hfB := (norm_sub_le (f n (R.process U a)) (f n (R.process 0 a))).trans
      (add_le_add (hB n _) (hB n _))
    exact (norm_sub_le _ _).trans (by linarith only [hfB, hD])
  · intro t
    filter_upwards [hGood] with a ha
    let U := (min (t : WithTop ℝ≥0) (variationStop (driftVariation R b) j a)).untopA
    have hI : Tendsto (fun n => ∫ r in (0 : ℝ)..(U : ℝ), g n (R.process r.toNNReal a)) atTop
        (𝓝 (∫ r in (0 : ℝ)..(U : ℝ), G (R.process r.toNNReal a))) := by
      simp only [intervalIntegral.integral_of_le U.coe_nonneg]
      exact tendsto_integral_of_dominated_convergence _
        (fun n => ((hgm n).comp (path_measurable R ha.1)).aestronglyMeasurable)
        ((intervalIntegrable_const.add (ha.2 U).norm).const_mul C).1
        (fun n => ae_of_all _ fun r => hgb n _)
        (ae_of_all _ fun r => hg _)
    exact ((hf _).sub (hf _)).sub hI

private theorem ae_time_sample {d : ℕ} (R : Realization.{u} d)
    {s t : ℝ≥0} {p : R.Ω → Prop} (hp : ∀ᵐ a ∂ R.measure, p a) :
    letI := R.measurableSpace
    ∀ᵐ x ∂(volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure,
      x.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) ∧ p x.2 := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  let S : Set R.Ω := {a | p a}
  have hS : MeasurableSet S := R.filtration.le t _ (measurable_full_event R hp t)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod hS)).2
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hp.mono fun _ ha => ⟨hr, ha⟩)

private theorem integrable_of_ae_bound {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → E} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : ∀ᵐ a ∂μ, ‖f a‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf hC

private theorem integrable_bounded_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    {C : ℝ} (hC : ∀ᵐ a ∂μ, ‖f a‖ ≤ C) : Integrable (fun a => f a * g a) μ := by
  refine (hg.norm.const_mul C).mono' (hf.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hC] with a ha
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

-- Use left-endpoint sampling for the martingale term in the product identity.
set_option maxHeartbeats 1200000 in
private theorem bounded_exponential_compensation {d : ℕ} (R : Realization.{u} d)
    {M W B k g : ℝ≥0 → R.Ω → ℂ} {w c : R.Ω → ℂ}
    (hM : Martingale M R.filtration R.measure) (hW : StronglyAdapted R.filtration W)
    (hB : StronglyAdapted R.filtration B) (hk : StronglyAdapted R.filtration k)
    (hRight : ∀ᵐ a ∂ R.measure, ∀ r,
      Tendsto (fun v => M v a) (𝓝[>] r) (𝓝 (M r a)) ∧
      Tendsto (fun v => W v a) (𝓝[>] r) (𝓝 (W r a)) ∧
      Tendsto (fun v => B v a) (𝓝[>] r) (𝓝 (B r a)))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set R.Ω} (hA : MeasurableSet[R.filtration s] A)
    (hPath : ∀ᵐ a ∂ R.measure,
      IntervalIntegrable (fun r : ℝ => k r.toNNReal a) volume 0 (t : ℝ) ∧
      IntervalIntegrable (fun r : ℝ => g r.toNNReal a) volume 0 (t : ℝ) ∧
      ∀ r ≤ t, W r a = w a * Complex.exp (∫ v in (0 : ℝ)..(r : ℝ), k v.toNNReal a) ∧
        B r a = c a + ∫ v in (0 : ℝ)..(r : ℝ), g v.toNNReal a)
    (hDom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂ R.measure, ∀ r ≤ t,
      ‖W r a‖ ≤ C ∧ ‖M r a‖ ≤ C ∧ ‖B r a‖ ≤ C)
    (hki : letI := R.measurableSpace
      Integrable (fun p : ℝ × R.Ω => k p.1.toNNReal p.2)
        ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure))
    (hgi : letI := R.measurableSpace
      Integrable (fun p : ℝ × R.Ω => g p.1.toNNReal p.2)
        ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure)) :
    letI := R.measurableSpace
    (∫ a in A, W t a * (M t a + B t a) ∂ R.measure) =
      (∫ a in A, W s a * (M s a + B s a) ∂ R.measure) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), W r.toNNReal a *
        (g r.toNNReal a + k r.toNNReal a * (M r.toNNReal a + B r.toNNReal a))) ∂ R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  obtain ⟨C, hC, hDom⟩ := hDom
  have hAt (r v : ℝ≥0) (hr : r ≤ t) (hv : v ≤ t) :
      Integrable (fun a => W r a * M v a) R.measure ∧
      Integrable (fun a => W r a * B v a) R.measure := by
    constructor
    · apply integrable_of_ae_bound
        (((hW r).mono (R.filtration.le r)).aestronglyMeasurable.mul
          ((hM.stronglyMeasurable v).mono (R.filtration.le v)).aestronglyMeasurable)
      exact hDom.mono fun a ha => (norm_mul _ _).trans_le
        (mul_le_mul ((ha r hr).1) (ha v hv).2.1 (norm_nonneg _) hC)
    · apply integrable_of_ae_bound
        (((hW r).mono (R.filtration.le r)).aestronglyMeasurable.mul
          ((hB v).mono (R.filtration.le v)).aestronglyMeasurable)
      exact hDom.mono fun a ha => (norm_mul _ _).trans_le
        (mul_le_mul ((ha r hr).1) (ha v hv).2.2 (norm_nonneg _) hC)
  have hWm := joint_rightContinuous R hW (hRight.mono fun _ h r => (h r).2.1) s t
  have hMm := joint_rightContinuous R hM.stronglyAdapted (hRight.mono fun _ h r => (h r).1) s t
  have hBm := joint_rightContinuous R hB (hRight.mono fun _ h r => (h r).2.2) s t
  have hTm : AEStronglyMeasurable (fun p : ℝ × R.Ω => M t p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) :=
    ((hM.stronglyMeasurable t).measurable.mono (R.filtration.le t) le_rfl).comp
      measurable_snd |>.aestronglyMeasurable
  have hj := ae_time_sample R (s := s) (t := t) hDom
  have hWg := integrable_bounded_mul hWm hgi (hj.mono fun p hp =>
    (hp.2 _ (Real.toNNReal_le_iff_le_coe.2 hp.1.2)).1)
  have hTerm : Integrable (fun p : ℝ × R.Ω => W p.1.toNNReal p.2 * k p.1.toNNReal p.2 *
      M t p.2) ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
    simp_rw [mul_right_comm _ _ (M t _)]
    exact integrable_bounded_mul (hWm.mul hTm) hki (hj.mono fun p hp => (norm_mul _ _).trans_le
      (mul_le_mul (hp.2 _ (Real.toNNReal_le_iff_le_coe.2 hp.1.2)).1
        (hp.2 t le_rfl).2.1 (norm_nonneg _) hC))
  have hInt : Integrable (fun p : ℝ × R.Ω => W p.1.toNNReal p.2 * k p.1.toNNReal p.2 *
      M p.1.toNNReal p.2) ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
    simp_rw [mul_right_comm _ _ (M _ _)]
    refine integrable_bounded_mul (C := C * C) (hWm.mul hMm) hki (hj.mono fun p hp => ?_)
    have hv := hp.2 _ (Real.toNNReal_le_iff_le_coe.2 hp.1.2)
    exact (norm_mul _ _).trans_le (mul_le_mul hv.1 hv.2.1 (norm_nonneg _) hC)
  have hWB : Integrable (fun p : ℝ × R.Ω => W p.1.toNNReal p.2 * k p.1.toNNReal p.2 *
      B p.1.toNNReal p.2) ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
    simp_rw [mul_right_comm _ _ (B _ _)]
    refine integrable_bounded_mul (C := C * C) (hWm.mul hBm) hki (hj.mono fun p hp => ?_)
    have hv := hp.2 _ (Real.toNNReal_le_iff_le_coe.2 hp.1.2)
    exact (norm_mul _ _).trans_le (mul_le_mul hv.1 hv.2.2 (norm_nonneg _) hC)
  refine exponential_compensation hM hW hk hst hA hPath
    (hAt s t hst le_rfl).1 (hAt s s hst hst).1 (hAt t t le_rfl le_rfl).1
    (hAt s s hst hst).2 (hAt t t le_rfl le_rfl).2 hTerm hInt ?_
  simpa only [mul_add, mul_assoc, Pi.add_def] using hWg.add (hInt.add hWB)

private theorem stopped_section_bound {d : ℕ} {R : Realization.{u} d}
    {E : Type*} [NormedAddCommGroup E] {b : State d → State d}
    {M : ℝ≥0 → R.Ω → E} {a : R.Ω} (ha : a ∈ integrablePaths R b)
    (n : ℕ) (t : ℝ≥0) {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable (fun r : ℝ => M r.toNNReal a)
      (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))))
    (h : ∀ r : ℝ≥0, r ≤ t → ‖M r a‖ ≤ D + C * ‖b (R.process r a)‖) :
    let K (r : ℝ) := beforeStop (variationStop (driftVariation R b) n) M r.toNNReal a
    IntervalIntegrable K volume 0 (t : ℝ) ∧
      (∫ r in (0 : ℝ)..(t : ℝ), ‖K r‖) ≤ D * (t : ℝ) + C * ((n : ℝ) + 1) := by
  let τ := variationStop (driftVariation R b) n
  let U := (min (t : WithTop ℝ≥0) (τ a)).untopA
  have hUt : U ≤ t := WithTop.untopA_le (min_le_left _ _)
  let S : Set ℝ := {r | (r.toNNReal : WithTop ℝ≥0) ≤ τ a}
  have hS : MeasurableSet S :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_real_toNNReal) measurable_const
  have hCut (r : ℝ) :
      beforeStop τ M r.toNNReal a = S.indicator (fun v : ℝ => M v.toNNReal a) r := by
    change {p | (r.toNNReal : WithTop ℝ≥0) ≤ τ p}.indicator (M r.toNNReal) a = _
    by_cases hr : r ∈ S
    · rw [Set.indicator_of_mem (show a ∈ {p | (r.toNNReal : WithTop ℝ≥0) ≤ τ p} from hr),
        Set.indicator_of_mem hr]
    · rw [Set.indicator_of_notMem (show a ∉ {p | (r.toNNReal : WithTop ℝ≥0) ≤ τ p} from hr),
        Set.indicator_of_notMem hr]
  let L (r : ℝ) := D + C * ‖b (R.process r.toNNReal a)‖
  have hLi (r : ℝ≥0) : IntervalIntegrable L volume 0 (r : ℝ) :=
    intervalIntegrable_const.add ((ha.2 r).norm.const_mul C)
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    apply (hLi t).1.mono' ?_ ?_
    · simpa only [τ, hCut] using hm.indicator hS
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      change ‖beforeStop τ M r.toNNReal a‖ ≤ L r
      rw [hCut]
      by_cases hmem : r ∈ S
      · rw [Set.indicator_of_mem hmem]
        exact h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact add_nonneg hD (mul_nonneg hC (norm_nonneg _))
  · let A (r : ℝ≥0) (p : R.Ω) := ‖M r p‖
    have hNorm (r : ℝ≥0) : ‖beforeStop τ M r a‖ = beforeStop τ A r a := by
      by_cases hr : a ∈ {p | (r : WithTop ℝ≥0) ≤ τ p}
      · simp only [beforeStop, Set.indicator_of_mem hr, A]
      · simp only [beforeStop, Set.indicator_of_notMem hr, norm_zero]
    change (∫ r in (0 : ℝ)..(t : ℝ), ‖beforeStop τ M r.toNNReal a‖) ≤ _
    simp_rw [hNorm]
    rw [integral_beforeStop, intervalIntegral.integral_of_le U.coe_nonneg]
    have hMi : IntegrableOn (fun r : ℝ => ‖M r.toNNReal a‖) (Set.Ioc (0 : ℝ) (U : ℝ)) := by
      apply (hLi U).1.mono' ?_ ?_
      · exact (hm.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (by exact_mod_cast hUt))
          le_rfl)).norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          h r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hUt)
    refine (integral_mono_ae hMi (hLi U).1 ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact h _ ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hUt)
    rw [← intervalIntegral.integral_of_le U.coe_nonneg]
    change (∫ r in (0 : ℝ)..(U : ℝ), (fun _ : ℝ => D) r +
      C * ‖b (R.process r.toNNReal a)‖) ≤ _
    rw [intervalIntegral.integral_add intervalIntegrable_const ((ha.2 U).norm.const_mul C)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    have hV := driftVariation_properties R b a
    have hStop := variationStop_bound hV.1 hV.2.1 hV.2.2 n t
    change driftVariation R b U a ≤ _ at hStop
    rw [driftVariation_eq ha] at hStop
    linarith [mul_le_mul_of_nonneg_right (show (U : ℝ) ≤ (t : ℝ) from hUt) hD,
      mul_le_mul_of_nonneg_left hStop hC]

private theorem stopped_measurable_section {d : ℕ} {R : Realization.{u} d}
    {b : State d → State d} {F : State d → ℂ} (hF : Measurable F)
    {a : R.Ω} (ha : a ∈ integrablePaths R b)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖F x‖ ≤ C * (1 + ‖b x‖))
    (n : ℕ) (t : ℝ≥0) :
    let K := beforeStop (variationStop (driftVariation R b) n) (fun r a => F (R.process r a))
    IntervalIntegrable (fun r : ℝ => K r.toNNReal a) volume 0 (t : ℝ) ∧
      (∫ r in (0 : ℝ)..(t : ℝ), ‖K r.toNNReal a‖) ≤ C * (t : ℝ) + C * ((n : ℝ) + 1) := by
  apply stopped_section_bound ha n t hC hC
  · exact (hF.comp (path_measurable R ha.1)).aestronglyMeasurable
  · intro r _
    exact (hBound _).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
private theorem stopped_measurable_integrable {d : ℕ} {R : Realization.{u} d}
    {b : State d → State d} {F : State d → ℂ} (hF : Measurable F)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x, ‖F x‖ ≤ C * (1 + ‖b x‖))
    (n : ℕ) (hτ : IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    (s t : ℝ≥0) : letI := R.measurableSpace
    Integrable (fun p : ℝ × R.Ω => beforeStop (variationStop (driftVariation R b) n)
      (fun r a => F (R.process r a)) p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))).prod R.measure) := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  have hj := joint_rightContinuous R R.adapted (R.cadlag.mono fun _ h => h.1) 0 t
  let K := beforeStop (variationStop (driftVariation R b) n) (fun r a => F (R.process r a))
  have hjF : AEStronglyMeasurable (fun p : ℝ × R.Ω => F (R.process p.1.toNNReal p.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod R.measure) :=
    (hF.comp_aemeasurable hj.aemeasurable).aestronglyMeasurable
  have H : Integrable (fun p : ℝ × R.Ω => K p.1.toNNReal p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))).prod R.measure) :=
    integrable_prod_of_section_bound (by
      simpa only [NNReal.coe_zero] using
        (joint_beforeStop (R := R) (M := fun r a => F (R.process r a)) (s := 0) (t := t) hτ
          (by simpa only [NNReal.coe_zero] using hjF)))
      (hGood.mono fun a ha => by
        obtain ⟨hi, hb⟩ := stopped_measurable_section hF ha hC hBound n t
        rw [intervalIntegral.integral_of_le t.coe_nonneg] at hb
        exact ⟨hi.1, hb⟩)
  apply H.mono_measure
  exact Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left s.coe_nonneg) le_rfl) le_rfl

private theorem norm_fourierCharacter {d : ℕ} (ξ x : State d) : ‖fourierCharacter ξ x‖ = 1 :=
  norm_character _ _

private theorem continuous_fourierCharacter {d : ℕ} (ξ : State d) :
    Continuous (fourierCharacter ξ) := continuous_character _

private theorem measurable_generator {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    {b : State d → State d} (hb : Measurable b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Measurable (generator α b f) := by
  change Measurable (fun x => generator α b f x)
  simp only [generator_split]
  exact (stablePart_continuous_bounded hα hα₂ hf hc).1.measurable.add
    ((hf.continuous_fderiv_apply (by simp)).measurable.comp (measurable_id.prodMk hb))

set_option maxHeartbeats 1700000 in
private theorem complex_test_stopped_martingale {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    (hb : Measurable b) (hMP : SolvesMartingaleProblem R α b)
    {f : State d → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Martingale (stoppedProcess (fun t a => f (R.process t a) - f (R.process 0 a) -
        ∫ r in (0 : ℝ)..(t : ℝ), spectralIntegral α f (R.process r.toNNReal a)
          (b (R.process r.toNNReal a))) (variationStop (driftVariation R b) n))
      R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  let re : State d → ℝ := fun x => (f x).re
  let im : State d → ℝ := fun x => (f x).im
  have hr := compact_test_stopped_martingale hα hα₂ hb hMP
    (Complex.reCLM.contDiff.comp hf) (hc.comp_left Complex.zero_re) n
  have hi := compact_test_stopped_martingale hα hα₂ hb hMP
    (Complex.imCLM.contDiff.comp hf) (hc.comp_left Complex.zero_im) n
  have hri := (hMP re (Complex.reCLM.contDiff.comp hf) (hc.comp_left Complex.zero_re)).1
  have hii := (hMP im (Complex.imCLM.contDiff.comp hf) (hc.comp_left Complex.zero_im)).1
  have h := martingale_complexify R hr hi
  let τ := variationStop (driftVariation R b) n
  have hEq (t : ℝ≥0) : (fun a =>
    ((stoppedProcess (fun t a => re (R.process t a) - re (R.process 0 a) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator α b re (R.process r.toNNReal a)) τ t a : ℝ) : ℂ) +
    Complex.I * ((stoppedProcess (fun t a => im (R.process t a) - im (R.process 0 a) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator α b im (R.process r.toNNReal a)) τ t a : ℝ) : ℂ))
    =ᵐ[R.measure] (stoppedProcess (fun t a => f (R.process t a) - f (R.process 0 a) -
      ∫ r in (0 : ℝ)..(t : ℝ), spectralIntegral α f (R.process r.toNNReal a)
        (b (R.process r.toNNReal a))) τ t) := by
    filter_upwards [hri, hii] with a hRa hIa
    let U := (min (t : WithTop ℝ≥0) (τ a)).untopA
    change (↑(re (R.process U a) - re (R.process 0 a) -
        ∫ r in (0 : ℝ)..(U : ℝ), generator α b re (R.process r.toNNReal a)) : ℂ) +
        Complex.I * ↑(im (R.process U a) - im (R.process 0 a) -
        ∫ r in (0 : ℝ)..(U : ℝ), generator α b im (R.process r.toNNReal a)) = _
    change _ = f (R.process U a) - f (R.process 0 a) -
      ∫ r in (0 : ℝ)..(U : ℝ), spectralIntegral α f (R.process r.toNNReal a)
        (b (R.process r.toNNReal a))
    simp_rw [spectralIntegral_complex hα hα₂ hf hc]
    change _ = f (R.process U a) - f (R.process 0 a) -
      ∫ r in (0 : ℝ)..(U : ℝ), (generator α b re (R.process r.toNNReal a) : ℂ) +
        Complex.I * (generator α b im (R.process r.toNNReal a) : ℂ)
    have hR : IntervalIntegrable (fun r : ℝ =>
        (generator α b re (R.process r.toNNReal a) : ℂ)) volume 0 (U : ℝ) :=
      ⟨Complex.ofRealCLM.integrable_comp (hRa U).1, Complex.ofRealCLM.integrable_comp (hRa U).2⟩
    have hI : IntervalIntegrable (fun r : ℝ =>
        (generator α b im (R.process r.toNNReal a) : ℂ)) volume 0 (U : ℝ) :=
      ⟨Complex.ofRealCLM.integrable_comp (hIa U).1, Complex.ofRealCLM.integrable_comp (hIa U).2⟩
    rw [intervalIntegral.integral_add hR (hI.const_mul _), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_ofReal, Complex.ofReal_sub]
    have h₁ : f (R.process U a) = (re (R.process U a) : ℂ) + Complex.I * (im (R.process U a) : ℂ) := by
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    have h₂ : f (R.process 0 a) = (re (R.process 0 a) : ℂ) + Complex.I * (im (R.process 0 a) : ℂ) := by
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    rw [h₁, h₂]
    ring
  refine martingale_of_setIntegral
    (fun t => (measurable_ae_congr_realization R (h.stronglyMeasurable t).measurable ?_).stronglyMeasurable)
    ?_ ?_
  · exact hEq _
  · intro t
    exact (h.integrable t).congr (hEq t)
  · intro s t hst A hA
    rw [← integral_congr_ae (ae_restrict_of_ae (hEq s)),
      ← integral_congr_ae (ae_restrict_of_ae (hEq t))]
    exact h.setIntegral_eq hst hA

private def characterKernel {d : ℕ} (α : ℝ) (b : State d → State d) (ξ x : State d) : ℂ :=
  fourierCharacter ξ x * spectralDrift α ξ (b x)

private theorem spectralDrift_drift_measurable {d : ℕ} (α : ℝ)
    {b : State d → State d} (hb : Measurable b) (ξ : State d) :
    Measurable (fun x : State d => spectralDrift α ξ (b x)) := by
  have hv : Continuous (fun v : State d => spectralDrift α ξ v) := by
    unfold spectralDrift
    fun_prop
  exact hv.measurable.comp hb

private theorem characterKernel_measurable {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {b : State d → State d} (hb : Measurable b) (ξ : State d) :
    Measurable (characterKernel α b ξ) :=
  (continuous_fourierCharacter ξ).measurable.mul (spectralDrift_drift_measurable α hb ξ)

set_option maxHeartbeats 1500000 in
private theorem character_stopped_martingale {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d}
    (hb : Measurable b) (hMP : SolvesMartingaleProblem R α b) (ξ : State d)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (hτ : ∀ n, IsStoppingTime R.filtration (variationStop (driftVariation R b) n)) (j : ℕ) :
    Martingale (stoppedProcess (fun t a => fourierCharacter ξ (R.process t a) -
      fourierCharacter ξ (R.process 0 a) -
      ∫ r in (0 : ℝ)..(t : ℝ), characterKernel α b ξ (R.process r.toNNReal a))
      (variationStop (driftVariation R b) j)) R.filtration R.measure := by
  let f := characterCutoff ξ
  let G (n : ℕ) (x : State d) := spectralIntegral α (f n) x (b x)
  let bump : State d → ℂ := fun x => (coordinateBump d 0 x : ℂ)
  have hbc : ContDiff ℝ ∞ bump := Complex.ofRealCLM.contDiff.comp (coordinateBump d 0).contDiff
  have hbcs : HasCompactSupport bump :=
    (coordinateBump d 0).hasCompactSupport.comp_left Complex.ofReal_zero
  have hb0 : bump 0 = 1 := by
    have h : coordinateBump d 0 (0 : State d) = 1 :=
      ((coordinateBump d 0).eventuallyEq_one_of_mem_ball (by simp [coordinateBump])).self_of_nhds
    change (↑(coordinateBump d 0 (0 : State d)) : ℂ) = 1
    rw [h, Complex.ofReal_one]
  obtain ⟨C, hC, hBd, hLim⟩ := spectralIntegral_cutoff_bound_limit hα hα₂ hbc hbcs hb0 ξ
  have hfg (n : ℕ) := characterCutoff_smooth_compact ξ n
  have hG (n : ℕ) : Measurable (G n) := by
    change Measurable (fun x => spectralIntegral α (characterCutoff ξ n) x (b x))
    simp_rw [spectralIntegral_complex hα hα₂ (hfg n).1 (hfg n).2]
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_generator hα hα₂ hb (Complex.reCLM.contDiff.comp (hfg n).1)
        ((hfg n).2.comp_left Complex.zero_re))).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_generator hα hα₂ hb (Complex.imCLM.contDiff.comp (hfg n).1)
          ((hfg n).2.comp_left Complex.zero_im))))
  exact stopped_kernel_limit (f := f) (g := G) (characterKernel_measurable hα hb ξ)
    (continuous_fourierCharacter ξ) hG (characterCutoff_tendsto ξ)
    (fun x => hLim x (b x)) hC (fun n x => characterCutoff_norm ξ x n)
    (fun n x => hBd n x (b x)) hGood hτ j
    (fun n => complex_test_stopped_martingale hα hα₂ hb hMP (hfg n).1 (hfg n).2 j)

private def fourierRate {d : ℕ} (α : ℝ) (ξ : State d) : ℝ :=
  (2 * Real.pi * ‖ξ‖) ^ α

private theorem fourierRate_nonneg {d : ℕ} (α : ℝ) (ξ : State d) :
    0 ≤ fourierRate α ξ := Real.rpow_nonneg (by positivity) _

private theorem fourierRate_scaled {d : ℕ} (α : ℝ) (ξ : State d) :
    ‖(2 * Real.pi) • ξ‖ ^ α = fourierRate α ξ := by
  rw [fourierRate, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private def fourierPhase {d : ℕ} (ξ : State d) : State d →L[ℝ] ℂ :=
  ((↑(2 * Real.pi) : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))

private theorem fourierPhase_eq {d : ℕ} (ξ x : State d) :
    fourierPhase ξ x = (↑(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℂ) * Complex.I := by
  simp [fourierPhase, mul_assoc, mul_left_comm, mul_comm]

private theorem fourierCharacter_phase {d : ℕ} (ξ x : State d) :
    fourierCharacter ξ x = Complex.exp (fourierPhase ξ x) := by
  rw [fourierPhase_eq, fourierCharacter_eq, real_inner_comm ξ x]

private theorem spectralDrift_phase {d : ℕ} (α : ℝ) (ξ v : State d) :
    spectralDrift α ξ v = -(fourierRate α ξ : ℂ) + fourierPhase ξ v := by
  rw [fourierPhase_eq]
  rfl

private theorem spectralDrift_linear_bound {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    (ξ : State d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖spectralDrift α ξ v‖ ≤ C * (1 + ‖v‖) := by
  let A := 1 + (2 * Real.pi * ‖ξ‖)^2
  let B := 2 * Real.pi * ‖ξ‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A + B, add_nonneg hA hB, fun v => (norm_spectralDrift_le hα hα₂ ξ v).trans ?_⟩
  change A + 2 * Real.pi * (‖ξ‖ * ‖v‖) ≤ _
  have h : 2 * Real.pi * (‖ξ‖ * ‖v‖) = B * ‖v‖ := by dsimp [B]; ring
  rw [h]
  nlinarith [mul_nonneg hA (norm_nonneg v)]

private def fourierWeight {d : ℕ} (R : Realization.{u} d) (α : ℝ)
    (b : State d → State d) (ξ : State d) (ε : ℝ) (t : ℝ≥0) (a : R.Ω) : ℂ :=
  (Real.exp (ε * ((t : ℝ) * fourierRate α ξ)) : ℂ) *
    fourierCharacter ξ ((-ε) • (R.process 0 a + driftIntegral R b t a))

private theorem fourierWeight_adapted {d : ℕ} (R : Realization.{u} d) (α : ℝ)
    {b : State d → State d} (hb : Measurable b) (ξ : State d) (ε : ℝ) :
    StronglyAdapted R.filtration (fourierWeight R α b ξ ε) := by
  intro t
  have h := (((R.adapted 0).mono (R.filtration.mono (zero_le : 0 ≤ t))).add
    (driftIntegral_adapted R hb t)).const_smul (-ε)
  exact stronglyMeasurable_const.mul ((continuous_fourierCharacter ξ).comp_stronglyMeasurable h)

private theorem fourierWeight_continuous {d : ℕ} {R : Realization.{u} d} (α : ℝ)
    {b : State d → State d} (ξ : State d) (ε : ℝ) {a : R.Ω}
    (ha : a ∈ integrablePaths R b) :
    Continuous (fun t => fourierWeight R α b ξ ε t a) := by
  have hA : Continuous (fun t => driftIntegral R b t a) := by
    simp_rw [driftIntegral_eq ha.1]
    exact continuous_drift_primitive ha.2 (fun r hr => by simp [Real.toNNReal_of_nonpos hr])
  have hχ : Continuous (fun t : ℝ≥0 => fourierCharacter ξ ((-ε) •
      (R.process 0 a + driftIntegral R b t a))) :=
    (continuous_fourierCharacter ξ).comp ((continuous_const.add hA).const_smul (-ε))
  have hExp : Continuous (fun t : ℝ≥0 => (Real.exp (ε * ((t : ℝ) * fourierRate α ξ)) : ℂ)) := by
    fun_prop
  exact hExp.mul hχ

private theorem norm_fourierWeight {d : ℕ} (R : Realization.{u} d) (α : ℝ)
    (b : State d → State d) (ξ : State d) (ε : ℝ) (t : ℝ≥0) (a : R.Ω) :
    ‖fourierWeight R α b ξ ε t a‖ = Real.exp (ε * ((t : ℝ) * fourierRate α ξ)) := by
  rw [fourierWeight, norm_mul, norm_fourierCharacter, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem norm_fourierWeight_le {d : ℕ} (R : Realization.{u} d) (α : ℝ)
    (b : State d → State d) (ξ : State d) (ε : ℝ) {t T : ℝ≥0} (ht : t ≤ T) (a : R.Ω) :
    ‖fourierWeight R α b ξ ε t a‖ ≤ Real.exp (|ε| * ((T : ℝ) * fourierRate α ξ)) := by
  rw [norm_fourierWeight, Real.exp_le_exp]
  have hq := fourierRate_nonneg α ξ
  apply (mul_le_mul_of_nonneg_right (le_abs_self ε) (mul_nonneg t.coe_nonneg hq)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ T from ht) hq) (abs_nonneg _)

private theorem fourierWeight_primitive {d : ℕ} {R : Realization.{u} d} (α : ℝ)
    {b : State d → State d} (ξ : State d) (ε : ℝ) {a : R.Ω}
    (ha : a ∈ integrablePaths R b) (t : ℝ≥0) :
    fourierWeight R α b ξ ε t a = fourierCharacter ξ ((-ε) • R.process 0 a) *
      Complex.exp (∫ r in (0 : ℝ)..(t : ℝ),
        (-ε : ℂ) * spectralDrift α ξ (b (R.process r.toNNReal a))) := by
  have hp := (fourierPhase ξ).intervalIntegral_comp_comm (ha.2 t)
  have hpi : IntervalIntegrable (fun r : ℝ => fourierPhase ξ (b (R.process r.toNNReal a)))
      volume 0 (t : ℝ) := ⟨(fourierPhase ξ).integrable_comp (ha.2 t).1,
        (fourierPhase ξ).integrable_comp (ha.2 t).2⟩
  have hInt : (∫ r in (0 : ℝ)..(t : ℝ), (-ε : ℂ) * spectralDrift α ξ (b (R.process r.toNNReal a))) =
      (↑(ε * ((t : ℝ) * fourierRate α ξ)) : ℂ) + fourierPhase ξ ((-ε) • driftIntegral R b t a) := by
    simp_rw [spectralDrift_phase]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hpi,
      intervalIntegral.integral_const, hp, driftIntegral_eq ha.1, map_smul]
    simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  rw [fourierWeight, hInt, Complex.exp_add, Complex.ofReal_exp, smul_add]
  simp only [fourierCharacter_phase, map_add, Complex.exp_add]
  ring

private theorem normalizedCharacter_right {d : ℕ} {Ω : Type*} {Z : ℝ≥0 → Ω → State d}
    (α : ℝ) (ξ : State d) {a : Ω} (h : Cadlag (fun t => Z t a)) (t : ℝ≥0) :
    Tendsto (fun r => normalizedCharacter Z α ξ r a) (𝓝[>] t)
      (𝓝 (normalizedCharacter Z α ξ t a)) := by
  have hExp : Continuous (fun t : ℝ≥0 => (Real.exp ((t : ℝ) * ‖ξ‖ ^ α) : ℂ)) := by fun_prop
  exact (hExp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
    ((continuous_character ξ).continuousAt.tendsto.comp (h.1 t))

private theorem fourierWeight_mul_character {d : ℕ} (R : Realization.{u} d) (α : ℝ)
    (b : State d → State d) (ξ : State d) (t : ℝ≥0) (a : R.Ω) :
    fourierWeight R α b ξ 1 t a * fourierCharacter ξ (R.process t a) =
      normalizedCharacter (innovation R b) α ((2 * Real.pi) • ξ) t a := by
  rw [fourierWeight, normalizedCharacter, fourierRate_scaled, one_mul, mul_assoc]
  change _ * (character _ _ * character _ _) = _ * character _ _
  rw [← character_add]
  congr 2
  simp only [innovation, neg_smul, one_smul]
  abel

private theorem fourierWeight_mul_normalized {d : ℕ} {R : Realization.{u} d} (α : ℝ)
    {b : State d → State d} (ξ : State d) {Z : ℝ≥0 → R.Ω → State d}
    (t : ℝ≥0) (a : R.Ω) (he : R.process t a = R.process 0 a + driftIntegral R b t a + Z t a) :
    fourierWeight R α b ξ (-1) t a *
      normalizedCharacter Z α ((2 * Real.pi) • ξ) t a = fourierCharacter ξ (R.process t a) := by
  rw [fourierWeight, normalizedCharacter, fourierRate_scaled, neg_mul, one_mul, neg_neg, one_smul, he]
  change (_ * character _ _) * (_ * character _ _) = character _ _
  rw [character_add]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]
  simp only [character_add]

private def statePrimitive {d : ℕ} (R : Realization.{u} d) (g : State d → ℂ)
    (c : R.Ω → ℂ) (t : ℝ≥0) (a : R.Ω) : ℂ :=
  c a + ∫ r in (0 : ℝ)..(t : ℝ), g (R.process r.toNNReal a)

private theorem statePrimitive_regular {d : ℕ} {R : Realization.{u} d}
    {b : State d → State d} {g : State d → ℂ} {c : R.Ω → ℂ}
    (hc : StronglyMeasurable[R.filtration 0] c) (hg : Measurable g)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    {C : ℝ} (hBound : ∀ x, ‖g x‖ ≤ C * (1 + ‖b x‖)) :
    StronglyAdapted R.filtration (statePrimitive R g c) ∧
    ∀ᵐ a ∂ R.measure, ∀ t,
      Tendsto (fun r => statePrimitive R g c r a) (𝓝[>] t) (𝓝 (statePrimitive R g c t a)) := by
  letI := R.measurableSpace
  constructor
  · intro t
    apply (measurable_ae_congr_realization R
      ((hc.mono (R.filtration.mono zero_le)).add (driftIntegral_adapted R hg t)).measurable ?_).stronglyMeasurable
    filter_upwards [hGood] with a ha
    exact congrArg (c a + ·) (driftIntegral_eq ha.1 g t)
  · filter_upwards [hGood] with a ha
    have hi (t : ℝ≥0) : IntervalIntegrable (fun r : ℝ => g (R.process r.toNNReal a)) volume 0 (t : ℝ) :=
      ((intervalIntegrable_const.add (ha.2 t).norm).const_mul C).mono_fun'
        (hg.comp (path_measurable R ha.1)).aestronglyMeasurable (ae_of_all _ fun r => hBound _)
    have hCont := continuous_drift_primitive hi (fun r hr => by simp [Real.toNNReal_of_nonpos hr])
    intro t
    exact ((continuous_const.add hCont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private theorem clipped_eq_on_stop {Ω E : Type*} [Zero E]
    {τ : Ω → WithTop ℝ≥0} (M : ℝ≥0 → Ω → E) {r : ℝ≥0} {a : Ω}
    (h : (r : WithTop ℝ≥0) ≤ τ a) : beforeStop τ M r a = M r a :=
  Set.indicator_of_mem (show a ∈ {x | (r : WithTop ℝ≥0) ≤ τ x} from h) (M r)

private theorem clipped_eq_after_stop {Ω E : Type*} [Zero E]
    {τ : Ω → WithTop ℝ≥0} (M : ℝ≥0 → Ω → E) {r : ℝ≥0} {a : Ω}
    (h : ¬ (r : WithTop ℝ≥0) ≤ τ a) : beforeStop τ M r a = 0 :=
  Set.indicator_of_notMem (show a ∉ {x | (r : WithTop ℝ≥0) ≤ τ x} from h) (M r)

set_option maxHeartbeats 1800000 in
private theorem stopped_weighted_setIntegral {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (ξ : State d) (ε : ℝ) (n : ℕ)
    (hτ : IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    {g₀ : State d → ℂ} (hg₀ : Measurable g₀)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ x, ‖g₀ x‖ ≤ C * (1 + ‖b x‖))
    {c : R.Ω → ℂ} (hc : StronglyMeasurable[R.filtration 0] c)
    {C₀ : ℝ} (hc₀ : 0 ≤ C₀) (hcC : ∀ a, ‖c a‖ ≤ C₀)
    {M : ℝ≥0 → R.Ω → ℂ} (hM : Martingale M R.filtration R.measure)
    (hMRight : ∀ᵐ a ∂ R.measure, ∀ r,
      Tendsto (fun v => M v a) (𝓝[>] r) (𝓝 (M r a)))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set R.Ω} (hA : MeasurableSet[R.filtration s] A)
    {D : ℝ} (hD : 0 ≤ D) (hMNorm : ∀ᵐ a ∂ R.measure, ∀ r ≤ t, ‖M r a‖ ≤ D) :
    letI := R.measurableSpace
    let τ := variationStop (driftVariation R b) n
    let W := stoppedProcess (fourierWeight R α b ξ ε) τ
    let B := stoppedProcess (statePrimitive R g₀ c) τ
    let k := beforeStop τ (fun r a => (-ε : ℂ) * spectralDrift α ξ (b (R.process r a)))
    let g := beforeStop τ (fun r a => g₀ (R.process r a))
    (∫ a in A, W t a * (M t a + B t a) ∂ R.measure) =
      (∫ a in A, W s a * (M s a + B s a) ∂ R.measure) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), W r.toNNReal a *
        (g r.toNNReal a + k r.toNNReal a * (M r.toNNReal a + B r.toNNReal a))) ∂ R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  intro τ W B k g
  let k₀ (x : State d) := (-ε : ℂ) * spectralDrift α ξ (b x)
  have hk₀ : Measurable k₀ := measurable_const.mul
    (spectralDrift_drift_measurable α hb ξ)
  obtain ⟨K, hK, hKernel⟩ := spectralDrift_linear_bound hα hα₂ ξ
  have hkC (x : State d) : ‖k₀ x‖ ≤ (‖(-ε : ℂ)‖ * K) * (1 + ‖b x‖) := by
    simp only [k₀, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKernel (b x)) (norm_nonneg _)
  have hkK : 0 ≤ ‖(-ε : ℂ)‖ * K := mul_nonneg (norm_nonneg _) hK
  have hWa := fourierWeight_adapted R α hb ξ ε
  have hWr : ∀ᵐ a ∂ R.measure, ∀ r, Tendsto
      (fun v => fourierWeight R α b ξ ε v a) (𝓝[>] r) (𝓝 (fourierWeight R α b ξ ε r a)) :=
    hGood.mono fun a ha r =>
    (fourierWeight_continuous α ξ ε ha).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] r ≤ 𝓝 r)
  obtain ⟨hBa, hBr⟩ := statePrimitive_regular hc hg₀ hGood hgC
  have hW : StronglyAdapted R.filtration W := stoppedProcess_adapted_rightContinuous R hWa hWr hτ
  have hB : StronglyAdapted R.filtration B := stoppedProcess_adapted_rightContinuous R hBa hBr hτ
  have hk : StronglyAdapted R.filtration k := beforeStop_adapted hτ fun r =>
    (hk₀.comp (R.adapted r).measurable).stronglyMeasurable
  refine bounded_exponential_compensation R (M := M) (W := W) (B := B)
    (k := k) (g := g) (w := fun a => fourierCharacter ξ ((-ε) • R.process 0 a)) (c := c)
    hM hW hB hk ?_ hst hA ?_ ?_
    (stopped_measurable_integrable hk₀ hGood hkK hkC n hτ s t)
    (stopped_measurable_integrable hg₀ hGood hC hgC n hτ s t)
  · filter_upwards [hMRight, hWr, hBr] with a ha hw hb
    exact fun r => ⟨ha r, stopped_rightContinuous (τ := τ) hw r, stopped_rightContinuous (τ := τ) hb r⟩
  · filter_upwards [hGood] with a ha
    refine ⟨(stopped_measurable_section hk₀ ha hkK hkC n t).1,
      (stopped_measurable_section hg₀ ha hC hgC n t).1, ?_⟩
    intro r _
    let U := (min (r : WithTop ℝ≥0) (τ a)).untopA
    constructor
    · change fourierWeight R α b ξ ε U a = fourierCharacter ξ ((-ε) • R.process 0 a) *
        Complex.exp (∫ v in (0 : ℝ)..(r : ℝ), beforeStop τ (fun u a => k₀ (R.process u a)) v.toNNReal a)
      rw [integral_beforeStop]
      exact fourierWeight_primitive α ξ ε ha U
    · change c a + (∫ v in (0 : ℝ)..(U : ℝ), g₀ (R.process v.toNNReal a)) =
        c a + ∫ v in (0 : ℝ)..(r : ℝ), beforeStop τ (fun u a => g₀ (R.process u a)) v.toNNReal a
      rw [integral_beforeStop]
  · let L := Real.exp (|ε| * ((t : ℝ) * fourierRate α ξ))
    let E := C * (t : ℝ) + C * ((n : ℝ) + 1)
    have hL : 0 ≤ L := (Real.exp_pos _).le
    have hE : 0 ≤ E := by dsimp [E]; positivity
    refine ⟨L + D + C₀ + E, by positivity, ?_⟩
    filter_upwards [hGood, hMNorm] with a ha hm
    intro r hr
    let U := (min (r : WithTop ℝ≥0) (τ a)).untopA
    have hU : U ≤ t := (WithTop.untopA_le (min_le_left _ _)).trans hr
    have hWb : ‖W r a‖ ≤ L := norm_fourierWeight_le R α b ξ ε hU a
    have hBb : ‖B r a‖ ≤ C₀ + E := by
      change ‖c a + ∫ v in (0 : ℝ)..(U : ℝ), g₀ (R.process v.toNNReal a)‖ ≤ _
      rw [← integral_beforeStop (τ := τ) (M := fun u a => g₀ (R.process u a)) a r]
      apply (norm_add_le _ _).trans (add_le_add (hcC a) ?_)
      exact (intervalIntegral.norm_integral_le_integral_norm r.coe_nonneg).trans
        ((stopped_measurable_section hg₀ ha hC hgC n r).2.trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ t from hr) hC) _))
    exact ⟨hWb.trans (by linarith), (hm r hr).trans (by linarith), hBb.trans (by linarith)⟩

private theorem norm_normalizedCharacter {d : ℕ} {Ω : Type*}
    (Z : ℝ≥0 → Ω → State d) (α : ℝ) (ξ : State d) (t : ℝ≥0) (a : Ω) :
    ‖normalizedCharacter Z α ξ t a‖ = Real.exp ((t : ℝ) * ‖ξ‖ ^ α) := by
  rw [normalizedCharacter, norm_mul, norm_character, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem norm_stopped_normalizedCharacter_le {d : ℕ} {Ω : Type*}
    (Z : ℝ≥0 → Ω → State d) (α : ℝ) (ξ : State d) (τ : Ω → WithTop ℝ≥0)
    {t T : ℝ≥0} (h : t ≤ T) (a : Ω) :
    ‖stoppedProcess (normalizedCharacter Z α ξ) τ t a‖ ≤ Real.exp ((T : ℝ) * ‖ξ‖ ^ α) := by
  let U := (min (t : WithTop ℝ≥0) (τ a)).untopA
  have hU : U ≤ T := (WithTop.untopA_le (min_le_left _ _)).trans h
  change ‖normalizedCharacter Z α ξ U a‖ ≤ _
  rw [norm_normalizedCharacter, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (show (U : ℝ) ≤ T from hU) (Real.rpow_nonneg (norm_nonneg _) _)

-- The exponential weight cancels the Fourier symbol up to the variation stopping time.
set_option maxHeartbeats 2300000 in
private theorem stopped_normalized_innovation {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    (hMP : SolvesMartingaleProblem R α b)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (hτ : ∀ j, IsStoppingTime R.filtration (variationStop (driftVariation R b) j))
    (ξ : State d) (n : ℕ) :
    Martingale (stoppedProcess (normalizedCharacter (innovation R b) α ((2 * Real.pi) • ξ))
      (variationStop (driftVariation R b) n)) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  let τ := variationStop (driftVariation R b) n
  let F := fourierCharacter ξ
  let G := characterKernel α b ξ
  let c (a : R.Ω) := F (R.process 0 a)
  let X := stoppedProcess (fun r a => F (R.process r a)) τ
  let B := stoppedProcess (statePrimitive R G c) τ
  let W := stoppedProcess (fourierWeight R α b ξ 1) τ
  let M := stoppedProcess (fun r a => F (R.process r a) - c a -
    ∫ v in (0 : ℝ)..(r : ℝ), G (R.process v.toNNReal a)) τ
  let N := stoppedProcess (normalizedCharacter (innovation R b) α ((2 * Real.pi) • ξ)) τ
  have hM : Martingale M R.filtration R.measure :=
    character_stopped_martingale hα hα₂ hb hMP ξ hGood hτ n
  have hc : StronglyMeasurable[R.filtration 0] c :=
    (continuous_fourierCharacter ξ).comp_stronglyMeasurable (R.adapted 0)
  have hG := characterKernel_measurable hα hb ξ
  obtain ⟨C, hC, hKb⟩ := spectralDrift_linear_bound hα hα₂ ξ
  have hGb (x : State d) : ‖G x‖ ≤ C * (1 + ‖b x‖) := by
    change ‖fourierCharacter ξ x * spectralDrift α ξ (b x)‖ ≤ _
    rw [norm_mul, norm_fourierCharacter, one_mul]
    exact hKb _
  have hEq (r : ℝ≥0) (a : R.Ω) : M r a + B r a = X r a := by
    let U := (min (r : WithTop ℝ≥0) (τ a)).untopA
    change F (R.process U a) - c a - (∫ v in (0 : ℝ)..(U : ℝ), G (R.process v.toNNReal a)) +
      (c a + ∫ v in (0 : ℝ)..(U : ℝ), G (R.process v.toNNReal a)) = F (R.process U a)
    ring
  have hMr : ∀ᵐ a ∂ R.measure, ∀ r, Tendsto (fun v => M v a) (𝓝[>] r) (𝓝 (M r a)) := by
    filter_upwards [R.cadlag, (statePrimitive_regular hc hG hGood hGb).2] with a hXa hBa
    intro r
    have hXr := stopped_rightContinuous (τ := τ) (sample := a)
      (M := fun r a => F (R.process r a)) (fun u =>
      (continuous_fourierCharacter ξ).continuousAt.tendsto.comp (hXa.1 u)) r
    have hBr := stopped_rightContinuous (τ := τ) hBa r
    have he (v : ℝ≥0) : X v a - B v a = M v a := by rw [← hEq, add_sub_cancel_right]
    rw [← he r]
    exact (hXr.sub hBr).congr he
  have hNRight := (innovation_cadlag R (hGood.mono fun _ h => h.2)).mono fun _ h r =>
    normalizedCharacter_right α ((2 * Real.pi) • ξ) h.2 r
  refine martingale_of_setIntegral
    (stoppedProcess_adapted_rightContinuous R (normalizedCharacter_adapted (innovation_adapted R hb) α _)
      hNRight (hτ n))
    (fun t => integrable_of_ae_bound
      (((stoppedProcess_adapted_rightContinuous R
        (normalizedCharacter_adapted (innovation_adapted R hb) α _) hNRight (hτ n) t).mono
          (R.filtration.le t)).aestronglyMeasurable)
      (ae_of_all _ (norm_stopped_normalizedCharacter_le _ _ _ _ (le_refl t)))) ?_
  intro s t hst A hA
  let D := 2 + C * (t : ℝ) + C * ((n : ℝ) + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hMb : ∀ᵐ a ∂ R.measure, ∀ r ≤ t, ‖M r a‖ ≤ D := by
    filter_upwards [hGood] with a ha
    intro r hr
    let U := (min (r : WithTop ℝ≥0) (τ a)).untopA
    change ‖F (R.process U a) - c a -
      ∫ v in (0 : ℝ)..(U : ℝ), G (R.process v.toNNReal a)‖ ≤ D
    have hχ : ‖F (R.process U a) - c a‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by simp [F, c, norm_fourierCharacter]; norm_num)
    have hI : ‖∫ v in (0 : ℝ)..(U : ℝ), G (R.process v.toNNReal a)‖ ≤
        C * (r : ℝ) + C * ((n : ℝ) + 1) := by
      rw [← integral_beforeStop (τ := τ) (M := fun u a => G (R.process u a)) a r]
      exact (intervalIntegral.norm_integral_le_integral_norm r.coe_nonneg).trans
        (stopped_measurable_section hG ha hC hGb n r).2
    exact (norm_sub_le _ _).trans (by
      dsimp [D]
      linarith only [hχ, hI, mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ t from hr) hC])
  have hSet := stopped_weighted_setIntegral hα hα₂ hb hGood ξ 1 n (hτ n)
    hG hC hGb hc zero_le_one (fun a => (norm_fourierCharacter ξ (R.process 0 a)).le)
    hM hMr hst hA hD hMb
  have hProd (r : ℝ≥0) (a : R.Ω) : W r a * X r a = N r a :=
    fourierWeight_mul_character R α b ξ _ _
  let g := beforeStop τ (fun u a => G (R.process u a))
  let k := beforeStop τ (fun u a => (-(1 : ℝ) : ℂ) * spectralDrift α ξ (b (R.process u a)))
  change (∫ a in A, W t a * (M t a + B t a) ∂ R.measure) =
    (∫ a in A, W s a * (M s a + B s a) ∂ R.measure) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), W r.toNNReal a *
        (g r.toNNReal a + k r.toNNReal a * (M r.toNNReal a + B r.toNNReal a))) ∂ R.measure at hSet
  simp_rw [hEq, hProd] at hSet
  have hZero (r : ℝ≥0) (a : R.Ω) : g r a + k r a * X r a = 0 := by
    dsimp only [g, k]
    by_cases h : (r : WithTop ℝ≥0) ≤ τ a
    · rw [clipped_eq_on_stop _ h, clipped_eq_on_stop _ h]
      simp only [X, stoppedProcess_eq_of_le h, G, F, characterKernel, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · rw [clipped_eq_after_stop _ h, clipped_eq_after_stop _ h, zero_mul, add_zero]
  simpa only [hZero, mul_zero, integral_zero, add_zero] using hSet.symm

private theorem normalized_innovation_martingale {d : ℕ} (hd : 0 < d) {R : Realization.{u} d}
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) {b : State d → State d} (hb : Measurable b)
    (hM : SolvesMartingaleProblem R α b) (ξ : State d) :
    Martingale (normalizedCharacter (innovation R b) α ξ) R.filtration R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  have hInt := martingaleProblem_drift_integrable hα.le hα₂.le hM
  have hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b := by
    filter_upwards [R.cadlag, hInt] with a hx hi using And.intro hx hi
  have hV a := driftVariation_properties R b a
  have hτ := variationStop_localizing (μ := R.measure) (driftVariation_adapted R hb hGood)
    (fun a => (hV a).1) (fun a => (hV a).2.1)
  let η := (2 * Real.pi)⁻¹ • ξ
  have he : (2 * Real.pi) • η = ξ := smul_inv_smul₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) _
  have hL n := stopped_normalized_innovation hα.le hα₂.le hb hM hGood hτ.isStoppingTime η n
  simp only [he] at hL
  refine martingale_of_bounded_pointwise_limit hL (normalizedCharacter_adapted (innovation_adapted R hb) α ξ)
    (fun t => ⟨Real.exp ((t : ℝ) * ‖ξ‖ ^ α), ae_of_all _ fun a n =>
      norm_stopped_normalizedCharacter_le _ _ _ _ le_rfl a⟩) ?_
  intro t
  filter_upwards [hτ.tendsto_top] with a ha
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(WithTop.tendsto_nhds_top_iff _).1 ha t] with n hn
  exact (stoppedProcess_eq_of_le hn.le).symm

-- The reciprocal weight restores the Fourier symbol for a weak solution.
set_option maxHeartbeats 2200000 in
private theorem weak_stopped_character_compensation {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    {Z : ℝ≥0 → R.Ω → State d} (hZ : IsStableNoise R α Z)
    (hSDE : ∀ᵐ a ∂ R.measure, ∀ t,
      R.process t a = R.process 0 a + driftIntegral R b t a + Z t a)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (ξ : State d) (n : ℕ) (hτ : IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set R.Ω} (hA : MeasurableSet[R.filtration s] A) :
    letI := R.measurableSpace
    let τ := variationStop (driftVariation R b) n
    let X := stoppedProcess (fun r a => fourierCharacter ξ (R.process r a)) τ
    (∫ a in A, X t a - X s a ∂ R.measure) =
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        beforeStop τ (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a) ∂ R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  intro τ X
  let N := normalizedCharacter Z α ((2 * Real.pi) • ξ)
  let M := stoppedProcess N τ
  let W := stoppedProcess (fourierWeight R α b ξ (-1)) τ
  let k := beforeStop τ (fun r a => (-(-1 : ℝ) : ℂ) * spectralDrift α ξ (b (R.process r a)))
  let G := beforeStop τ (fun r a => characterKernel α b ξ (R.process r a))
  have hNr : ∀ᵐ a ∂ R.measure, ∀ r, Tendsto (fun v => N v a) (𝓝[>] r) (𝓝 (N r a)) :=
    hZ.2.1.mono fun _ h r => normalizedCharacter_right α ((2 * Real.pi) • ξ) h.2 r
  have hM : Martingale M R.filtration R.measure :=
    stopped_martingale_rightContinuous R (normalizedCharacter_martingale hZ _) hNr hτ
  have hMr : ∀ᵐ a ∂ R.measure, ∀ r, Tendsto (fun v => M v a) (𝓝[>] r) (𝓝 (M r a)) :=
    hNr.mono fun _ h => stopped_rightContinuous h
  let D := Real.exp ((t : ℝ) * ‖(2 * Real.pi) • ξ‖ ^ α)
  have hMb : ∀ᵐ a ∂ R.measure, ∀ r ≤ t, ‖M r a‖ ≤ D := ae_of_all _ fun a r hr =>
    norm_stopped_normalizedCharacter_le Z α _ τ hr a
  have hSet := stopped_weighted_setIntegral (g₀ := fun _ => 0) (c := fun _ => 0)
    hα hα₂ hb hGood ξ (-1) n hτ (measurable_const) (C := 0) le_rfl
    (fun x => by simp) (stronglyMeasurable_const) (C₀ := 0) le_rfl (fun a => by simp)
    hM hMr hst hA (Real.exp_pos _).le hMb
  have hB (r : ℝ≥0) (a : R.Ω) :
      stoppedProcess (statePrimitive R (fun _ => 0) (fun _ => 0)) τ r a = 0 := by
    change (0 : ℂ) + (∫ _ in (0 : ℝ).._, (0 : ℂ)) = 0
    simp
  have hg (r : ℝ≥0) (a : R.Ω) : beforeStop τ (fun _ _ => (0 : ℂ)) r a = 0 := by
    by_cases h : (r : WithTop ℝ≥0) ≤ τ a
    · exact clipped_eq_on_stop _ h
    · exact clipped_eq_after_stop _ h
  let B := stoppedProcess (statePrimitive R (fun _ => 0) (fun _ => 0)) τ
  let g := beforeStop τ (fun _ _ => (0 : ℂ))
  change (∫ a in A, W t a * (M t a + B t a) ∂ R.measure) =
    (∫ a in A, W s a * (M s a + B s a) ∂ R.measure) +
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), W r.toNNReal a *
        (g r.toNNReal a + k r.toNNReal a * (M r.toNNReal a + B r.toNNReal a))) ∂ R.measure at hSet
  have hB' (r a) : B r a = 0 := hB r a
  have hg' (r a) : g r a = 0 := hg r a
  simp only [hB', hg', add_zero, zero_add] at hSet
  have hProd : ∀ᵐ a ∂ R.measure, ∀ r, W r a * M r a = X r a := by
    filter_upwards [hSDE] with a ha
    intro r
    let U := (min (r : WithTop ℝ≥0) (τ a)).untopA
    exact fourierWeight_mul_normalized α ξ U a (ha U)
  have hDeriv : ∀ᵐ a ∂ R.measure, ∀ r, W r a * (k r a * M r a) = G r a := by
    filter_upwards [hProd] with a ha
    intro r
    by_cases h : (r : WithTop ℝ≥0) ≤ τ a
    · rw [mul_left_comm, ha r]
      simp only [X, stoppedProcess_eq_of_le h]
      simp only [k, G, clipped_eq_on_stop _ h, Complex.ofReal_neg, neg_neg, Complex.ofReal_one, one_mul,
        characterKernel, mul_comm]
    · simp only [k, G, clipped_eq_after_stop _ h, zero_mul, mul_zero]
  have hL (r : ℝ≥0) : (∫ a in A, W r a * M r a ∂ R.measure) = ∫ a in A, X r a ∂ R.measure :=
    integral_congr_ae (ae_restrict_of_ae (hProd.mono fun _ h => h r))
  have hR : (∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
      W r.toNNReal a * (k r.toNNReal a * M r.toNNReal a)) ∂ R.measure) =
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), G r.toNNReal a) ∂ R.measure := by
    apply integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hDeriv] with a ha
    exact integral_congr_ae (ae_of_all _ fun r => ha r.toNNReal)
  change (∫ a in A, W t a * M t a ∂ R.measure) =
    (∫ a in A, W s a * M s a ∂ R.measure) + _ at hSet
  rw [hL t, hL s, hR] at hSet
  have hXa := stoppedProcess_adapted_rightContinuous R
    (fun r => (continuous_fourierCharacter ξ).comp_stronglyMeasurable (R.adapted r))
    (R.cadlag.mono fun _ h r => (continuous_fourierCharacter ξ).continuousAt.tendsto.comp (h.1 r)) hτ
  have hXi (r : ℝ≥0) : Integrable (X r) R.measure := integrable_of_ae_bound
    (((hXa r).mono (R.filtration.le r)).aestronglyMeasurable)
    (ae_of_all _ fun _ => (norm_fourierCharacter ξ _).le)
  rw [integral_sub (hXi t).integrableOn (hXi s).integrableOn]
  linear_combination hSet

private theorem continuous_fourierCharacter_joint {d : ℕ} :
    Continuous (fun p : State d × State d => fourierCharacter p.1 p.2) := by
  simp only [fourierCharacter_eq]
  fun_prop

private theorem measurable_characterKernel_joint {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {b : State d → State d} (hb : Measurable b) :
    Measurable (fun p : State d × State d => characterKernel α b p.1 p.2) := by
  change Measurable (fun p : State d × State d =>
    fourierCharacter p.1 p.2 * spectralDrift α p.1 (b p.2))
  have hArg : Measurable (fun p : State d × State d => (p.1, b p.2)) :=
    measurable_fst.prodMk (hb.comp measurable_snd)
  have hSymbol : Measurable (fun p : State d × State d => spectralDrift α p.1 p.2) :=
    (continuous_spectralDrift (d := d) hα).measurable
  have hComp : Measurable (fun p : State d × State d => spectralDrift α p.1 (b p.2)) :=
    hSymbol.comp hArg
  exact (continuous_fourierCharacter_joint (d := d)).measurable.mul hComp

private def frequencyEnvelope {d : ℕ} (F : 𝓢(State d, ℂ)) (ξ : State d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) * ‖F ξ‖

private theorem frequencyEnvelope_integrable {d : ℕ} (F : 𝓢(State d, ℂ)) :
    Integrable (frequencyEnvelope F) := by
  unfold frequencyEnvelope
  simpa only [add_mul, one_mul, Pi.add_def] using
    F.integrable.norm.add (F.integrable_pow_mul volume 2)

private theorem characterKernel_poly_bound {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2)
    (b : State d → State d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ x, ‖characterKernel α b ξ x‖ ≤
      (C * (1 + ‖ξ‖ ^ 2)) * (1 + ‖b x‖) := by
  let B := 2 * Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : 0 ≤ 1 + 2 * B^2 := by positivity
  refine ⟨1 + 2 * B^2 + B, add_nonneg hB' hB, fun ξ x => ?_⟩
  rw [characterKernel, norm_mul, norm_fourierCharacter, one_mul]
  have h : ‖spectralDrift α ξ (b x)‖ ≤ (1 + 2 * B^2 + B * ‖b x‖) * (1 + ‖ξ‖^2) := by
    simpa [B] using norm_translated_spectralDrift hα hα₂ (0 : State d) ξ (b x)
      (a := 1) zero_le_one le_rfl
  refine h.trans ?_
  have hA : 1 + 2 * B ^ 2 + B * ‖b x‖ ≤ (1 + 2 * B ^ 2 + B) * (1 + ‖b x‖) := by
    nlinarith [mul_nonneg hB' (norm_nonneg (b x))]
  calc
    _ ≤ ((1 + 2 * B ^ 2 + B) * (1 + ‖b x‖)) * (1 + ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring

private theorem beforeStop_kernel_measurable {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {b : State d → State d} (hb : Measurable b)
    {Ω : Type*} [MeasurableSpace Ω] (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (X : ℝ × Ω → State d) (hX : Measurable X) :
    Measurable (fun p : (ℝ × Ω) × State d =>
      beforeStop τ (fun r a => characterKernel α b p.2 (X ((r : ℝ), a)))
        p.1.1.toNNReal p.1.2) := by
  let T : Set ((ℝ × Ω) × State d) := {p | (p.1.1.toNNReal : WithTop ℝ≥0) ≤ τ p.1.2}
  have hT : MeasurableSet T := measurableSet_le
    (WithTop.measurable_coe.comp (measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)))
    (hτ.comp (measurable_snd.comp measurable_fst))
  have hX' : Measurable (fun p : (ℝ × Ω) × State d => X ((p.1.1.toNNReal : ℝ), p.1.2)) :=
    hX.comp (((NNReal.continuous_coe.measurable.comp measurable_real_toNNReal).comp
      (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))
  have hm := ((measurable_characterKernel_joint hα hb).comp (measurable_snd.prodMk hX')).indicator hT
  convert hm using 1
  funext p
  by_cases h : (p.1.1.toNNReal : WithTop ℝ≥0) ≤ τ p.1.2
  · rw [clipped_eq_on_stop _ h, Set.indicator_of_mem (show p ∈ T from h)]
    rfl
  · rw [clipped_eq_after_stop _ h, Set.indicator_of_notMem (show p ∉ T from h)]

set_option maxHeartbeats 1300000 in
private theorem weighted_character_fubini {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → State d} (hY : Measurable Y)
    {f : State d → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun ξ => (∫ a, fourierCharacter ξ (Y a) ∂μ) * (𝓕 f) ξ) ∧
      (∫ ξ, (∫ a, fourierCharacter ξ (Y a) ∂μ) * (𝓕 f) ξ) = ∫ a, f (Y a) ∂μ := by
  let F := 𝓕 (hc.toSchwartzMap hf)
  have hF (ξ : State d) : F ξ = (𝓕 f) ξ := rfl
  have hi : Integrable (fun p : State d × Ω => fourierCharacter p.1 (Y p.2) * F p.1)
      (volume.prod μ) := by
    refine (F.integrable.norm.mul_prod (integrable_const (μ := μ) (1 : ℝ))).mono'
      ((continuous_fourierCharacter_joint.measurable.comp
        (measurable_fst.prodMk (hY.comp measurable_snd))).aestronglyMeasurable.mul
          (F.continuous.measurable.comp measurable_fst).aestronglyMeasurable)
      (ae_of_all _ fun p => by simp [norm_mul, norm_fourierCharacter])
  refine ⟨?_, ?_⟩
  · simpa only [integral_mul_const, hF] using hi.integral_prod_left
  simp_rw [← hF, ← integral_mul_const]
  change (∫ ξ, (∫ a, fourierCharacter ξ (Y a) * F ξ ∂μ)) = _
  rw [integral_integral_swap hi]
  apply integral_congr_ae (ae_of_all _ fun a => ?_)
  have he := congrFun (fourier_inverse_smooth hf hc) (Y a)
  simpa only [fourierInv_eq_character, hF] using he

set_option maxHeartbeats 1300000 in
private theorem weighted_kernel_path {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {a : R.Ω} (ha : a ∈ integrablePaths R b) (τ : R.Ω → WithTop ℝ≥0)
    (s t : ℝ≥0) :
    (∫ ξ, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
      beforeStop τ (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a) *
      (𝓕 (fun x => (f x : ℂ))) ξ) =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), beforeStop τ
        (fun u a => (generator α b f (R.process u a) : ℂ)) r.toNNReal a := by
  let g : State d → ℂ := fun x => (f x : ℂ)
  let F := 𝓕 ((hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf))
  let J := Set.Ioc (s : ℝ) (t : ℝ)
  let K (r : ℝ) (ξ : State d) := beforeStop τ
    (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a
  have hK : Measurable (fun p : ℝ × State d => K p.1 p.2) := by
    let S : Set (ℝ × State d) := {p | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a}
    have hS : MeasurableSet S := measurableSet_le
      (WithTop.measurable_coe.comp (measurable_real_toNNReal.comp measurable_fst)) measurable_const
    have hm := ((measurable_characterKernel_joint hα hb).comp
      (measurable_snd.prodMk ((path_measurable R ha.1).comp measurable_fst))).indicator hS
    convert hm using 1
    funext p
    change beforeStop τ (fun u a => characterKernel α b p.2 (R.process u a)) p.1.toNNReal a = _
    by_cases h : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a
    · rw [clipped_eq_on_stop _ h, Set.indicator_of_mem (show p ∈ S from h)]
      rfl
    · rw [clipped_eq_after_stop _ h, Set.indicator_of_notMem (show p ∉ S from h)]
  obtain ⟨C, hC, hKBound⟩ := characterKernel_poly_bound hα hα₂ b
  let Q (r : ℝ) := C * (1 + ‖b (R.process r.toNNReal a)‖)
  have hQ : IntegrableOn Q J :=
    ((intervalIntegrable_const.add (ha.2 t).norm).const_mul C).1.mono_set
      (Set.Ioc_subset_Ioc_left s.coe_nonneg)
  have hInt : Integrable (fun p : ℝ × State d => K p.1 p.2 * F p.2)
      ((volume.restrict J).prod volume) := by
    refine (hQ.mul_prod (frequencyEnvelope_integrable F)).mono'
      (hK.aestronglyMeasurable.mul (F.continuous.measurable.comp measurable_snd).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases h : (p.1.toNNReal : WithTop ℝ≥0) ≤ τ a
    · change ‖beforeStop τ (fun u a => characterKernel α b p.2 (R.process u a))
          p.1.toNNReal a * F p.2‖ ≤ _
      rw [clipped_eq_on_stop _ h, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hKBound _ _) (norm_nonneg _)).trans_eq
        (by dsimp [Q, frequencyEnvelope]; ring)
    · change ‖beforeStop τ (fun u a => characterKernel α b p.2 (R.process u a))
          p.1.toNNReal a * F p.2‖ ≤ _
      rw [clipped_eq_after_stop _ h, zero_mul, norm_zero]
      dsimp [Q, frequencyEnvelope]
      positivity
  change (∫ ξ, (∫ r in J, K r ξ) * F ξ) = _
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hInt]
  apply integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases h : (r.toNNReal : WithTop ℝ≥0) ≤ τ a
  · simp_rw [K, clipped_eq_on_stop _ h]
    change spectralIntegral α g (R.process r.toNNReal a) (b (R.process r.toNNReal a)) = _
    exact spectralIntegral_real hα hα₂ hf hc b _
  · simp_rw [K, clipped_eq_after_stop _ h, zero_mul, integral_zero]

-- Schwartz decay and the stopped drift variation justify exchanging the integrals.
set_option maxHeartbeats 1600000 in
private theorem weighted_kernel_fubini {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    (n : ℕ) (hτ : IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    (s t : ℝ≥0) (A : Set R.Ω) :
    letI := R.measurableSpace
    let τ := variationStop (driftVariation R b) n
    (∫ ξ, (∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
      beforeStop τ (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a) ∂ R.measure) *
      (𝓕 (fun x => (f x : ℂ))) ξ) =
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
        beforeStop τ (fun u a => (generator α b f (R.process u a) : ℂ)) r.toNNReal a) ∂ R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  intro τ
  let μ := R.measure.restrict A
  let J := Set.Ioc (s : ℝ) (t : ℝ)
  let F := 𝓕 ((hc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf))
  let Q (a : R.Ω) (ξ : State d) := ∫ r in J,
    beforeStop τ (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a
  let Y (p : ℝ × R.Ω) := regularProcess R (min p.1.toNNReal t) p.2
  have hY : Measurable Y := by
    have hBase : Measurable (fun p : R.Ω × ℝ => regularProcess R (min p.2.toNNReal t) p.1) :=
      (measurable_capped_real_process R t).mono
        (sup_le_sup (MeasurableSpace.comap_mono (R.filtration.le t)) le_rfl) le_rfl
    exact hBase.comp measurable_swap
  have hm := beforeStop_kernel_measurable hα hb τ hτ.measurable' Y hY
  have hReg : Measurable (fun p : (R.Ω × State d) × ℝ =>
      beforeStop τ (fun u a => characterKernel α b p.1.2 (Y ((u : ℝ), a)))
        p.2.toNNReal p.1.1) := by
    exact hm.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have haGood : ∀ᵐ p ∂μ.prod (volume : Measure (State d)), p.1 ∈ integrablePaths R b :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure (State d)))).ae
      (ae_restrict_of_ae hGood)
  have hQ : AEStronglyMeasurable (fun p : R.Ω × State d => Q p.1 p.2)
      (μ.prod volume) := by
    apply (hReg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict J)).aestronglyMeasurable.congr
    filter_upwards [haGood] with p hp
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    by_cases h : (r.toNNReal : WithTop ℝ≥0) ≤ τ p.1
    · simp only [clipped_eq_on_stop _ h, Y, Real.toNNReal_coe, min_eq_left hrt,
        regularProcess_good R hp.1]
    · simp only [clipped_eq_after_stop _ h]
  obtain ⟨C, hC, hKb⟩ := characterKernel_poly_bound hα hα₂ b
  have hIQ : Integrable (fun p : R.Ω × State d => Q p.1 p.2 * F p.2) (μ.prod volume) := by
    let B := C * ((t : ℝ) + ((n : ℝ) + 1))
    refine ((integrable_const (μ := μ) B).mul_prod (frequencyEnvelope_integrable F)).mono'
      (hQ.mul (F.continuous.measurable.comp measurable_snd).aestronglyMeasurable) ?_
    filter_upwards [haGood] with p hp
    let K (r : ℝ) := beforeStop τ
      (fun u a => characterKernel α b p.2 (R.process u a)) r.toNNReal p.1
    have hKn : 0 ≤ C * (1 + ‖p.2‖ ^ 2) := by positivity
    obtain ⟨hKi, hKb'⟩ := stopped_measurable_section
      (characterKernel_measurable hα hb p.2) hp hKn (hKb p.2) n t
    have h : ‖Q p.1 p.2‖ ≤ C * (1 + ‖p.2‖ ^ 2) * (t : ℝ) +
        C * (1 + ‖p.2‖ ^ 2) * ((n : ℝ) + 1) := by
      change ‖∫ r in J, K r‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [intervalIntegral.integral_of_le t.coe_nonneg] at hKb'
      exact (integral_mono_measure
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_left s.coe_nonneg) le_rfl)
        (ae_of_all _ fun _ => norm_nonneg _) hKi.1.norm).trans hKb'
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq
      (by dsimp [B, frequencyEnvelope]; ring)
  change (∫ ξ, (∫ a, Q a ξ ∂μ) * F ξ) = _
  simp_rw [← integral_mul_const]
  rw [← integral_integral_swap hIQ]
  apply integral_congr_ae
  refine ae_restrict_of_ae (hGood.mono fun a ha => ?_)
  exact weighted_kernel_path hα hα₂ hb hf hc ha τ s t

set_option maxHeartbeats 1800000 in
private theorem weak_stopped_test_compensation {d : ℕ} {R : Realization.{u} d}
    {α : ℝ} (hα : 0 ≤ α) (hα₂ : α ≤ 2) {b : State d → State d} (hb : Measurable b)
    {Z : ℝ≥0 → R.Ω → State d} (hZ : IsStableNoise R α Z)
    (hSDE : ∀ᵐ a ∂ R.measure, ∀ t,
      R.process t a = R.process 0 a + driftIntegral R b t a + Z t a)
    (hGood : ∀ᵐ a ∂ R.measure, a ∈ integrablePaths R b)
    {f : State d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (n : ℕ) (hτ : IsStoppingTime R.filtration (variationStop (driftVariation R b) n))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set R.Ω} (hA : MeasurableSet[R.filtration s] A) :
    letI := R.measurableSpace
    let τ := variationStop (driftVariation R b) n
    let Y := stoppedProcess R.process τ
    (∫ a in A, f (Y t a) - f (Y s a) ∂ R.measure) =
      ∫ a in A, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), beforeStop τ
        (fun u a => generator α b f (R.process u a)) r.toNNReal a) ∂ R.measure := by
  letI := R.measurableSpace
  letI : IsProbabilityMeasure R.measure := R.probability
  intro τ Y
  let μ := R.measure.restrict A
  let g : State d → ℂ := fun x => (f x : ℂ)
  let F := 𝓕 g
  have hYa : StronglyAdapted R.filtration Y :=
    stoppedProcess_adapted_rightContinuous R R.adapted (R.cadlag.mono fun _ h => h.1) hτ
  have hYm (r : ℝ≥0) : Measurable (Y r) :=
    ((hYa r).mono (R.filtration.le r)).measurable
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hgc : HasCompactSupport g := hc.comp_left Complex.ofReal_zero
  let L (r : ℝ≥0) (ξ : State d) := ∫ a, fourierCharacter ξ (Y r a) ∂μ
  let K (ξ : State d) := ∫ a, (∫ r in Set.Ioc (s : ℝ) (t : ℝ),
    beforeStop τ (fun u a => characterKernel α b ξ (R.process u a)) r.toNNReal a) ∂μ
  have hChar (ξ : State d) : L t ξ - L s ξ = K ξ := by
    have hi (r : ℝ≥0) : Integrable (fun a => fourierCharacter ξ (Y r a)) μ :=
      integrable_of_ae_bound ((continuous_fourierCharacter ξ).measurable.comp (hYm r)).aestronglyMeasurable
        (ae_of_all _ fun a => (norm_fourierCharacter ξ (Y r a)).le)
    dsimp only [L]
    rw [← integral_sub (hi t) (hi s)]
    exact weak_stopped_character_compensation hα hα₂ hb hZ hSDE hGood ξ n hτ hst hA
  obtain ⟨hit, ht⟩ := weighted_character_fubini (μ := μ) (hYm t) hg hgc
  obtain ⟨his, hs⟩ := weighted_character_fubini (μ := μ) (hYm s) hg hgc
  have hw : (∫ ξ, (L t ξ * F ξ - L s ξ * F ξ)) = ∫ ξ, K ξ * F ξ := by
    apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
    rw [← sub_mul, hChar ξ]
  rw [integral_sub hit his, ht, hs] at hw
  have hk := weighted_kernel_fubini hα hα₂ hb hf hc hGood n hτ s t A
  change (∫ ξ, K ξ * F ξ) = _ at hk
  rw [hk] at hw
  let G : ℝ≥0 → R.Ω → ℝ := fun u a => generator α b f (R.process u a)
  have hCast (r : ℝ≥0) (a : R.Ω) :
      beforeStop τ (fun u a => (generator α b f (R.process u a) : ℂ)) r a =
        ((beforeStop τ G r a : ℝ) : ℂ) := by
    by_cases h : (r : WithTop ℝ≥0) ≤ τ a
    · simp only [clipped_eq_on_stop _ h, G]
    · simp only [clipped_eq_after_stop _ h, Complex.ofReal_zero]
  change (∫ a, (f (Y t a) : ℂ) ∂μ) - (∫ a, (f (Y s a) : ℂ) ∂μ) =
    ∫ a, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), beforeStop τ
      (fun u a => (generator α b f (R.process u a) : ℂ)) r.toNNReal a) ∂μ at hw
  have hCastIntegral :
      (∫ a, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), beforeStop τ
        (fun u a => (generator α b f (R.process u a) : ℂ)) r.toNNReal a) ∂μ) =
      (((∫ a, (∫ r in Set.Ioc (s : ℝ) (t : ℝ), beforeStop τ G r.toNNReal a) ∂μ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun r => hCast r.toNNReal a)
  rw [hCastIntegral] at hw
  simp only [integral_complex_ofReal, ← Complex.ofReal_sub, Complex.ofReal_inj] at hw
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuous hf.continuous
  have hfi (r : ℝ≥0) : Integrable (fun a => f (Y r a)) μ :=
    integrable_of_ae_bound (hf.continuous.measurable.comp (hYm r)).aestronglyMeasurable
      (ae_of_all _ fun a => hD (Y r a))
  change (∫ a, f (Y t a) - f (Y s a) ∂μ) = _
  rw [integral_sub (hfi t) (hfi s)]
  exact hw

set_option maxHeartbeats 2200000 in
theorem OMA.solution : type_of% @OMA.S_mo_297619.main := by
  intro d hd α hα hα₂ b hb P
  constructor
  · rintro ⟨R, hLaw, hM⟩
    have hInt := martingaleProblem_drift_integrable hα.le hα₂.le hM
    refine ⟨R, hLaw, innovation R b, ?_, ?_⟩
    · exact stable_noise_of_character (innovation_adapted R hb)
        (innovation_cadlag R hInt) (fun s t hst A hA ξ =>
          weighted_character_of_normalized_martingale (innovation_adapted R hb)
            (normalized_innovation_martingale hd hα hα₂ hb hM ξ) s t hst A hA)
    · filter_upwards [R.cadlag, hInt] with sample hpath hs
      intro t
      refine ⟨hs t, ?_⟩
      simp only [innovation, driftIntegral_eq hpath]
      abel
  · rintro ⟨R, hLaw, Z, hZ, hSDE⟩
    letI : MeasurableSpace R.Ω := R.measurableSpace
    have hInt : ∀ᵐ sample ∂ R.measure, ∀ t : ℝ≥0,
        IntervalIntegrable (fun r : ℝ => b (R.process r.toNNReal sample)) volume 0 (t : ℝ) :=
      hSDE.mono (fun _ h t => (h t).1)
    refine ⟨R, hLaw, ?_⟩
    intro f hf hc
    letI : IsProbabilityMeasure R.measure := R.probability
    have hGen := generator_intervalIntegrable hα.le hα₂.le hb hf hc hInt
    have hGood : ∀ᵐ sample ∂ R.measure, sample ∈ integrablePaths R b := by
      filter_upwards [R.cadlag, hInt] with sample hpath hi using And.intro hpath hi
    let V := driftVariation R b
    let τ := variationStop V
    let M : ℝ≥0 → R.Ω → ℝ := fun t sample =>
      f (R.process t sample) - f (R.process 0 sample) -
        ∫ r in (0 : ℝ)..(t : ℝ), generator α b f (R.process r.toNNReal sample)
    have hV sample := driftVariation_properties R b sample
    have hτ : IsLocalizingSequence R.filtration τ R.measure :=
      variationStop_localizing (driftVariation_adapted R hb hGood)
        (fun sample => (hV sample).1) (fun sample => (hV sample).2.1)
    obtain ⟨hM, hRight⟩ := compensated_regular R hα.le hα₂.le hb hf hc hGen
    refine ⟨hGen, τ, hτ, ?_⟩
    intro n
    have hPos : {sample | ⊥ < τ n sample} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro sample
      exact variationStop_positive (hV sample).1 (hV sample).2.1 (hV sample).2.2 n
    simp only [hPos, Set.indicator_univ]
    have hAdapt := stoppedProcess_adapted_rightContinuous R hM hRight (hτ.isStoppingTime n)
    have hIntegrable (t : ℝ≥0) : Integrable (stoppedProcess M (τ n) t) R.measure :=
      stopped_compensated_integrable R hα.le hα₂.le hf hc hGood n t
        ((hAdapt t).mono (R.filtration.le t))
    refine ⟨martingale_of_setIntegral hAdapt hIntegrable ?_, hIntegrable⟩
    intro s t hst A hA
    have hEqSDE : ∀ᵐ a ∂ R.measure, ∀ r,
        R.process r a = R.process 0 a + driftIntegral R b r a + Z r a := by
      filter_upwards [R.cadlag, hSDE] with a hPath hSol
      intro r
      rw [driftIntegral_eq hPath]
      exact (hSol r).2
    let Y := stoppedProcess R.process (τ n)
    let G := beforeStop (τ n) (fun r a => generator α b f (R.process r a))
    let J (a : R.Ω) := ∫ r in Set.Ioc (s : ℝ) (t : ℝ), G r.toNNReal a
    let H (a : R.Ω) := f (Y t a) - f (Y s a)
    have hFourier : (∫ a in A, H a ∂ R.measure) = ∫ a in A, J a ∂ R.measure :=
      weak_stopped_test_compensation hα.le hα₂.le hb hZ hEqSDE hGood hf hc n
        (hτ.isStoppingTime n) hst hA
    have hPathEq : (fun a => stoppedProcess M (τ n) t a - stoppedProcess M (τ n) s a)
        =ᵐ[R.measure] (fun a => H a - J a) := by
      filter_upwards [hGen] with a ha
      have hClip (r : ℝ≥0) : IntervalIntegrable (fun v : ℝ => G v.toNNReal a) volume 0 (r : ℝ) := by
        let E : Set ℝ := {v | (v.toNNReal : WithTop ℝ≥0) ≤ τ n a}
        have hE : MeasurableSet E := measurableSet_le
          (WithTop.measurable_coe.comp measurable_real_toNNReal) measurable_const
        have hCongr : (fun v : ℝ => G v.toNNReal a) =
            E.indicator (fun v => generator α b f (R.process v.toNNReal a)) := by
          funext v
          by_cases h : v ∈ E
          · simp only [G, clipped_eq_on_stop _ (show (v.toNNReal : WithTop ℝ≥0) ≤ τ n a from h),
              Set.indicator_of_mem h]
          · simp only [G, clipped_eq_after_stop _ (show ¬ (v.toNNReal : WithTop ℝ≥0) ≤ τ n a from h),
              Set.indicator_of_notMem h]
        rw [hCongr]
        exact ⟨(ha r).1.indicator hE, (ha r).2.indicator hE⟩
      have hI := intervalIntegral.integral_interval_sub_left (hClip t) (hClip s)
      rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)] at hI
      change (∫ v in (0 : ℝ)..(t : ℝ), G v.toNNReal a) -
        (∫ v in (0 : ℝ)..(s : ℝ), G v.toNNReal a) = J a at hI
      have hStop (r : ℝ≥0) : stoppedProcess M (τ n) r a =
          f (Y r a) - f (R.process 0 a) - (∫ v in (0 : ℝ)..(r : ℝ), G v.toNNReal a) := by
        simp only [G, integral_beforeStop]
        rfl
      rw [hStop t, hStop s, ← hI]
      dsimp only [H]
      ring
    have hYa : StronglyAdapted R.filtration Y :=
      stoppedProcess_adapted_rightContinuous R R.adapted (R.cadlag.mono fun _ h => h.1)
        (hτ.isStoppingTime n)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hf.continuous
    have hF (r : ℝ≥0) : Integrable (fun a => f (Y r a)) R.measure :=
      integrable_of_ae_bound
        (hf.continuous.comp_stronglyMeasurable ((hYa r).mono (R.filtration.le r))).aestronglyMeasurable
        (ae_of_all _ fun a => hB (Y r a))
    have hH : Integrable H R.measure := (hF t).sub (hF s)
    have hMsub := (hIntegrable t).sub (hIntegrable s)
    have hJ : Integrable J R.measure := (hH.sub hMsub).congr (hPathEq.mono fun a ha => by
      change H a - (stoppedProcess M (τ n) t a - stoppedProcess M (τ n) s a) = J a
      change stoppedProcess M (τ n) t a - stoppedProcess M (τ n) s a = H a - J a at ha
      rw [ha]
      ring)
    have he := integral_congr_ae (ae_restrict_of_ae (s := A) hPathEq)
    rw [integral_sub (hIntegrable t).integrableOn (hIntegrable s).integrableOn,
      integral_sub hH.integrableOn hJ.integrableOn, hFourier, sub_self] at he
    exact (sub_eq_zero.mp he).symm

end
