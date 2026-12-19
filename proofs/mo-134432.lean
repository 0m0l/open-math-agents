import OMAStatements.S_mo_134432

/-
Weak compactness of likelihood ratios along a filtration
Question by Jerry, https://mathoverflow.net/questions/134432 (CC BY-SA 4.0).
Lean statement by @Eloitor (#260578). Original proof by @evnsnclr (#266000).
Modified by @science-prince under Apache-2.0, 2026-12-13.
Source https://github.com/lefttosolve2/open-math-agents/blob/e3ad3dbb806067c3b13fab18631e952bb6a00432/proofs/mo-134432.lean

This version exchanges nonnegative integrals before passing to real values,
uses a cluster point for the small-set criterion, and proves closedness of
the compatible observations directly. The following is the original crux.

Crux: For every type α, measurable space on α, finite measure μ on α,
and continuous real linear functional L on Lp ℝ 1 μ, there exists a finite
measure ν on α with ν ≤ ENNReal.ofReal (2 * ‖L‖) • μ such that for every
f : Lp ℝ 1 μ, L f + ‖L‖ * (∫ x, f x ∂μ) = ∫ x, f x ∂ν. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace OMA

private theorem measureOfSmallSets {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (v : Set α → ℝ≥0∞)
    (v0 : v ∅ = 0)
    (vadd : ∀ ⦃s t : Set α⦄, MeasurableSet s → MeasurableSet t →
      Disjoint s t → v (s ∪ t) = v s + v t)
    (vfin : ∀ s, MeasurableSet s → v s ≠ ∞)
    (vsmall : ∀ ε > 0, ∃ δ > 0, ∀ s, MeasurableSet s → μ s ≤ δ → v s ≤ ε) :
    ∃ ν : Measure α, ∀ s, MeasurableSet s → ν s = v s := by
  let r : IsSetRing {s : Set α | MeasurableSet s} :=
    ⟨MeasurableSet.empty, fun {_ _} hs ht => MeasurableSet.union hs ht,
      fun {_ _} hs ht => MeasurableSet.diff hs ht⟩
  let c := r.addContent_of_union v v0 (fun {_ _} hs ht hd => vadd hs ht hd)
  have hc : ∀ s, c s = v s := fun _ => rfl
  refine ⟨Measure.ofMeasurable (fun s _ => v s) v0 ?_, fun s hs =>
    Measure.ofMeasurable_apply s hs⟩
  intro f hf hd
  simp only [← hc]
  refine addContent_iUnion_eq_sum_of_tendsto_zero r c
    (fun s hs => hc s ▸ vfin s hs) ?_ hf (MeasurableSet.iUnion hf) hd
  intro s hs ha hEmpty
  have ht : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    simpa [hEmpty, Function.comp_def] using
      (tendsto_measure_iInter_atTop (μ := μ) (fun n => (hs n : MeasurableSet _).nullMeasurableSet)
        ha ⟨0, measure_ne_top _ _⟩)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := vsmall ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht δ hδ] with n hn
  exact hc (s n) ▸ h _ (hs n) hn

private def intAgainst {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ν ≤ c • μ) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  L1.integralCLM.comp (Lp.LpToLpOfMeasureLeSMul hc h)

private theorem intAgainst_apply {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ν ≤ c • μ) (f : Lp ℝ 1 μ) :
    intAgainst hc h f = ∫ x, f x ∂ν := by
  change L1.integralCLM (Lp.LpToLpOfMeasureLeSMul hc h f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc h f)

private theorem shiftedFunctional {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (L : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ (ν : Measure α) (_hν : ν ≤ ENNReal.ofReal (2 * ‖L‖) • μ),
      ∀ f : Lp ℝ 1 μ, L f + ‖L‖ * (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  classical
  let I (s : Set α) (hs : MeasurableSet s) : Lp ℝ 1 μ :=
    indicatorConstLp 1 hs (measure_ne_top _ _) 1
  have hI (s) (hs : MeasurableSet s) : ‖I s hs‖ = μ.real s := by
    simp [I, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, measureReal_def]
  have hB (s) (hs : MeasurableSet s) :
      0 ≤ L (I s hs) + ‖L‖ * μ.real s ∧
      L (I s hs) + ‖L‖ * μ.real s ≤ 2 * ‖L‖ * μ.real s := by
    have h := L.le_opNorm (I s hs)
    rw [hI, Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  let v (s : Set α) : ℝ≥0∞ :=
    if hs : MeasurableSet s then ENNReal.ofReal (L (I s hs) + ‖L‖ * μ.real s) else 0
  have hv (s) (hs : MeasurableSet s) :
      v s = ENNReal.ofReal (L (I s hs) + ‖L‖ * μ.real s) := dif_pos hs
  have hvle (s) (hs : MeasurableSet s) : v s ≤ ENNReal.ofReal (2 * ‖L‖) * μ s := by
    rw [hv s hs, ← ENNReal.ofReal_toReal (measure_ne_top μ s), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hB s hs).2
  obtain ⟨ν, hν⟩ := measureOfSmallSets μ v (by simp [v, I, indicatorConstLp_empty])
    (fun {s t} hs ht hd => by
      rw [hv _ (hs.union ht), hv _ hs, hv _ ht, measureReal_union hd ht]
      have h : I (s ∪ t) (hs.union ht) = I s hs + I t ht :=
        indicatorConstLp_disjoint_union hs ht (measure_ne_top _ _) (measure_ne_top _ _) hd 1
      rw [h, map_add, mul_add]
      rw [← ENNReal.ofReal_add (hB s hs).1 (hB t ht).1]
      congr 1
      ring)
    (fun s hs => hv s hs ▸ ENNReal.ofReal_ne_top)
    (fun ε hε => by
      let c := ENNReal.ofReal (2 * ‖L‖)
      refine ⟨ε / (c + 1), ENNReal.div_pos hε.ne' (by finiteness), ?_⟩
      intro s hs h
      calc
        v s ≤ c * μ s := hvle s hs
        _ ≤ (c + 1) * (ε / (c + 1)) := mul_le_mul' (by simp) h
        _ = ε := ENNReal.mul_div_cancel (by simp) (by finiteness))
  have hdom : ν ≤ ENNReal.ofReal (2 * ‖L‖) • μ := by
    refine Measure.le_iff.mpr fun s hs => ?_
    simpa [hν s hs] using hvle s hs
  refine ⟨ν, hdom, ?_⟩
  let S : Lp ℝ 1 μ →L[ℝ] ℝ := L + ‖L‖ • L1.integralCLM
  let T := intAgainst ENNReal.ofReal_ne_top hdom
  have hST (f : Lp ℝ 1 μ) : S f = T f := by
    refine Lp.induction ENNReal.one_ne_top (fun f => S f = T f) ?_ ?_
      (isClosed_eq S.continuous T.continuous) f
    · intro a s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hi : indicatorConstLp 1 hs hμs.ne a = a • I s hs := by
        unfold I indicatorConstLp
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact Eventually.of_forall fun x => (smul_indicator_one_apply s a x).symm
      rw [hi, map_smul, map_smul]
      congr 1
      have hset (ρ : Measure α) (hρ : ρ ≪ μ) :
          (∫ x, I s hs x ∂ρ) = ρ.real s := by
        rw [integral_congr_ae (hρ.ae_eq (indicatorConstLp_coeFn (p := 1)
          (c := (1 : ℝ)) (hμs := hμs.ne))), integral_indicator hs, setIntegral_const]
        simp
      change L (I s hs) + ‖L‖ * L1.integralCLM (I s hs) = intAgainst _ hdom (I s hs)
      rw [intAgainst_apply, ← L1.integral_eq, L1.integral_eq_integral, hset μ (Measure.AbsolutelyContinuous.rfl),
        hset ν (Measure.absolutelyContinuous_of_le_smul hdom), measureReal_def (μ := ν),
        hν s hs, hv s hs, ENNReal.toReal_ofReal (hB s hs).1]
    · intro f g hf hg _ h₁ h₂
      rw [map_add, map_add, h₁, h₂]
  intro f
  simpa only [S, T, add_apply, smul_apply, smul_eq_mul,
    ← L1.integral_eq, L1.integral_eq_integral, intAgainst_apply] using hST f

private abbrev Events (α : Type*) [MeasurableSpace α] := {s : Set α // MeasurableSet s}

private def coordinates {α : Type*} [MeasurableSpace α]
    (p : ProbabilityMeasure α) (s : Events α) : ℝ := p.toMeasure.real s.1

private def realDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ProbabilityMeasure α) : Lp ℝ 1 μ :=
  Measure.integrable_toReal_rnDeriv.toL1 (fun x => (p.toMeasure.rnDeriv μ x).toReal)

private theorem lowerLIntegral {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    (p : X → ProbabilityMeasure α)
    (hp : ∀ s : Events α, Continuous fun x => coordinates (p x) s)
    {g : α → ℝ≥0∞} (hg : Measurable g)
    (hfin : ∀ x, (∫⁻ a, g a ∂(p x).toMeasure) ≠ ∞) :
    LowerSemicontinuous fun x => (∫⁻ a, g a ∂(p x).toMeasure).toReal := by
  classical
  have hle n x := lintegral_eapprox_le_lintegral (μ := (p x).toMeasure) hg n
  have hne n x : (SimpleFunc.eapprox g n).lintegral (p x).toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top (hfin x) (hle n x)
  simp_rw [lintegral_eq_iSup_eapprox_lintegral hg, ENNReal.toReal_iSup (fun n => hne n _)]
  refine lowerSemicontinuous_ciSup
    (fun x => ⟨(∫⁻ a, g a ∂(p x).toMeasure).toReal, ?_⟩)
    (fun n => Continuous.lowerSemicontinuous ?_)
  · rintro _ ⟨n, rfl⟩
    exact ENNReal.toReal_mono (hfin x) (hle n x)
  · let f := SimpleFunc.eapprox g n
    have h (x : X) :
        (f.lintegral (p x).toMeasure).toReal =
        ∑ b ∈ f.range, b.toReal * coordinates (p x) ⟨f ⁻¹' {b}, f.measurableSet_fiber b⟩ := by
      rw [SimpleFunc.lintegral, ENNReal.toReal_sum]
      · simp only [ENNReal.toReal_mul, coordinates, measureReal_def]
      · intro b hb
        obtain ⟨a, rfl⟩ := SimpleFunc.mem_range.mp hb
        exact ENNReal.mul_ne_top (SimpleFunc.eapprox_lt_top g n a).ne (measure_ne_top _ _)
    change Continuous fun x => (f.lintegral (p x).toMeasure).toReal
    simp_rw [h]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (hp _)

private theorem continuousDensity {α X : Type*} [MeasurableSpace α] [TopologicalSpace X]
    (μ : Measure α) [IsFiniteMeasure μ] (p : X → ProbabilityMeasure α)
    (hAC : ∀ x, (p x).toMeasure ≪ μ)
    (hp : ∀ s : Events α, Continuous fun x => coordinates (p x) s) :
    Continuous fun x => toWeakSpace ℝ (Lp ℝ 1 μ) (realDensity μ (p x)) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (Lp ℝ 1 μ)).flip
  intro L
  change Continuous fun x => L (realDensity μ (p x))
  have hL (M : Lp ℝ 1 μ →L[ℝ] ℝ) :
      LowerSemicontinuous fun x => M (realDensity μ (p x)) := by
    obtain ⟨ν, hν, hM⟩ := shiftedFunctional μ M
    have ha := Measure.absolutelyContinuous_of_le_smul hν
    have : IsFiniteMeasure (ENNReal.ofReal (2 * ‖M‖) • μ) :=
      μ.smul_finite ENNReal.ofReal_ne_top
    have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
    -- Exchange the two densities while both integrands are nonnegative.
    have swap (x : X) : (∫⁻ a, ν.rnDeriv μ a ∂(p x).toMeasure) =
        ∫⁻ a, (p x).toMeasure.rnDeriv μ a ∂ν := by
      rw [← lintegral_rnDeriv_mul (hAC x) (Measure.measurable_rnDeriv ν μ).aemeasurable,
        ← lintegral_rnDeriv_mul ha (Measure.measurable_rnDeriv (p x).toMeasure μ).aemeasurable]
      exact lintegral_congr fun _ => mul_comm _ _
    have fin (x : X) : (∫⁻ a, ν.rnDeriv μ a ∂(p x).toMeasure) ≠ ∞ := by
      rw [swap]
      refine ne_top_of_le_ne_top ?_ (lintegral_mono' hν le_rfl)
      rw [lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Measure.lintegral_rnDeriv_lt_top _ _).ne
    have he (x : X) : M (realDensity μ (p x)) =
        (∫⁻ a, ν.rnDeriv μ a ∂(p x).toMeasure).toReal - ‖M‖ := by
      have heq : ⇑(realDensity μ (p x)) =ᵐ[μ] fun a => ((p x).toMeasure.rnDeriv μ a).toReal :=
        Integrable.coeFn_toL1 _
      have h := hM (realDensity μ (p x))
      rw [integral_congr_ae heq, integral_congr_ae (ha.ae_eq heq),
        Measure.integral_toReal_rnDeriv (hAC x), measureReal_def, measure_univ, ENNReal.toReal_one,
        mul_one, integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
          (ha.ae_le (Measure.rnDeriv_lt_top (p x).toMeasure μ))] at h
      rw [swap, eq_sub_iff_add_eq]
      exact h
    simp_rw [he, sub_eq_add_neg]
    exact (lowerLIntegral p hp (Measure.measurable_rnDeriv ν μ) fin).add
      continuous_const.lowerSemicontinuous
  refine continuous_iff_lower_upperSemicontinuous.mpr ⟨hL L, ?_⟩
  simpa [Function.comp_def] using continuous_neg.comp_lowerSemicontinuous_antitone (hL (-L))
    (fun _ _ h => neg_le_neg h)

private def smallSets {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ι → ProbabilityMeasure α) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ i (s : Events α), μ s.1 ≤ δ → (p i).toMeasure s.1 ≤ ε

private theorem compactSmallSets {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ι → ProbabilityMeasure α) (hp : ∀ i, (p i).toMeasure ≪ μ)
    (hK : IsCompact (range (coordinates ∘ p))) : smallSets μ p := by
  classical
  by_contra! h
  unfold smallSets at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  have hb (n : ℕ) : ∃ (i : ι) (s : Events α),
      μ s.1 ≤ (2 : ℝ≥0∞)⁻¹ ^ n ∧ ε < (p i).toMeasure s.1 :=
    hbad _ (pos_iff_ne_zero.mpr (ENNReal.pow_ne_zero (by simp) n))
  choose i s hs hs' using hb
  have hεfin : ε ≠ ∞ := (lt_of_lt_of_le (hs' 0) le_top).ne
  let t (n : ℕ) : Set α := ⋃ k ≥ n, (s k).1
  have ht (n : ℕ) : MeasurableSet (t n) := MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => (s k).2
  have hta : Antitone t := fun n m hnm =>
    biUnion_mono (fun _ hi => hnm.trans hi) (fun _ _ => subset_rfl)
  have htn : μ (⋂ n, t n) = 0 := by
    have hsum : (∑' n, μ (s n).1) ≠ ∞ := ne_top_of_le_ne_top (b := ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n)
      (by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top)
      (ENNReal.tsum_le_tsum hs)
    have := measure_limsup_atTop_eq_zero (μ := μ) hsum
    rwa [limsup_eq_iInf_iSup_of_nat] at this
  -- A cluster point of the bad laws gives mass at least ε to every tail.
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hK.exists_mapClusterPt_of_frequently
    (l := atTop) (f := fun n => coordinates (p (i n)))
    (Frequently.of_forall fun n => ⟨i n, rfl⟩)
  have lb (n : ℕ) : ε.toReal ≤ (p j).toMeasure.real (t n) := by
    have hc : IsClosed {x : Events α → ℝ | ε.toReal ≤ x ⟨t n, ht n⟩} :=
      isClosed_le continuous_const (continuous_apply _)
    refine hc.mem_of_mapClusterPt hj ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have hsub : (s k).1 ⊆ t n := subset_iUnion₂_of_subset k hk subset_rfl
    exact ENNReal.toReal_mono (measure_ne_top (p (i k)).toMeasure (t n))
      ((hs' k).le.trans (measure_mono hsub))
  have hz : (p j).toMeasure (⋂ n, t n) = 0 := hp j htn
  have hlim : Tendsto (fun n => (p j).toMeasure (t n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hz] using tendsto_measure_iInter_atTop (μ := (p j).toMeasure)
      (fun n => (ht n).nullMeasurableSet) hta ⟨0, measure_ne_top _ _⟩
  have hpos := ENNReal.toReal_pos hε.ne' hεfin
  have hlim' : Tendsto (fun n => (p j).toMeasure.real (t n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, measureReal_def] using (ENNReal.tendsto_toReal (by simp)).comp hlim
  exact hpos.not_ge (ge_of_tendsto' hlim' lb)

private def acCoordinates {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Set (Events α → ℝ) := {x | ∃ p : ProbabilityMeasure α, p.toMeasure ≪ μ ∧ coordinates p = x}

private theorem coordinates_injective {α : Type*} [MeasurableSpace α] :
    Function.Injective (coordinates : ProbabilityMeasure α → Events α → ℝ) := by
  intro p q h
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (congr_fun h ⟨s, hs⟩)

private theorem closureCoordinates {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (p : ι → ProbabilityMeasure α) (hAC : ∀ i, (p i).toMeasure ≪ μ) (h : smallSets μ p) :
    closure (range (coordinates ∘ p)) ⊆ acCoordinates μ := by
  classical
  intro x hx
  have lift {C : Set (Events α → ℝ)} (hc : IsClosed C) (hc' : ∀ i, coordinates (p i) ∈ C) :
      x ∈ C := closure_minimal (range_subset_iff.mpr hc') hc hx
  have hnon (s : Events α) : 0 ≤ x s :=
    lift (isClosed_le continuous_const (continuous_apply s)) (fun _ => measureReal_nonneg)
  let v (s : Set α) : ℝ≥0∞ := if hs : MeasurableSet s then ENNReal.ofReal (x ⟨s, hs⟩) else 0
  have hv (s : Set α) (hs : MeasurableSet s) : v s = ENNReal.ofReal (x ⟨s, hs⟩) :=
    dif_pos hs
  have h0 : x ⟨∅, MeasurableSet.empty⟩ = 0 :=
    lift (isClosed_eq (continuous_apply _) continuous_const) (fun _ => by simp [coordinates])
  have h1 : x ⟨univ, MeasurableSet.univ⟩ = 1 :=
    lift (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ => by simp [coordinates, measureReal_def])
  have had (s t : Events α) (hd : Disjoint s.1 t.1) :
      x ⟨s.1 ∪ t.1, s.2.union t.2⟩ = x s + x t :=
    lift (isClosed_eq (continuous_apply _) ((continuous_apply s).add (continuous_apply t)))
      (fun _ => measureReal_union hd t.2)
  have hsmall : ∀ ε > 0, ∃ δ > 0, ∀ s, MeasurableSet s → μ s ≤ δ → v s ≤ ε := by
    intro ε hε
    by_cases hf : ε = ∞
    · exact ⟨1, one_pos, fun _ _ _ => hf ▸ le_top⟩
    obtain ⟨δ, hδ, hεδ⟩ := h ε hε
    refine ⟨δ, hδ, fun s hs hμ => ?_⟩
    have H : x ⟨s, hs⟩ ≤ ε.toReal :=
      lift (isClosed_le (continuous_apply _) continuous_const) fun i =>
        ENNReal.toReal_mono hf (hεδ i ⟨s, hs⟩ hμ)
    rw [hv s hs, ← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal H
  obtain ⟨ν, hν⟩ := measureOfSmallSets μ v
    (by rw [hv _ MeasurableSet.empty, h0, ENNReal.ofReal_zero])
    (fun {s t} hs ht hd => by
      rw [hv _ (hs.union ht), hv _ hs, hv _ ht, had ⟨s, hs⟩ ⟨t, ht⟩ hd,
        ENNReal.ofReal_add (hnon ⟨s, hs⟩) (hnon ⟨t, ht⟩)])
    (fun s hs => hv s hs ▸ ENNReal.ofReal_ne_top) hsmall
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [hν _ MeasurableSet.univ, hv _ MeasurableSet.univ, h1, ENNReal.ofReal_one]⟩
  refine ⟨⟨ν, hprob⟩, Measure.AbsolutelyContinuous.mk ?_, ?_⟩
  · intro s hs hz
    have hn : x ⟨s, hs⟩ = 0 :=
      lift (isClosed_eq (continuous_apply _) continuous_const) fun i => by
        change (p i).toMeasure.real s = 0
        rw [measureReal_def, hAC i hz, ENNReal.toReal_zero]
    change ν s = 0
    rw [hν s hs, hv s hs, hn, ENNReal.ofReal_zero]
  · funext s
    change (ν s.1).toReal = x s
    rw [hν _ s.2, hv _ s.2, ENNReal.toReal_ofReal (hnon s)]

private theorem compactClosureCoordinates {α ι : Type*} [MeasurableSpace α]
    (p : ι → ProbabilityMeasure α) : IsCompact (closure (range (coordinates ∘ p))) := by
  refine (isCompact_Icc (a := (0 : Events α → ℝ)) (b := 1)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_Icc)
  rintro _ ⟨i, rfl⟩
  exact ⟨fun _ => measureReal_nonneg, fun _ => measureReal_le_one⟩

-- Only the values of this extension at absolutely continuous laws need be continuous.
private theorem liftDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∃ d : (Events α → ℝ) → WeakSpace ℝ (Lp ℝ 1 μ), ContinuousOn d (acCoordinates μ) ∧
      ∀ p, d (coordinates p) = toWeakSpace ℝ (Lp ℝ 1 μ) (realDensity μ p) := by
  let d := Function.extend coordinates (fun p => toWeakSpace ℝ (Lp ℝ 1 μ) (realDensity μ p)) 0
  have hd (p) : d (coordinates p) = toWeakSpace ℝ (Lp ℝ 1 μ) (realDensity μ p) :=
    coordinates_injective.extend_apply _ _ p
  refine ⟨d, ?_, hd⟩
  rw [continuousOn_iff_continuous_domRestrict]
  choose p hp he using fun x : acCoordinates μ =>
    (show ∃ p : ProbabilityMeasure α, p.toMeasure ≪ μ ∧ coordinates p = x.1 from x.2)
  have H : Continuous fun x => toWeakSpace ℝ (Lp ℝ 1 μ) (realDensity μ (p x)) := by
    apply continuousDensity μ p hp
    intro s
    simp_rw [he]
    exact (continuous_apply s).comp continuous_subtype_val
  exact H.congr fun x => (hd (p x)).symm.trans (congrArg d (he x))

open S_mo_134432

private def trimProbability {α : Type*} {m m₀ : MeasurableSpace α} (hm : m ≤ m₀)
    (p : @ProbabilityMeasure α m₀) : @ProbabilityMeasure α m :=
  ⟨p.toMeasure.trim hm, ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩⟩

private def includeTrim {α : Type*} {m m₀ : MeasurableSpace α} (μ : @Measure α m₀)
    (hm : m ≤ m₀) : @Lp α ℝ m _ 1 (μ.trim hm) →L[ℝ] @Lp α ℝ m₀ _ 1 μ :=
  (lpMeas ℝ ℝ m 1 μ).subtypeL.comp
    (lpMeasToLpTrimLie ℝ ℝ 1 μ hm).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem likelihoodMeasurable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℕ m) (n : ℕ) (p : ProbabilityMeasure Ω) :
    Measurable[F n] (likelihood μ F n p) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private def globalDensity {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℕ m) (n : ℕ) (p : ProbabilityMeasure Ω) : Lp ℝ 1 μ :=
  Integrable.toL1 (likelihood μ F n p)
    (integrable_of_integrable_trim (F.le n) Measure.integrable_toReal_rnDeriv)

private theorem includeTrim_density {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℕ m) (n : ℕ) (p : ProbabilityMeasure Ω) :
    includeTrim μ (F.le n)
      (@realDensity Ω (F n) (μ.trim (F.le n)) (trimProbability (F.le n) p)) =
        globalDensity μ F n p := by
  let : MeasurableSpace Ω := F n
  exact lpMeasToLpTrimLie_symm_toLp (F.le n) _ (memLp_one_iff_integrable.mpr
    Measure.integrable_toReal_rnDeriv)

private theorem likelihood_norm_indicator {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (n : ℕ)
    (p : ProbabilityMeasure Ω) (hp : p.toMeasure.trim (F.le n) ≪ μ.trim (F.le n))
    (s : Set Ω) (hs : MeasurableSet[F n] s) :
    eLpNorm (s.indicator (likelihood μ F n p)) 1 μ = p.toMeasure s := by
  let ν := μ.trim (F.le n)
  let ρ := p.toMeasure.trim (F.le n)
  have hms := likelihoodMeasurable μ F n p
  rw [← eLpNorm_trim (F.le n) (hms.stronglyMeasurable.indicator hs),
    ← trim_measurableSet_eq (F.le n) hs]
  let : MeasurableSpace Ω := F n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, eLpNorm_one_eq_lintegral_enorm]
  change (∫⁻ x in s, ‖(ρ.rnDeriv ν x).toReal‖ₑ ∂ν) = ρ s
  calc
    _ = ∫⁻ x in s, ρ.rnDeriv ν x ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_ne_top ρ ν)] with x hx
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
    _ = _ := Measure.setLIntegral_rnDeriv' hp hs

private theorem uniformIntegrable_iff_smallSets {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (n : ℕ)
    (Q : Set (ProbabilityMeasure Ω))
    (hp : ∀ p : Q, p.1.toMeasure.trim (F.le n) ≪ μ.trim (F.le n)) :
    UniformIntegrable (fun p : Q => likelihood μ F n p.1) 1 μ ↔
      @smallSets Ω Q (F n) (μ.trim (F.le n)) (fun p : Q => trimProbability (F.le n) p.1) := by
  have hm (p : Q) : StronglyMeasurable (likelihood μ F n p.1) :=
    ((likelihoodMeasurable μ F n p.1).mono (F.le n) le_rfl).stronglyMeasurable
  have he (p : Q) : eLpNorm (likelihood μ F n p.1) 1 μ = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      likelihood_norm_indicator μ F n p.1 (hp p) univ MeasurableSet.univ
  constructor
  · intro hui ε hε
    by_cases hf : ε = ∞
    · exact ⟨1, one_pos, fun _ _ _ => hf ▸ le_top⟩
    obtain ⟨δ, hδ, hh⟩ := hui.unifIntegrable (ENNReal.toReal_pos hε.ne' hf)
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun p s hs => ?_⟩
    have hs' := hh p s.1 (F.le n s.1 s.2)
      (by simpa only [trim_measurableSet_eq (F.le n) s.2] using hs)
    rw [ENNReal.ofReal_toReal hf, likelihood_norm_indicator μ F n p.1 (hp p) s.1 s.2] at hs'
    simpa only [trimProbability, ProbabilityMeasure.toMeasure, trim_measurableSet_eq (F.le n) s.2]
      using hs'
  · intro hsmall
    apply uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun p => (hm p).aestronglyMeasurable)
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hsmall (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨C, hC⟩ := ENNReal.exists_nat_gt (r := δ⁻¹) (by simp [hδ.ne'])
    have hCp : 0 < C := by
      by_contra! h
      have : C = 0 := by omega
      simp [this] at hC
    refine ⟨(C : ℝ≥0), fun p => ?_⟩
    let s : Set Ω := {x | (C : ℝ≥0) ≤ ‖likelihood μ F n p.1 x‖₊}
    have hs : MeasurableSet[F n] s := by
      let : MeasurableSpace Ω := F n
      exact measurableSet_le measurable_const (@likelihoodMeasurable Ω m μ F n p.1).nnnorm
    have hmark := meas_ge_le_mul_pow_eLpNorm_enorm (p := (1 : ℝ≥0∞)) μ one_ne_zero
      ENNReal.one_ne_top (hm p).aestronglyMeasurable (ε := (C : ℝ≥0∞))
      (by exact_mod_cast (Nat.ne_of_gt hCp)) (by simp)
    have hmark' : μ s ≤ (C : ℝ≥0∞)⁻¹ := by
      simpa [s, he p, enorm_eq_nnnorm, ENNReal.coe_natCast] using hmark
    have hδ' : (C : ℝ≥0∞)⁻¹ ≤ δ := by
      simpa using ENNReal.inv_le_inv.mpr hC.le
    have hh := hbound p ⟨s, hs⟩
      (by rw [trim_measurableSet_eq (F.le n) hs]; exact hmark'.trans hδ')
    rw [likelihood_norm_indicator μ F n p.1 (hp p) s hs]
    simpa only [trimProbability, ProbabilityMeasure.toMeasure, trim_measurableSet_eq (F.le n) hs]
      using hh

private theorem levelCompact {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (Q : Set (ProbabilityMeasure Ω))
    (n : ℕ) (hp : ∀ p : Q, p.1.toMeasure.trim (F.le n) ≪ μ.trim (F.le n)) :
    (IsCompact (densities μ F Q n) ↔ IsClosed (densities μ F Q n) ∧
      UniformIntegrable (fun p : Q => likelihood μ F n p.1) 1 μ) ∧
      (IsCompact (densities μ F Q n) ↔ IsCompact (marginal F n '' Q)) := by
  classical
  let ν := μ.trim (F.le n)
  let p (q : Q) : @ProbabilityMeasure Ω (F n) := trimProbability (F.le n) q.1
  let K := range (@coordinates Ω (F n) ∘ p)
  let D := densities μ F Q n
  let coord := @coordinates Ω (F n)
  have hAC (q : Q) :
      @Measure.AbsolutelyContinuous Ω (F n) (@ProbabilityMeasure.toMeasure Ω (F n) (p q)) ν :=
    hp q
  have : @IsFiniteMeasure Ω (F n) ν := isFiniteMeasure_trim (F.le n)
  have hK : K = marginal F n '' Q := by
    have he (q : Q) : coord (p q) = marginal F n q.1 := by
      funext s
      exact congrArg ENNReal.toReal (trim_measurableSet_eq (μ := q.1.toMeasure) (F.le n) s.2)
    rw [Set.image_eq_range]
    exact congrArg Set.range (funext he)
  have hKa : K ⊆ @acCoordinates Ω (F n) ν := by
    rintro _ ⟨q, rfl⟩
    exact ⟨p q, hAC q, rfl⟩
  obtain ⟨g, hg, hgq⟩ := @liftDensity Ω (F n) ν _
  let d := WeakSpace.map (includeTrim μ (F.le n)) ∘ g
  have hd := (WeakSpace.map (includeTrim μ (F.le n))).continuous.comp_continuousOn hg
  have hed (q : Q) : d (coord (p q)) =
      toWeakSpace ℝ (Lp ℝ 1 μ) (globalDensity μ F n q.1) := by
    change WeakSpace.map (includeTrim μ (F.le n)) (g (coord (p q))) = _
    rw [hgq]
    exact congrArg (toWeakSpace ℝ (Lp ℝ 1 μ)) (includeTrim_density μ F n q.1)
  have hD : d '' K = D := by
    unfold D densities K
    rw [← Set.range_comp, Set.image_eq_range]
    exact congrArg Set.range (funext hed)
  let e (s : @Events Ω (F n)) : Lp ℝ 1 μ →L[ℝ] ℝ :=
    intAgainst ENNReal.one_ne_top (show μ.restrict s.1 ≤ (1 : ℝ≥0∞) • μ by simpa using Measure.restrict_le_self)
  let E (z : WeakSpace ℝ (Lp ℝ 1 μ)) (s : @Events Ω (F n)) := e s z
  have hE : Continuous E :=
    continuous_pi fun s => WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 μ)).flip (e s)
  have he (q : Q) : E (toWeakSpace ℝ (Lp ℝ 1 μ) (globalDensity μ F n q.1)) = coord (p q) := by
    funext s
    change e s (globalDensity μ F n q.1) =
      @Measure.real Ω (F n) (@ProbabilityMeasure.toMeasure Ω (F n) (p q)) s.1
    rw [show e s (globalDensity μ F n q.1) = ∫ x in s.1, globalDensity μ F n q.1 x ∂μ
      from intAgainst_apply _ _ _]
    have hh : ⇑(globalDensity μ F n q.1) =ᵐ[μ] likelihood μ F n q.1 :=
      Integrable.coeFn_toL1 _
    rw [integral_congr_ae (ae_restrict_of_ae hh),
      setIntegral_trim (F.le n) (likelihoodMeasurable μ F n q.1).stronglyMeasurable s.2]
    let : MeasurableSpace Ω := F n
    exact Measure.setIntegral_toReal_rnDeriv' (hAC q) s.2
  have hEK : E '' D = K := by
    rw [← hD, image_image]
    exact image_congr (by rintro _ ⟨q, rfl⟩; exact (congrArg E (hed q)).trans (he q)) |>.trans
      (image_id K)
  have hc : IsCompact D ↔ IsCompact K :=
    ⟨fun h => hEK ▸ h.image hE, fun h => hD ▸ h.image_of_continuousOn (hd.mono hKa)⟩
  refine ⟨?_, hK ▸ hc⟩
  rw [uniformIntegrable_iff_smallSets μ F n Q hp]
  change IsCompact D ↔ IsClosed D ∧ @smallSets Ω Q (F n) ν p
  refine ⟨fun h => ⟨h.isClosed, @compactSmallSets Ω Q (F n) ν p hAC (hc.mp h)⟩, ?_⟩
  rintro ⟨hclosed, hsmall⟩
  have hcl : ContinuousOn d (closure K) := hd.mono (@closureCoordinates Ω Q (F n) ν _ p hAC hsmall)
  have hecl : d '' closure K = D := by
    apply subset_antisymm
    · have H := hcl.image_closure
      rwa [hD, hclosed.closure_eq] at H
    · rw [← hD]
      exact image_mono subset_closure
  exact hecl ▸ (@compactClosureCoordinates Ω Q (F n) p).image_of_continuousOn hcl

private theorem observationCompact {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (Q : Set (ProbabilityMeasure Ω)) :
    @IsCompact _ (observationTopology F) Q ↔
      (∀ n : ℕ, IsCompact (marginal F n '' Q)) ∧ realizesLimits F Q := by
  classical
  let A (n : ℕ) := {s : Set Ω // MeasurableSet[F n] s} → ℝ
  let obs (p : ProbabilityMeasure Ω) : ∀ n, A n := fun n => marginal F n p
  let restrict (n : ℕ) (f : A (n + 1)) : A n :=
    fun s => f ⟨s.1, F.mono (Nat.le_succ n) s.1 s.2⟩
  have hr (n : ℕ) : Continuous (restrict n) :=
    continuous_pi fun _ => continuous_apply _
  have hobs (p : ProbabilityMeasure Ω) (n : ℕ) : restrict n (obs p (n + 1)) = obs p n := rfl
  let : TopologicalSpace (ProbabilityMeasure Ω) := observationTopology F
  change IsCompact Q ↔ _
  rw [(show IsInducing obs from ⟨rfl⟩).isCompact_iff, Pi.isCompact_iff]
  simp only [image_image]
  constructor
  · rintro ⟨hc, hk⟩
    refine ⟨hk, fun p hp => ?_⟩
    -- Past coordinates stabilize, so the diagonal belongs to the closed image.
    have ht : Tendsto (fun k => obs (p k).1) atTop (𝓝 fun n => obs (p n).1 n) := by
      refine tendsto_pi_nhds.mpr fun n => tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop n] with k hk'
      induction k, hk' using Nat.le_induction with
      | base => rfl
      | succ k h ih =>
        refine Eq.trans ?_ ih
        funext s
        exact congrFun (hp k) ⟨s.1, F.mono h s.1 s.2⟩
    obtain ⟨r, hr, he⟩ := hc.mem_of_tendsto ht (Eventually.of_forall fun k =>
      ⟨(p k).1, (p k).2, rfl⟩)
    exact ⟨r, hr, congrFun he⟩
  · rintro ⟨hk, hlim⟩
    refine ⟨isClosed_of_closure_subset ?_, hk⟩
    intro x hx
    have hx' (n : ℕ) : ∃ p : Q, obs p.1 n = x n := by
      have h : x n ∈ marginal F n '' Q := by
        apply closure_minimal (t := (fun y : ∀ i, A i => y n) ⁻¹' (marginal F n '' Q))
          _ ((hk n).isClosed.preimage (continuous_apply n)) hx
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨r, hr, rfl⟩
      obtain ⟨p, hp, he⟩ := h
      exact ⟨⟨p, hp⟩, he⟩
    choose p hp using hx'
    obtain ⟨r, hr, he⟩ := hlim p (fun n => by
      change obs (p (n + 1)).1 n = obs (p n).1 n
      rw [← hobs (p (n + 1)).1 n, hp, hp]
      exact closure_minimal (t := {y : ∀ i, A i | restrict n (y (n+1)) = y n})
        (by rintro _ ⟨q, _, rfl⟩; rfl)
        (isClosed_eq ((hr n).comp (continuous_apply _)) (continuous_apply _)) hx)
    exact ⟨r, hr, funext fun n => (he n).trans (hp n)⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_134432.main := by
  intro Ω m μ hμ F Q _hcard hAC
  have hn (n : ℕ) := OMA.levelCompact μ F Q n (fun p : Q => (hAC p.1 p.2 n).1)
  exact ⟨hn, (OMA.observationCompact F Q).trans
    (and_congr (forall_congr' fun n => (hn n).2.symm) Iff.rfl)⟩
