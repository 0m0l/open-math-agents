import OMAStatements.S_mo_425228

open OMA.S_mo_425228
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace OMA.P_mo_425228

noncomputable def jump (a t : ℝ≥0) : ℝ := if a ≤ t then 1 else 0

lemma jump_mem (a : ℝ≥0) :
    (∀ t, ContinuousWithinAt (jump a) (Ici t) t) ∧ BoundedVariationOn (jump a) univ := by
  constructor
  · intro t
    by_cases ha : a ≤ t
    · refine continuousWithinAt_const.congr_of_eventuallyEq_of_mem
        (f := fun _ : ℝ≥0 => (1 : ℝ)) ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin (s := Ici t) (a := t)] with y hy
      exact if_pos (ha.trans hy)
    · refine continuousWithinAt_const.congr_of_eventuallyEq_of_mem
        (f := fun _ : ℝ≥0 => (0 : ℝ)) ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge ha))] with y hy
      exact if_neg (not_le_of_gt hy)
  · have hm : Monotone (jump a) := by
      intro s t hst
      by_cases hs : a ≤ s
      · simp [jump, hs, hs.trans hst]
      · by_cases ht : a ≤ t <;> simp [jump, hs, ht]
    apply (hm.monotoneOn univ).boundedVariationOn (C := 1)
    intro t _
    by_cases ht : a ≤ t <;> simp [jump, ht]

lemma countable_discontinuities {x : ℝ≥0 → ℝ} (hx : BoundedVariationOn x univ) :
    Set.Countable {t | ¬ ContinuousAt x t} := by
  obtain ⟨p, q, hp, hq, heq⟩ :=
    hx.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hp' : Monotone p := fun _ _ h => hp (mem_univ _) (mem_univ _) h
  have hq' : Monotone q := fun _ _ h => hq (mem_univ _) (mem_univ _) h
  apply (hp'.countable_not_continuousAt.union hq'.countable_not_continuousAt).mono
  intro t ht
  by_contra h
  have hpc : ContinuousAt p t := by
    by_contra hpc
    exact h (Or.inl hpc)
  have hqc : ContinuousAt q t := by
    by_contra hqc
    exact h (Or.inr hqc)
  exact ht (heq ▸ hpc.sub hqc)

lemma common_continuity (e : ℕ → ℝ≥0 → ℝ) (he : ∀ i, BoundedVariationOn (e i) univ) :
    ∃ a : ℝ≥0, 0 < a ∧ ∀ i, ContinuousAt (e i) a := by
  classical
  let expNN (r : ℝ) : ℝ≥0 := ⟨Real.exp r, (Real.exp_pos r).le⟩
  have hinj : Function.Injective expNN := fun _ _ h =>
    Real.exp_injective (congrArg Subtype.val h)
  let : Uncountable ℝ≥0 := hinj.uncountable
  let bad : Set ℝ≥0 := {0} ∪ ⋃ i : ℕ, {t | ¬ ContinuousAt (e i) t}
  have hbad : bad.Countable :=
    (Set.countable_singleton 0).union (Set.countable_iUnion fun i => countable_discontinuities (he i))
  have hproper : bad ≠ univ := fun h => Set.not_countable_univ (h ▸ hbad)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ bad := by
    by_contra! h
    exact hproper (eq_univ_of_forall h)
  refine ⟨a, bot_lt_iff_ne_bot.mpr ?_, fun i => ?_⟩
  · intro h
    exact ha (Or.inl (mem_singleton_iff.mpr h))
  · by_contra h
    exact ha (Or.inr (mem_iUnion.mpr ⟨i, h⟩))

/-- A continuous path cannot approximate a unit jump in the Hardy norm. -/
lemma jump_error_ge_one {a : ℝ≥0} (ha : 0 < a) {g : ℝ≥0 → ℝ}
    (hg : ContinuousAt g a) : 1 ≤ totalVariation (fun t => jump a t - g t) := by
  let : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
  have hlim : Tendsto (fun t => edist (1 - g a) (0 - g t)) (𝓝[<] a) (𝓝 1) := by
    have hg' : Tendsto g (𝓝[<] a) (𝓝 (g a)) := hg.mono_left nhdsWithin_le_nhds
    have hval : edist (1 - g a) (0 - g a) = 1 := by
      rw [edist_dist, Real.dist_eq, show 1 - g a - (0 - g a) = 1 by ring]
      simp
    rw [← hval]
    exact Tendsto.edist tendsto_const_nhds (tendsto_const_nhds.sub hg')
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Iio a) (a := a)] with t ht
  have he := eVariationOn.edist_le (fun y => jump a y - g y)
    (mem_univ a) (mem_univ t)
  calc
    edist (1 - g a) (0 - g t) ≤ eVariationOn (fun y => jump a y - g y) univ := by
      simpa [jump, not_le_of_gt (show t < a from ht)] using he
    _ ≤ totalVariation (fun y => jump a y - g y) := by
      unfold totalVariation
      exact le_add_self

noncomputable def oneMeasure : Measure PUnit := Measure.dirac PUnit.unit

lemma one_prob : IsProbabilityMeasure oneMeasure := by
  unfold oneMeasure
  infer_instance

def oneFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace PUnit) := ⊤

lemma local_zero {M : Process PUnit} (h : LocalMartingale oneFiltration oneMeasure M)
    (hzero : ∀ᵐ ω ∂oneMeasure, M 0 ω = 0) (t : ℝ≥0) : M t PUnit.unit = 0 := by
  obtain ⟨τ, hτ, hstop⟩ := h.2.2
  have hreach : ∀ u : ℝ≥0, ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ τ n PUnit.unit := by
    have hh : Monotone (fun n => τ n PUnit.unit) ∧
        ∀ u : ℝ≥0, ∀ᶠ n in atTop, (u : WithTop ℝ≥0) ≤ τ n PUnit.unit := by
      simpa [oneMeasure, ae_dirac_eq] using hτ
    exact hh.2
  obtain ⟨n, hn⟩ := (hreach t).exists
  have := one_prob
  have ht0 : (0 : ℝ≥0) ≤ t := bot_le
  have h0n : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n PUnit.unit :=
    (WithTop.coe_le_coe.mpr ht0).trans hn
  have hmean := (hstop n).2.setIntegral_eq ht0 (s := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hmean
  have hval : stoppedProcess M (τ n) 0 PUnit.unit = stoppedProcess M (τ n) t PUnit.unit := by
    simpa [oneMeasure, integral_dirac] using hmean
  rw [stoppedProcess_eq_of_le h0n, stoppedProcess_eq_of_le hn] at hval
  exact hval.symm.trans (by simpa [oneMeasure, ae_dirac_eq] using hzero)

lemma totalVariation_le_hardyNorm (X : Process PUnit) :
    totalVariation (fun t => X t PUnit.unit) ≤ hardyNorm 1 oneFiltration oneMeasure X := by
  unfold hardyNorm
  refine le_iInf fun d => ?_
  have hX : ∀ t, X t PUnit.unit = d.M t PUnit.unit + d.A t PUnit.unit := by
    simpa [oneMeasure, ae_dirac_eq] using d.decomposition
  have heq : (fun t => d.A t PUnit.unit) = fun t => X t PUnit.unit := by
    funext t
    simpa [local_zero d.localM d.initial t] using (hX t).symm
  simp only [oneMeasure, div_one, ENNReal.rpow_one, lintegral_dirac, heq]
  exact le_add_self

lemma purePath_norm_le (x : ℝ≥0 → ℝ) (hx : BoundedVariationOn x univ) :
    hardyNorm 1 oneFiltration oneMeasure (fun t _ => x t) ≤ totalVariation x := by
  let d : Decomposition oneFiltration oneMeasure (fun t _ => x t) :=
    { M := fun _ _ => 0
      A := fun t _ => x t
      q := fun _ _ => 0
      localM := by
        refine ⟨fun _ => measurable_const, Eventually.of_forall (fun _ => ?_), ?_⟩
        · exact ⟨fun _ => continuousWithinAt_const, fun _ _ => ⟨0, tendsto_const_nhds⟩⟩
        · refine ⟨fun _ _ => ⊤, Eventually.of_forall (fun _ => ?_), ?_⟩
          · exact ⟨monotone_const, fun _ => Eventually.of_forall (fun _ => le_top)⟩
          · intro n
            exact ⟨fun _ => by simp, by
              rw [stoppedProcess_const]
              exact martingale_zero ℝ oneFiltration oneMeasure⟩
      initial := Eventually.of_forall (fun _ => rfl)
      adaptedA := fun _ => measurable_const
      variationA := Eventually.of_forall (fun _ => hx.locallyBoundedVariationOn)
      decomposition := Eventually.of_forall (fun _ _ => (zero_add _).symm)
      quadraticVariation := by
        intro k ε hε
        simp [sumSquaredIncrements, hε.not_ge] }
  unfold hardyNorm
  refine iInf_le_of_le d ?_
  simp [d, oneMeasure]

lemma one_path_bv (X : HardyProcess 1 oneFiltration oneMeasure) :
    BoundedVariationOn (fun t => X.val t PUnit.unit) univ := by
  intro htop
  apply X.property.2.2
  apply top_unique
  have hi := totalVariation_le_hardyNorm X.val
  have hv : eVariationOn (fun t => X.val t PUnit.unit) univ = ∞ := htop
  simpa [totalVariation, hv] using hi

noncomputable def jumpProcess (a : ℝ≥0) : HardyProcess 1 oneFiltration oneMeasure :=
  ⟨fun t _ => jump a t, fun _ => measurable_const,
    Eventually.of_forall (fun _ => ⟨(jump_mem a).1, fun t _ =>
      ⟨_, (jump_mem a).2.tendsto_leftLim t⟩⟩),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, (jump_mem a).2⟩)
      (purePath_norm_le (jump a) (jump_mem a).2)⟩

lemma no_spanning_sequence (e : ℕ → HardyProcess 1 oneFiltration oneMeasure)
    (hexp : ∀ X : HardyProcess 1 oneFiltration oneMeasure, ∃ c : ℕ → ℝ,
      Tendsto (fun n : ℕ => hardyNorm 1 oneFiltration oneMeasure
        (fun t ω => X.val t ω - ∑ i ∈ Finset.range n, c i * (e i).val t ω))
        atTop (𝓝 0)) : False := by
  let paths (i : ℕ) (t : ℝ≥0) := (e i).val t PUnit.unit
  obtain ⟨a, ha, hcont⟩ := common_continuity paths (fun i => one_path_bv (e i))
  obtain ⟨c, hc⟩ := hexp (jumpProcess a)
  let residual (n : ℕ) : Process PUnit :=
    fun t ω => jump a t - ∑ i ∈ Finset.range n, c i * (e i).val t ω
  have hsum (n : ℕ) : ContinuousAt (fun t => ∑ i ∈ Finset.range n, c i * paths i t) a := by
    induction n with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) a)
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuousAt_const.mul (hcont n))
  let err (n : ℕ) := hardyNorm 1 oneFiltration oneMeasure (residual n)
  change Tendsto err atTop (𝓝 0) at hc
  have hle (n : ℕ) : (1 : ℝ≥0∞) ≤ err n := by
    have htv : 1 ≤ totalVariation (fun t => residual n t PUnit.unit) :=
      jump_error_ge_one ha (hsum n)
    exact htv.trans (totalVariation_le_hardyNorm (residual n))
  have hzero : (1 : ℝ≥0∞) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hc hle
  exact (not_le_of_gt zero_lt_one) hzero

end OMA.P_mo_425228

open OMA.P_mo_425228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425228.main) := by
  intro h
  obtain ⟨_, e, he⟩ := h 1 (by norm_num) PUnit inferInstance oneFiltration oneMeasure one_prob
  apply no_spanning_sequence e
  intro X
  obtain ⟨c, hc, _⟩ := he X
  exact ⟨c, hc.2⟩
