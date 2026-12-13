import OMAStatements.S_mo_158262

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_158262

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem shift_add (t u : ℝ) (ω : Path G) :
    shift t (shift u ω) = shift (t + u) ω := by
  apply Subtype.ext
  ext s
  change (ω.val ((s + t) + u) * (ω.val u)⁻¹) * (ω.val (t + u) * (ω.val u)⁻¹)⁻¹ =
    ω.val (s + (t + u)) * (ω.val (t + u))⁻¹
  rw [add_assoc]
  group

private theorem visits_shift (A : Set (Path G)) (u : ℝ) (hu : 0 ≤ u) :
    shift u ⁻¹' visits A = visits A := by
  ext ω
  change (∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ shift t (shift u ω) ∈ A) ↔
    (∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ shift t ω ∈ A)
  constructor
  · intro h n
    obtain ⟨t, ht, hm⟩ := h n
    exact ⟨t + u, by linarith, shift_add t u ω ▸ hm⟩
  · intro h n
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) + u)
    obtain ⟨v, hv, hA⟩ := h m
    refine ⟨v - u, by linarith, ?_⟩
    rwa [shift_add, sub_add_cancel]

omit [IsTopologicalGroup G] in
private theorem eval_cont (s : ℝ) : Continuous (fun ω : Path G => ω.val s) :=
  (continuous_eval_const s).comp continuous_subtype_val

private theorem shift_eval_cont (s : ℝ) (ω : Path G) :
    Continuous (fun t : ℝ => (shift t ω).val s) :=
  (ω.val.continuous.comp (continuous_const.add continuous_id)).mul ω.val.continuous.inv

/-- Each open target with positive mass is visited arbitrarily late almost surely. -/
private theorem visits_open_full {μ : Measure (Path G)} [IsProbabilityMeasure μ]
    (he : ErgodicShifts μ) {f : Path G → ℝ} (hf : Continuous f)
    (ht : ∀ ω, Continuous (fun t : ℝ => f (shift t ω))) {U : Set ℝ} (hU : IsOpen U)
    (hpos : 0 < μ (f ⁻¹' U)) :
    MeasurableSet (visits (f ⁻¹' U)) ∧ μ (visits (f ⁻¹' U))ᶜ = 0 := by
  let E (n : ℕ) := ⋃ (q : ℚ) (_ : (n : ℝ) < (q : ℝ)), shift (q : ℝ) ⁻¹' (f ⁻¹' U)
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
    have hq' : 0 ≤ (q : ℝ) := (Nat.cast_nonneg n).trans hq.le
    exact (hf.measurable hU.measurableSet).preimage (he.preserving q hq').measurable
  have hEanti : Antitone E := by
    intro n m hnm x hx
    simp only [E, mem_iUnion] at hx ⊢
    obtain ⟨q, hmq, hqx⟩ := hx
    exact ⟨q, lt_of_le_of_lt (by exact_mod_cast hnm) hmq, hqx⟩
  have hE : visits (f ⁻¹' U) = ⋂ n, E n := by
    ext ω
    simp only [mem_iInter, E, mem_iUnion]
    change (∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ f (shift t ω) ∈ U) ↔ _
    constructor
    · intro h n
      obtain ⟨t, hnt, hm⟩ := h (n + 1)
      have hp : t ∈ Ioi (n : ℝ) ∩ (fun v : ℝ => f (shift v ω)) ⁻¹' U := by
        refine ⟨?_, hm⟩
        simp only [mem_Ioi]
        push_cast at hnt
        linarith
      obtain ⟨q, hq⟩ :=
        (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
          (isOpen_Ioi.inter (hU.preimage (ht ω))) ⟨t, hp⟩
      exact ⟨q, hq.1, hq.2⟩
    · intro h n
      obtain ⟨q, hq, hmem⟩ := h n
      exact ⟨q, hq.le, hmem⟩
  have hVm : MeasurableSet (visits (f ⁻¹' U)) := hE ▸ MeasurableSet.iInter hEm
  refine ⟨hVm, (he.trivial _ hVm (visits_shift _)).resolve_left ?_⟩
  have hbound (n : ℕ) : μ (f ⁻¹' U) ≤ μ (E n) := by
    let q : ℚ := (n : ℚ) + 1
    have hq : (n : ℝ) < (q : ℝ) := by simp [q]
    have hp : μ (shift (q : ℝ) ⁻¹' (f ⁻¹' U)) = μ (f ⁻¹' U) :=
      (he.preserving q ((Nat.cast_nonneg n).trans hq.le)).measure_preimage
        (hf.measurable hU.measurableSet).nullMeasurableSet
    rw [← hp]
    apply measure_mono
    intro ω hm
    simp only [E, mem_iUnion]
    exact ⟨q, hq, hm⟩
  have hmeasure : μ (⋂ n, E n) = ⨅ n, μ (E n) := by
    exact hEanti.measure_iInter (fun n => (hEm n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
  rw [hE, hmeasure]
  exact ne_of_gt (hpos.trans_le (le_iInf hbound))

private theorem whole_space_recurrence {μ : Measure (Path G)} [IsProbabilityMeasure μ]
    (he : ErgodicShifts μ) {f : Path G → ℝ} (hf : Continuous f)
    (ht : ∀ ω, Continuous (fun t : ℝ => f (shift t ω))) {a : ℝ}
    (hlo : 0 < μ (f ⁻¹' Iio a)) (hhi : 0 < μ (f ⁻¹' Ioi a)) (hzero : μ (f ⁻¹' {a}) = 0) :
    HasAll μ := by
  let L := visits (f ⁻¹' Iio a)
  let H := visits (f ⁻¹' Ioi a)
  obtain ⟨hLm, hLn⟩ := visits_open_full he hf ht isOpen_Iio hlo
  obtain ⟨hHm, hHn⟩ := visits_open_full he hf ht isOpen_Ioi hhi
  let A := (f ⁻¹' {a}) ∪ (L ∩ H)ᶜ
  have hn : μ (L ∩ H)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hLn hHn
  refine ⟨A, (hf.measurable (measurableSet_singleton a)).union (hLm.inter hHm).compl,
    measure_union_null hzero hn, eq_univ_iff_forall.mpr ?_⟩
  intro ω n
  by_cases hgood : ω ∈ L ∩ H
  · obtain ⟨s, hns, hs⟩ := hgood.1 n
    obtain ⟨m, hsm⟩ := exists_nat_ge s
    obtain ⟨t, hmt, ht'⟩ := hgood.2 m
    have hst : s ≤ t := hsm.trans hmt
    have ha : a ∈ Icc (f (shift s ω)) (f (shift t ω)) :=
      ⟨le_of_lt hs, le_of_lt ht'⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hst (ht ω).continuousOn ha
    exact ⟨v, hns.trans hv.1, Or.inl (mem_singleton_iff.mpr hv')⟩
  · refine ⟨n, le_rfl, Or.inr ?_⟩
    intro hshift
    apply hgood
    have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hl : ω ∈ shift (n : ℝ) ⁻¹' visits (f ⁻¹' Iio a) := hshift.1
    have hh : ω ∈ shift (n : ℝ) ⁻¹' visits (f ⁻¹' Ioi a) := hshift.2
    rw [visits_shift _ _ hn'] at hl hh
    exact ⟨hl, hh⟩

private theorem mass_one_of_compl_null {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B : Set X}
    (hB : MeasurableSet B) (h0 : μ Bᶜ = 0) : μ B = 1 := by
  simpa [h0] using (measure_add_measure_compl (μ := μ) hB)

/-- A non-Dirac law has two support paths distinguished by one time evaluation. -/
private theorem recurrence_of_non_dirac {G : Type*} [MetricSpace G] [SecondCountableTopology G]
    [Group G] [IsTopologicalGroup G] {μ : Measure (Path G)} [IsProbabilityMeasure μ]
    (he : ErgodicShifts μ) (hμ : ∀ ω, μ {ω} ≠ 1) : HasAll μ := by
  have hs0 : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  have hsup : μ.support.Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at hs0
  obtain ⟨x, hx⟩ := hsup
  have hex : ∃ y ∈ μ.support, y ≠ x := by
    by_contra! hh
    have hsub : ({x}ᶜ : Set (Path G)) ⊆ μ.supportᶜ := by
      intro y hy hys
      exact hy (mem_singleton_iff.mpr (hh y hys))
    exact hμ x (mass_one_of_compl_null (measurableSet_singleton x) (measure_mono_null hsub hs0))
  obtain ⟨y, hy, hyx⟩ := hex
  have hdiff : ∃ s : ℝ, y.val s ≠ x.val s := by
    by_contra! hsame
    exact hyx (Subtype.ext (ContinuousMap.ext hsame))
  obtain ⟨s, hs⟩ := hdiff
  let f (ω : Path G) := dist (ω.val s) (x.val s)
  have hf : Continuous f := (eval_cont s).dist continuous_const
  have hft (ω : Path G) : Continuous (fun t : ℝ => f (shift t ω)) :=
    (shift_eval_cont s ω).dist continuous_const
  have hfx : f x = 0 := dist_self _
  have hfy : 0 < f y := dist_pos.mpr hs
  let bad : Set ℝ := {a | 0 < μ (f ⁻¹' {a})}
  have hbad : bad.Countable := Measure.countable_meas_level_set_pos (μ := μ) hf.measurable
  have hI : ¬ (Ioo 0 (f y)).Countable := by
    intro h
    have hv : volume (Ioo 0 (f y)) = 0 := h.measure_zero _
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hv
    exact (not_le_of_gt hfy) hv
  obtain ⟨a, ha, ha0⟩ := not_subset.mp (fun hsub => hI (hbad.mono hsub))
  have ha0' : μ (f ⁻¹' {a}) = 0 := le_antisymm (not_lt.mp ha0) bot_le
  have hxU : x ∈ f ⁻¹' Iio a := by
    change f x < a
    simpa [hfx] using ha.1
  have hyU : y ∈ f ⁻¹' Ioi a := ha.2
  have hlo := (μ.mem_support_iff_forall x).mp hx _ ((isOpen_Iio.preimage hf).mem_nhds hxU)
  have hhi := (μ.mem_support_iff_forall y).mp hy _ ((isOpen_Ioi.preimage hf).mem_nhds hyU)
  exact whole_space_recurrence he hf hft hlo hhi ha0'

private theorem no_positive_of_mass_one [T1Space G] {μ : Measure (Path G)} [IsProbabilityMeasure μ]
    (he : ErgodicShifts μ) {x : Path G} (hx : μ {x} = 1) : ¬ HasPositive μ := by
  have hxc : μ ({x}ᶜ) = 0 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top μ _), measure_univ, hx, tsub_self]
  have hfix (t : ℝ) (ht : 0 ≤ t) : shift t x = x := by
    by_contra hne
    have hin : shift t ⁻¹' {x} ⊆ {x}ᶜ := by
      intro y hy hyx
      have h : y = x := mem_singleton_iff.mp hyx
      subst y
      exact hne (mem_singleton_iff.mp hy)
    have hz := measure_mono_null hin hxc
    rw [(he.preserving t ht).measure_preimage (measurableSet_singleton x).nullMeasurableSet, hx] at hz
    exact one_ne_zero hz
  rintro ⟨A, -, hA, hpos⟩
  apply hpos
  apply measure_mono_null _ hxc
  intro y hy hyx
  have h : y = x := mem_singleton_iff.mp hyx
  subst y
  obtain ⟨t, ht, htA⟩ := hy 0
  have hxA : x ∈ A := by rwa [hfix t (by simpa using ht)] at htA
  have hle : μ {x} ≤ μ A := measure_mono (singleton_subset_iff.mpr hxA)
  simp [hx, hA] at hle

private theorem all_to_full {μ : Measure (Path G)} (h : HasAll μ) : HasFull μ := by
  obtain ⟨A, hm, hz, hA⟩ := h
  exact ⟨A, hm, hz, by simp [hA]⟩

private theorem full_to_positive {μ : Measure (Path G)} [IsProbabilityMeasure μ]
    (h : HasFull μ) : HasPositive μ := by
  obtain ⟨A, hm, hz, hA⟩ := h
  refine ⟨A, hm, hz, fun h0 => ?_⟩
  have hall := measure_union_null h0 hA
  simp at hall

end OMA.S_mo_158262

open OMA.S_mo_158262 in
theorem OMA.solution : type_of% @OMA.S_mo_158262.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _ μ _ he
    have hnecess : HasPositive μ → ∀ ω, μ {ω} ≠ 1 :=
      fun h ω hω => no_positive_of_mass_one he hω h
    have hsuff : (∀ ω, μ {ω} ≠ 1) → HasAll μ := recurrence_of_non_dirac he
    exact ⟨⟨hnecess, fun h => full_to_positive (all_to_full (hsuff h))⟩,
      ⟨fun h => hnecess (full_to_positive h), fun h => all_to_full (hsuff h)⟩,
      ⟨fun h => hnecess (full_to_positive (all_to_full h)), hsuff⟩⟩
  · intro μ _ he hB
    apply recurrence_of_non_dirac he
    intro ω hω
    let f (η : Path (Multiplicative ℝ)) : ℝ := Multiplicative.toAdd (η.val 1)
    have hlaw : Measure.map f μ = gaussianReal 0 1 := by
      simpa [f] using (hB.hasLaw_eval 1).map_eq
    have hf' : Continuous f := eval_cont (G := Multiplicative ℝ) 1
    have hf : Measurable f := hf'.measurable
    have hzero : μ (f ⁻¹' {f ω}) = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      rw [← Measure.map_apply hf (measurableSet_singleton (f ω)), hlaw, measure_singleton]
    have hle : μ {ω} ≤ μ (f ⁻¹' {f ω}) := measure_mono (singleton_subset_iff.mpr rfl)
    simp [hω, hzero] at hle
