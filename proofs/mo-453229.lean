/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Aryan-Poonacha (upstream commit 7790036d060aac60accbcf113c0fabc9f2dcf82d).
Proof from @bufoproover (PR #196544, commit 70368a6db1fb17afa28717322311a86cb9c3cdcb).
Source: https://github.com/bufoproover/open-math-agents/blob/70368a6db1fb17afa28717322311a86cb9c3cdcb/proofs/mo-453229.lean
Changes: added source attribution, normalized line endings, and addressed a Lean warning.
-/

import OMAStatements.S_mo_453229

open Set MeasureTheory
open scoped ENNReal

namespace OMA.Projection

abbrev Index := (Ordinal.omega 1 : Ordinal.{0}).ToType
abbrev Y := ℕ → ℕ

lemma initialCountable (i : Index) : (Iio i).Countable := by
  change Countable ↑(Iio i)
  rw [← Cardinal.mk_le_aleph0_iff, ← Cardinal.lt_aleph_one_iff]
  change Cardinal.mk { j : Index // j < i } < _
  rw [← Ordinal.card_typein, ← Ordinal.card_omega]
  exact (Ordinal.isInitial_omega 1).card_lt_card.mpr (Ordinal.typein_lt_self i)

lemma indexUncountable : ¬ Countable Index := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Ordinal.card_omega]
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one

def rises (f g : Y) : Prop := ∃ k : ℕ, ∀ n ≥ k, f n < g n

lemma dominates {ι : Type*} [Countable ι] (f : ι → Y) :
    ∃ g : Y, ∀ i, rises (f i) g := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let a (k n : ℕ) := if h : ∃ i, e i = k then f (Classical.choose h) n else 0
  refine ⟨fun n => (Finset.range (n + 1)).sup (fun k => a k n) + 1, fun i => ⟨e i, ?_⟩⟩
  intro n hn
  have hh : ∃ j, e j = e i := ⟨i, rfl⟩
  have ha : a (e i) n = f i n := by
    simp only [a, dif_pos hh, he (Classical.choose_spec hh)]
  rw [← ha]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun k => a k n) (Finset.mem_range.mpr (by omega)))

noncomputable def chainStep (i : Index) (g : ∀ j : Index, j < i → Y) : Y := by
  letI : Countable ↑(Iio i) := initialCountable i
  exact Classical.choose (dominates (fun j : Iio i => g j.1 j.2))

noncomputable def chain : Index → Y :=
  (wellFounded_lt (α := Index)).fix chainStep

lemma chain_rises {i j : Index} (h : i < j) : rises (chain i) (chain j) := by
  unfold chain
  rw [WellFounded.fix_eq (hwf := wellFounded_lt) (F := chainStep) (x := j)]
  let hcount : Countable ↑(Iio j) := initialCountable j
  exact Classical.choose_spec (dominates (fun k : Iio j => (wellFounded_lt (α := Index)).fix chainStep k)) ⟨i, h⟩

lemma rises_irrefl (f : Y) : ¬ rises f f := by
  rintro ⟨k, hk⟩
  exact (lt_irrefl (f k)) (hk k le_rfl)

lemma rises_asymm {f g : Y} (h : rises f g) : ¬ rises g f := by
  obtain ⟨k, hk⟩ := h
  rintro ⟨l, hl⟩
  exact (not_lt_of_gt (hk (max k l) (le_max_left ..))) (hl (max k l) (le_max_right ..))

lemma chain_rises_iff {i j : Index} : rises (chain i) (chain j) ↔ i < j := by
  refine ⟨fun h => ?_, chain_rises⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact (rises_irrefl _ h).elim
  · exact (rises_asymm (chain_rises hji) h).elim

lemma chain_injective : Function.Injective chain := by
  intro i j h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hr := chain_rises hlt
    rw [h] at hr
    exact rises_irrefl _ hr
  · have hr := chain_rises hgt
    rw [h] at hr
    exact rises_irrefl _ hr

abbrev yBorel : MeasurableSpace Y := borel _

lemma measurable_rises :
    @MeasurableSet (Y × Y)
      (@Prod.instMeasurableSpace Y Y yBorel yBorel)
      { p | rises p.1 p.2 } := by
  let m : MeasurableSpace Y := yBorel
  let b : BorelSpace Y := ⟨rfl⟩
  have h (n : ℕ) : Measurable fun z : Y => z n := (continuous_apply n).measurable
  have heq : {p : Y × Y | rises p.1 p.2} =
      ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, {p | p.1 n < p.2 n} := by
    ext p
    simp [rises]
  rw [heq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ : k ≤ n =>
    measurableSet_lt ((h n).comp measurable_fst) ((h n).comp measurable_snd)

lemma envelope_null {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {S E : Set Z} (hE : MeasurableSet E) (hzero : μ (S ∩ E) = 0) :
    μ.restrict (toMeasurable μ S) E = 0 := by
  rw [Measure.restrict_apply hE, inter_comm E, Measure.measure_toMeasurable_inter hE (measure_ne_top μ S), hzero]

lemma order_null {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (S : Set Z) (R : Set (Z × Z)) (hR : MeasurableSet R)
    (hlow : ∀ x ∈ S, μ (S ∩ (fun y => (y, x)) ⁻¹' R) = 0)
    (hhigh : ∀ x ∈ S, μ (S ∩ (fun y => (x, y)) ⁻¹' Rᶜ) = 0) : μ S = 0 := by
  let ν := μ.restrict (toMeasurable μ S)
  have h_transfer {E : Set Z} (hE : MeasurableSet E) (h : S ⊆ E) : ∀ᵐ x ∂ν, x ∈ E := by
    rw [ae_iff]
    change ν Eᶜ = 0
    apply envelope_null μ hE.compl
    have hempty : S ∩ Eᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun x hx => hx.2 (h hx.1)
    simp [hempty]
  have h1 : ∀ᵐ x ∂ν, ν ((fun y => (x, y)) ⁻¹' Rᶜ) = 0 := by
    apply h_transfer
    · exact measurable_measure_prodMk_left hR.compl (measurableSet_singleton 0)
    · intro x hx
      exact envelope_null μ (hR.compl.preimage (measurable_const.prodMk measurable_id)) (hhigh x hx)
  have h2 : ∀ᵐ x ∂ν, ν ((fun y => (y, x)) ⁻¹' R) = 0 := by
    apply h_transfer
    · exact measurable_measure_prodMk_right hR (measurableSet_singleton 0)
    · intro x hx
      exact envelope_null μ (hR.preimage (measurable_id.prodMk measurable_const)) (hlow x hx)
  have hz1 : (ν.prod ν) Rᶜ = 0 := (Measure.measure_prod_null hR.compl).2 h1
  have hz2 : (ν.prod ν) R = 0 := by
    rw [Measure.prod_apply_symm hR]
    exact lintegral_eq_zero_of_ae_eq_zero h2
  have htot : (ν.prod ν) univ = 0 := by
    rw [← union_compl_self R, measure_union_null hz2 hz1]
  rw [← univ_prod_univ, Measure.prod_prod, mul_eq_zero, or_self, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, measure_toMeasurable] at htot
  exact htot

lemma chain_null (μ : @Measure Y yBorel) (hμ : IsFiniteMeasure μ)
    (hzero : ∀ y, μ {y} = 0) : μ (range chain) = 0 := by
  let m : MeasurableSpace Y := yBorel
  apply order_null μ (range chain) {p : Y × Y | rises p.1 p.2} measurable_rises
  · rintro _ ⟨i, rfl⟩
    apply (measure_null_iff_singleton ?_).mpr (fun y _ => hzero y)
    apply ((initialCountable i).image chain).mono
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, chain_rises_iff.mp hj, rfl⟩
  · rintro _ ⟨i, rfl⟩
    apply (measure_null_iff_singleton ?_).mpr (fun y _ => hzero y)
    apply (((initialCountable i).insert i).image chain).mono
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    have hj' : ¬ rises (chain i) (chain j) := hj
    rcases lt_or_eq_of_le (le_of_not_gt (mt chain_rises_iff.mpr hj')) with h | h
    · exact ⟨j, Or.inr h, rfl⟩
    · exact ⟨j, Or.inl h, rfl⟩

lemma atoms_countable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Z) [IsFiniteMeasure μ] : {y : Z | μ {y} ≠ 0}.Countable := by
  classical
  apply Summable.countable_support_ennreal (f := fun y => μ {y})
  apply ne_top_of_le_ne_top (measure_ne_top μ univ)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← measure_biUnion_finset (μ := μ) (f := fun y : Z => {y})
    (fun _ _ _ _ hij => disjoint_singleton.mpr hij) (fun y _ => measurableSet_singleton y)]
  exact measure_mono (subset_univ _)

lemma graph_nullMeasurable {X Z J : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Z]
    {f : J → Z} (hf : Function.Injective f) (g : J → X)
    (hnull : ∀ ν : Measure Z, IsFiniteMeasure ν → (∀ y, ν {y} = 0) → ν (range f) = 0)
    (μ : Measure (X × Z)) [IsFiniteMeasure μ] :
    NullMeasurableSet (range fun i => (g i, f i)) μ := by
  let ν := μ.map (Prod.snd : X × Z → Z)
  let A : Set Z := {y | ν {y} ≠ 0}
  have hA : A.Countable := atoms_countable ν
  have hmA : MeasurableSet A := hA.measurableSet
  have hν : ∀ y, (ν.restrict Aᶜ) {y} = 0 := by
    intro y
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    by_cases hy : y ∈ A
    · simp [hy]
    · exact measure_mono_null inter_subset_left (not_ne_iff.mp hy)
  have h0 : ν (range f \ A) = 0 := by
    rw [sdiff_eq, ← Measure.restrict_apply' hmA.compl]
    exact hnull _ inferInstance hν
  let G : Set (X × Z) := range fun i => (g i, f i)
  have h1 : MeasurableSet (G ∩ Prod.snd ⁻¹' A) := by
    apply Countable.measurableSet
    apply (hA.preimage hf).image (fun i => (g i, f i)) |>.mono
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩
  have h2 : NullMeasurableSet (G \ Prod.snd ⁻¹' A) μ := by
    apply NullMeasurableSet.of_null
    apply measure_mono_null (t := Prod.snd ⁻¹' (range f \ A))
    · rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · exact Measure.preimage_null_of_map_null measurable_snd.aemeasurable h0
  simpa only [inter_union_sdiff] using h1.nullMeasurableSet.union h2

abbrev coCount (X : Type*) : MeasurableSpace X where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl := by
    intro s h
    simpa only [compl_compl] using h.symm
  measurableSet_iUnion := by
    classical
    intro f h
    by_cases hh : ∀ n, (f n).Countable
    · exact Or.inl (countable_iUnion hh)
    · push Not at hh
      obtain ⟨n, hn⟩ := hh
      exact Or.inr (((h n).resolve_left hn).mono (compl_subset_compl.mpr (subset_iUnion f n)))

noncomputable def coMass (X : Type*) : @Measure X (coCount X) := by
  classical
  letI := coCount X
  let m : Set X → ℝ≥0∞ := fun s => if s.Countable then 0 else 1
  refine Measure.ofMeasurable (fun s _ => m s) (if_pos countable_empty) ?_
  intro f hm hd
  by_cases hh : ∀ n, (f n).Countable
  · simp [m, hh, countable_iUnion hh]
  · push Not at hh
    obtain ⟨n, hn⟩ := hh
    have hu : ¬ (⋃ i, f i).Countable := fun h => hn (h.mono (subset_iUnion f n))
    have hnc := (hm n : (f n).Countable ∨ (f n)ᶜ.Countable).resolve_left hn
    have hrest (i : ℕ) (hi : i ≠ n) : (f i).Countable :=
      hnc.mono (disjoint_left.mp (hd hi))
    change m (⋃ i, f i) = ∑' i, m (f i)
    rw [tsum_eq_single n (fun i hi => if_pos (hrest i hi))]
    simp [m, hu, hn]

lemma coMass_apply {X : Type*} (s : Set X) (hs : @MeasurableSet X (coCount X) s) :
    coMass X s = (@ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1) := by
  classical
  let m : MeasurableSpace X := coCount X
  unfold coMass
  apply Measure.ofMeasurable_apply
  exact hs

lemma coMass_probability {X : Type*} (hX : ¬ Countable X) : IsProbabilityMeasure (coMass X) := by
  classical
  constructor
  rw [coMass_apply univ (@MeasurableSet.univ X (coCount X)), if_neg (mt countable_univ_iff.mp hX)]

lemma coMass_not_nullMeasurable {X : Type*} (s : Set X)
    (hs : ¬ s.Countable) (hc : ¬ sᶜ.Countable) :
    ¬ @NullMeasurableSet X (coCount X) s (coMass X) := by
  classical
  let m : MeasurableSpace X := coCount X
  have hcomplete : (coMass X).IsComplete := by
    constructor
    intro t ht
    obtain ⟨z, htz, hz, hz0⟩ := exists_measurable_superset_of_null ht
    rw [coMass_apply z hz] at hz0
    have hzC : z.Countable := by
      by_contra hn
      simp [hn] at hz0
    exact Or.inl (hzC.mono htz)
  intro h
  have hm : MeasurableSet s := h.measurable_of_complete
  exact hm.elim hs hc

end OMA.Projection

open OMA.Projection

theorem OMA.solution : type_of% @OMA.S_mo_453229.main := by
  classical
  let X := Index × Bool
  let Z := Y
  let mX : MeasurableSpace X := coCount X
  let mZ : MeasurableSpace Z := yBorel
  let bZ : BorelSpace Z := ⟨rfl⟩
  have hX : MeasurableSingletonClass X := ⟨fun x => Or.inl (countable_singleton x)⟩
  let g : Index → X := fun i => (i, true)
  let G : Set (X × Z) := range fun i => (g i, chain i)
  refine ⟨X, Z, mX, inferInstance, inferInstance, G, ?_, ?_⟩
  · intro μ hμ
    exact graph_nullMeasurable chain_injective g chain_null μ
  · intro h
    have hXunc : ¬ Countable X := fun hc =>
      indexUncountable (Function.Injective.countable (f := g) (fun _ _ eq => congrArg Prod.fst eq))
    have hproj : Prod.fst '' G = range g := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(g i, chain i), ⟨i, rfl⟩, rfl⟩
    have hp : ¬ (range g).Countable := by
      intro hg
      exact indexUncountable (@Function.Injective.countable _ _ hg
        (fun i => (⟨g i, ⟨i, rfl⟩⟩ : range g)) (fun _ _ eq => congrArg (fun x : range g => x.1.1) eq))
    have hc : ¬ (range g)ᶜ.Countable := by
      intro hg
      let k (i : Index) : ↑((range g)ᶜ) := ⟨(i, false), by
        rintro ⟨j, hj⟩
        cases congrArg Prod.snd hj⟩
      exact indexUncountable (@Function.Injective.countable _ _ hg k (fun _ _ eq =>
        congrArg (fun x : ↑((range g)ᶜ) => x.1.1) eq))
    apply coMass_not_nullMeasurable (range g) hp hc
    rw [← hproj]
    refine h (coMass X) ⟨?_⟩
    rw [(coMass_probability hXunc).measure_univ]
    exact ENNReal.one_lt_top
