import OMAStatements.S_mo_169124
import Mathlib

open MeasureTheory Measure Set
open scoped Pointwise ENNReal

section
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsAddHaarMeasure μ] [μ.Regular]

lemma aux_meas (φ : G → ℝ) (hφ : Continuous φ) (K L : Set G) (hK : IsCompact K)
    (hL : IsCompact L) : Measurable (fun p : K × L => φ (p.1.1 - p.2.1)) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let F : C(L × K, ℝ) := ⟨fun q => φ (q.2.1 - q.1.1),
    hφ.comp ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst))⟩
  let Φ : C(L, C(K, ℝ)) := F.curry
  let M : Set C(K, ℝ) := range Φ
  haveI : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_range Φ.continuous)
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  let u : M → K → ℝ := fun h x => h.1 x
  have hu : StronglyMeasurable (Function.uncurry u) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    · intro x
      exact (continuous_eval_const x).comp continuous_subtype_val
    · intro h
      exact h.1.continuous.measurable.stronglyMeasurable
  have hΨ : Measurable (fun y : L => (⟨Φ y, mem_range_self y⟩ : M)) :=
    (Φ.continuous.subtype_mk _).measurable
  exact hu.measurable.comp ((hΨ.comp measurable_snd).prodMk measurable_fst)

lemma aux_rect (D K L : Set G) (hD : IsCompact D) (hDg : IsGδ D) (hK : IsCompact K)
    (hL : IsCompact L) :
    MeasurableSet ((K ×ˢ L) ∩ (fun p : G × G => p.1 - p.2) ⁻¹' D) := by
  obtain ⟨φ, h1, -, -, -⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ hD hDg
    isClosed_empty (disjoint_empty D)
  have hm : MeasurableSet ((fun p : K × L => φ (p.1.1 - p.2.1)) ⁻¹' {1}) :=
    aux_meas φ φ.continuous K L hK hL (measurableSet_singleton 1)
  have he := (MeasurableEmbedding.subtype_coe hK.measurableSet).prodMap
    (MeasurableEmbedding.subtype_coe hL.measurableSet)
  have := he.measurableSet_image.2 hm
  convert this using 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
    change x - y ∈ D at hxy
    rw [h1] at hxy
    exact hxy
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨⟨ha, hb⟩, ?_⟩
    change a - b ∈ D
    rw [h1]
    exact hab

lemma aux_inner (A : Set G) (hA : MeasurableSet A) (hfin : μ A ≠ ∞) :
    ∃ D : ℕ → Set G, (∀ n, IsCompact (D n) ∧ IsGδ (D n) ∧ D n ⊆ A) ∧ μ (A \ ⋃ n, D n) = 0 := by
  have h : ∀ n : ℕ, ∃ D : Set G, IsCompact D ∧ IsGδ D ∧ D ⊆ A ∧ μ (A \ D) ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    have hε : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
    obtain ⟨C, hCA, hC, hlt⟩ := hA.exists_isCompact_lt_add hfin hε
    have hCfin : μ C ≠ ∞ := hC.measure_lt_top.ne
    have hCm : MeasurableSet C := hC.isClosed.measurableSet
    have hsub : μ.everywherePosSubset C ⊆ C := μ.everywherePosSubset_subset C
    have hcl : IsClosed (μ.everywherePosSubset C) := hC.isClosed.everywherePosSubset
    have hcp : IsCompact (μ.everywherePosSubset C) := hC.of_isClosed_subset hcl hsub
    have hpos : μ.IsEverywherePos (μ.everywherePosSubset C) :=
      isEverywherePos_everywherePosSubset_of_measure_ne_top hCm hCfin
    have hae : μ.everywherePosSubset C =ᵐ[μ] C :=
      everywherePosSubset_ae_eq_of_measure_ne_top hCm hCfin
    have hGδ : IsGδ (μ.everywherePosSubset C) := by
      first
      | exact MeasureTheory.Measure.IsEverywherePos.IsGdelta_of_isAddLeftInvariant hpos hcp hcl
      | exact MeasureTheory.Measure.IsEverywherePos.isGδ_of_isAddLeftInvariant hpos hcp hcl
      | exact MeasureTheory.Measure.IsEverywherePos.IsGδ_of_isAddLeftInvariant hpos hcp hcl
      | exact MeasureTheory.Measure.IsEverywherePos.isGdelta_of_isAddLeftInvariant hpos hcp hcl
      | exact MeasureTheory.Measure.IsEverywherePos.isGδ hpos hcp hcl
      | exact MeasureTheory.Measure.IsAddEverywherePos.IsGdelta_of_isAddLeftInvariant hpos hcp hcl
    refine ⟨_, hcp, hGδ, hsub.trans hCA, ?_⟩
    have e : μ (A \ μ.everywherePosSubset C) = μ (A \ C) :=
      measure_congr ((Filter.EventuallyEq.refl _ A).diff hae)
    rw [e, measure_diff hCA hCm.nullMeasurableSet hCfin]
    exact tsub_le_iff_left.2 hlt.le
  choose D h1 h2 h3 h4 using h
  refine ⟨D, fun n => ⟨h1 n, h2 n, h3 n⟩, ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
  exact absurd ((measure_mono (diff_subset_diff_right (subset_iUnion D n))).trans (h4 n))
    (not_le.2 hn)

lemma aux_null (H : Set G) [SigmaFinite (μ.restrict H)] (B K L : Set G)
    (hB : NullMeasurableSet B μ) (hK : IsCompact K) (hL : IsCompact L) :
    NullMeasurableSet ((K ×ˢ L) ∩ (fun p : G × G => p.1 - p.2) ⁻¹' B)
      ((μ.restrict H).prod (μ.restrict H)) := by
  let K0 : Set G := (fun p : G × G => p.1 - p.2) '' (K ×ˢ L)
  have hK0 : IsCompact K0 := (hK.prod hL).image (continuous_fst.sub continuous_snd)
  have key : ∀ X : Set G, NullMeasurableSet X μ → X ⊆ K0 →
      ∃ D : ℕ → Set G, (∀ n, IsCompact (D n) ∧ IsGδ (D n) ∧ D n ⊆ X) ∧ μ (X \ ⋃ n, D n) = 0 := by
    intro X hX hXK
    obtain ⟨A, hAX, hA, hae⟩ := hX.exists_measurable_subset_ae_eq
    have hfin : μ A ≠ ∞ := ((measure_mono (hAX.trans hXK)).trans_lt hK0.measure_lt_top).ne
    obtain ⟨D, hD, h0⟩ := aux_inner μ A hA hfin
    refine ⟨D, fun n => ⟨(hD n).1, (hD n).2.1, (hD n).2.2.trans hAX⟩, ?_⟩
    rw [← h0]
    exact measure_congr (hae.symm.diff (Filter.EventuallyEq.refl _ _))
  have hK0m : NullMeasurableSet K0 μ := hK0.isClosed.measurableSet.nullMeasurableSet
  obtain ⟨D, hD, hD0⟩ := key (K0 ∩ B) (hK0m.inter hB) inter_subset_left
  obtain ⟨E, hE, hE0⟩ := key (K0 \ B) (hK0m.diff hB) diff_subset
  let R : Set G → Set (G × G) := fun X => (K ×ˢ L) ∩ (fun p : G × G => p.1 - p.2) ⁻¹' X
  have hRm : ∀ F : ℕ → Set G, (∀ n, IsCompact (F n) ∧ IsGδ (F n)) →
      MeasurableSet (R (⋃ n, F n)) := by
    intro F hF
    have : R (⋃ n, F n) = ⋃ n, R (F n) := by
      simp only [R, preimage_iUnion, inter_iUnion]
    rw [this]
    exact MeasurableSet.iUnion fun n => aux_rect (F n) K L (hF n).1 (hF n).2 hK hL
  have hRD := hRm D (fun n => ⟨(hD n).1, (hD n).2.1⟩)
  have hRE := hRm E (fun n => ⟨(hE n).1, (hE n).2.1⟩)
  let T : Set (G × G) := (K ×ˢ L) \ (R (⋃ n, D n) ∪ R (⋃ n, E n))
  have hTm : MeasurableSet T :=
    (hK.isClosed.measurableSet.prod hL.isClosed.measurableSet).diff (hRD.union hRE)
  have hZ : μ (K0 \ ((⋃ n, D n) ∪ ⋃ n, E n)) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hD0 hE0)
    rintro z ⟨hz, hn⟩
    rw [mem_union, not_or] at hn
    by_cases hzB : z ∈ B
    · exact Or.inl ⟨⟨hz, hzB⟩, hn.1⟩
    · exact Or.inr ⟨⟨hz, hzB⟩, hn.2⟩
  have hT : ((μ.restrict H).prod (μ.restrict H)) T = 0 := by
    rw [Measure.prod_apply_symm hTm]
    have : ∀ y : G, (μ.restrict H) ((fun x => (x, y)) ⁻¹' T) = 0 := by
      intro y
      apply le_antisymm _ zero_le'
      refine (Measure.restrict_apply_le _ _).trans ?_
      have hs : (fun x => (x, y)) ⁻¹' T ⊆
          (fun x => x + -y) ⁻¹' (K0 \ ((⋃ n, D n) ∪ ⋃ n, E n)) := by
        rintro x ⟨hx, hn⟩
        rw [mem_preimage, ← sub_eq_add_neg]
        refine ⟨⟨(x, y), hx, rfl⟩, ?_⟩
        rintro (h | h)
        · exact hn (Or.inl ⟨hx, h⟩)
        · exact hn (Or.inr ⟨hx, h⟩)
      refine (measure_mono hs).trans ?_
      rw [measure_preimage_add_right, hZ]
    simp only [this, lintegral_zero]
  have hae : R (⋃ n, D n) =ᵐ[(μ.restrict H).prod (μ.restrict H)] R B := by
    rw [ae_eq_set]
    constructor
    · have : R (⋃ n, D n) \ R B = ∅ := by
        rw [diff_eq_empty]
        rintro p ⟨hp, h⟩
        obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact ⟨hp, ((hD n).2.2 hn).2⟩
      rw [this, measure_empty]
    · refine measure_mono_null ?_ hT
      rintro p ⟨⟨hp, hpB⟩, hn⟩
      refine ⟨hp, ?_⟩
      rintro (h | h)
      · exact hn h
      · obtain ⟨n, hn'⟩ := mem_iUnion.1 h.2
        exact ((hE n).2.2 hn').2 hpB
  exact hRD.nullMeasurableSet.congr hae

lemma aux_supp (h : G → ℂ) (hh : Integrable h μ) :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n) ∧ μ (U n) < ∞) ∧ ∀ x, h x ≠ 0 → ∃ n, x ∈ U n := by
  obtain ⟨h', hm, hae⟩ := hh.aestronglyMeasurable
  have hi : Integrable h' μ := hh.congr hae
  have hop : ∀ s : Set G, μ s < ∞ → ∃ U, s ⊆ U ∧ IsOpen U ∧ μ U < ∞ := by
    intro s hs
    exact s.exists_isOpen_lt_of_lt ∞ hs
  have hN : μ {x | h x ≠ h' x} < ∞ := by
    have : μ {x | h x ≠ h' x} = 0 := ae_iff.1 hae
    rw [this]
    exact ENNReal.zero_lt_top
  obtain ⟨U0, hU0s, hU0o, hU0f⟩ := hop _ hN
  have hlev : ∀ n : ℕ, ∃ U, {x | 1 / ((n : ℝ) + 1) ≤ ‖h' x‖} ⊆ U ∧ IsOpen U ∧ μ U < ∞ := by
    intro n
    exact hop _ (hi.measure_norm_ge_lt_top (by positivity))
  choose V hVs hVo hVf using hlev
  refine ⟨fun n => Nat.casesOn n U0 V, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact ⟨hU0o, hU0f⟩
    | succ k => exact ⟨hVo k, hVf k⟩
  · intro x hx
    by_cases he : h x = h' x
    · have : 0 < ‖h' x‖ := norm_pos_iff.2 (he ▸ hx)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt this
      exact ⟨k + 1, hVs k hk.le⟩
    · exact ⟨0, hU0s he⟩

lemma aux_group (U : ℕ → Set G) (hU : ∀ n, IsOpen (U n) ∧ μ (U n) < ∞) :
    ∃ H : AddSubgroup G, IsOpen (H : Set G) ∧ (∀ n, U n ⊆ H) ∧
      ∃ C : ℕ → Set G, (∀ n, IsCompact (C n)) ∧ (H : Set G) ⊆ ⋃ n, C n := by
  obtain ⟨V, hVc, hVn⟩ := exists_compact_mem_nhds (0 : G)
  let H0 : AddSubgroup G := AddSubgroup.closure V
  have hH0 : IsOpen (H0 : Set G) :=
    H0.isOpen_of_mem_nhds (g := 0) (Filter.mem_of_superset hVn AddSubgroup.subset_closure)
  haveI : DiscreteTopology (G ⧸ H0) := QuotientAddGroup.discreteTopology hH0
  have hQ : ∀ n, Set.Countable
      {q : G ⧸ H0 | (U n ∩ (QuotientAddGroup.mk ⁻¹' {q})).Nonempty} := by
    intro n
    have hopen : ∀ q : G ⧸ H0, IsOpen (U n ∩ (QuotientAddGroup.mk ⁻¹' {q})) := fun q =>
      (hU n).1.inter ((isOpen_discrete {q}).preimage continuous_quotient_mk')
    have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (As := fun q : G ⧸ H0 => U n ∩ (QuotientAddGroup.mk ⁻¹' {q}))
      (fun q => (hopen q).measurableSet)
      (by
        intro a b hab
        refine Set.disjoint_left.2 fun x hx hy => hab ?_
        have h1 : (QuotientAddGroup.mk x : G ⧸ H0) = a := hx.2
        have h2 : (QuotientAddGroup.mk x : G ⧸ H0) = b := hy.2
        exact h1.symm.trans h2)
      ((measure_mono (iUnion_subset fun _ => inter_subset_left)).trans_lt (hU n).2).ne
    refine hc.mono fun q hq => ?_
    exact (hopen q).measure_pos μ hq
  let S : Set G := Quotient.out ''
    (⋃ n, {q : G ⧸ H0 | (U n ∩ (QuotientAddGroup.mk ⁻¹' {q})).Nonempty})
  have hS : S.Countable := (countable_iUnion hQ).image _
  let H : AddSubgroup G := AddSubgroup.closure (V ∪ S)
  have hle : H0 ≤ H := AddSubgroup.closure_mono subset_union_left
  refine ⟨H, AddSubgroup.isOpen_mono hle hH0, ?_, ?_⟩
  · intro n x hx
    let q : G ⧸ H0 := QuotientAddGroup.mk x
    have hs : q.out ∈ S := ⟨q, mem_iUnion.2 ⟨n, x, hx, rfl⟩, rfl⟩
    have h1 : (QuotientAddGroup.mk q.out : G ⧸ H0) = QuotientAddGroup.mk x :=
      QuotientAddGroup.out_eq' q
    have h2 : -q.out + x ∈ H0 := QuotientAddGroup.eq.1 h1
    have h3 : q.out + (-q.out + x) ∈ H :=
      H.add_mem (AddSubgroup.subset_closure (Or.inr hs)) (hle h2)
    simpa using h3
  · obtain ⟨e, he⟩ := (hS.insert 0).exists_eq_range (insert_nonempty _ _)
    let T : ℕ → Set G := fun n => (V ∪ e '' Iic n ∪ {0}) ∪ -(V ∪ e '' Iic n ∪ {0})
    have hTc : ∀ n, IsCompact (T n) := by
      intro n
      have : IsCompact (V ∪ e '' Iic n ∪ {0}) :=
        (hVc.union ((finite_Iic n).image e).isCompact).union isCompact_singleton
      exact this.union this.neg
    have hTmono : ∀ a b, a ≤ b → T a ⊆ T b := by
      intro a b hab
      have : V ∪ e '' Iic a ∪ {0} ⊆ V ∪ e '' Iic b ∪ {0} :=
        union_subset_union_left _ (union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hab)))
      exact union_subset_union this (Set.neg_subset_neg.2 this)
    have hTneg : ∀ n, -(T n) = T n := by
      intro n
      ext z
      simp only [T, Set.mem_neg, mem_union, neg_neg]
      exact or_comm
    have hcomp : ∀ (m : ℕ) (s : Set G), IsCompact s → IsCompact (m • s) := by
      intro m s hs
      induction m with
      | zero => rw [zero_nsmul]; exact isCompact_singleton
      | succ k ih => rw [succ_nsmul]; exact ih.add hs
    have hmono : ∀ (m : ℕ) (s t : Set G), s ⊆ t → m • s ⊆ m • t := by
      intro m s t hst
      induction m with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, succ_nsmul]
        exact Set.add_subset_add ih hst
    refine ⟨fun k => k.unpair.1 • T k.unpair.2, fun k => hcomp _ _ (hTc _), ?_⟩
    have main : ∀ x ∈ H, ∃ m n : ℕ, x ∈ m • T n := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        rcases hy with hy | hy
        · refine ⟨1, 0, ?_⟩
          rw [one_nsmul]
          exact Or.inl (Or.inl (Or.inl hy))
        · have : y ∈ range e := he ▸ mem_insert_of_mem _ hy
          obtain ⟨k, hk⟩ := this
          refine ⟨1, k, ?_⟩
          rw [one_nsmul]
          exact Or.inl (Or.inl (Or.inr ⟨k, le_refl k, hk⟩))
      | zero => exact ⟨0, 0, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨m, n, h1⟩ := iha
        obtain ⟨m', n', h2⟩ := ihb
        refine ⟨m + m', max n n', ?_⟩
        rw [add_nsmul]
        exact Set.add_mem_add (hmono _ _ _ (hTmono _ _ (le_max_left _ _)) h1)
          (hmono _ _ _ (hTmono _ _ (le_max_right _ _)) h2)
      | neg a _ iha =>
        obtain ⟨m, n, h1⟩ := iha
        refine ⟨m, n, ?_⟩
        have : -a ∈ -(m • T n) := Set.neg_mem_neg.2 h1
        rwa [← neg_nsmul, hTneg] at this
    intro x hx
    obtain ⟨m, n, h⟩ := main x hx
    refine mem_iUnion.2 ⟨Nat.pair m n, ?_⟩
    simpa only [Nat.unpair_pair] using h

end

theorem OMA.solution : type_of% @OMA.S_mo_169124.main := by
  intro G _ _ _ _ _ _ _ μ _ _ f g hf hg
  obtain ⟨U, hU, hUf⟩ := aux_supp μ f hf
  obtain ⟨W, hW, hWg⟩ := aux_supp μ g hg
  have hZ : ∀ n, IsOpen (U n ∪ W n) ∧ μ (U n ∪ W n) < ∞ := fun n =>
    ⟨(hU n).1.union (hW n).1, measure_union_lt_top (hU n).2 (hW n).2⟩
  obtain ⟨H, hHo, hHU, C, hC, hHC⟩ := aux_group μ (fun n => U n ∪ W n) hZ
  have hHm : MeasurableSet (H : Set G) := hHo.measurableSet
  have hσ : SigmaFinite (μ.restrict (H : Set G)) := by
    refine ⟨⟨⟨fun n => (⋃ i ∈ Iic n, C i) ∪ (H : Set G)ᶜ, fun _ => trivial, ?_, ?_⟩⟩⟩
    · intro n
      have hA : IsCompact (⋃ i ∈ Iic n, C i) :=
        (finite_Iic n).isCompact_biUnion fun i _ => hC i
      rw [Measure.restrict_apply' hHm]
      refine (measure_mono ?_).trans_lt hA.measure_lt_top
      rintro x ⟨h | h, hx⟩
      · exact h
      · exact absurd hx h
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : x ∈ (H : Set G)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hHC hx)
        exact ⟨n, Or.inl (mem_biUnion (show n ∈ Iic n from le_refl n) hn)⟩
      · exact ⟨0, Or.inr hx⟩
  refine ⟨H, hHo, hσ, ?_, ?_⟩
  · intro x hx
    constructor
    · by_contra h
      obtain ⟨n, hn⟩ := hUf x h
      exact hx (hHU n (Or.inl hn))
    · by_contra h
      obtain ⟨n, hn⟩ := hWg x h
      exact hx (hHU n (Or.inr hn))
  · intro _
    have h1 : NullMeasurable (fun p : G × G => f (p.1 - p.2))
        ((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))) := by
      intro t ht
      have hB : NullMeasurableSet (f ⁻¹' t) μ :=
        hf.aestronglyMeasurable.aemeasurable.nullMeasurable ht
      have hun : NullMeasurableSet (⋃ n, ⋃ m, (C n ×ˢ C m) ∩
          (fun p : G × G => p.1 - p.2) ⁻¹' (f ⁻¹' t))
          ((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))) :=
        NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun m =>
          aux_null μ (H : Set G) _ _ _ hB (hC n) (hC m)
      refine hun.congr ?_
      have a1 : ∀ᵐ p ∂((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))),
          p.1 ∈ (H : Set G) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hHm)
      have a2 : ∀ᵐ p ∂((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))),
          p.2 ∈ (H : Set G) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hHm)
      rw [Filter.eventuallyEq_set]
      filter_upwards [a1, a2] with p hp1 hp2
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hHC hp1)
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hHC hp2)
      constructor
      · intro h
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        obtain ⟨j, hj⟩ := mem_iUnion.1 hi
        exact hj.2
      · intro h
        exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, ⟨hn, hm⟩, h⟩⟩
    have h2 : AEMeasurable g (μ.restrict (H : Set G)) :=
      hg.aestronglyMeasurable.aemeasurable.restrict
    have h3 : AEMeasurable (fun p : G × G => g p.2)
        ((μ.restrict (H : Set G)).prod (μ.restrict (H : Set G))) :=
      h2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.aemeasurable.mul h3).nullMeasurable
