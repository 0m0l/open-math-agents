import OMAStatements.S_mo_319180
import Mathlib

namespace OMA.W253

open Topology Filter OMA.S_mo_319180

section gen

theorem t2fibre {X Y : Type} [TopologicalSpace X] (f : X → Y) (hs : IsSeparatedMap f) (y : Y) : T2Space ↥(f ⁻¹' {y}) := by
  constructor
  intro a b hab
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := hs a.1 b.1
    ((show f a.1 = y from a.2).trans (show f b.1 = y from b.2).symm) (fun h => hab (Subtype.ext h))
  exact ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v, hu.preimage continuous_subtype_val,
    hv.preimage continuous_subtype_val, hau, hbv, huv.preimage _⟩

theorem sepCompact {X Y : Type} [TopologicalSpace X] (f : X → Y) (hs : IsSeparatedMap f) (S T : Set X) (hS : IsCompact S)
    (hT : IsCompact T) (h : ∀ a ∈ S, ∀ b ∈ T, f a = f b ∧ a ≠ b) :
    ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ S ⊆ u ∧ T ⊆ v ∧ Disjoint u v := by
  let n : Set (X × X) := {p | ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ p.1 ∈ U ∧ p.2 ∈ V}
  have hn : IsOpen n := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨a, b⟩ ⟨U, V, hU, hV, hd, ha, hb⟩
    exact mem_of_superset (prod_mem_nhds (hU.mem_nhds ha) (hV.mem_nhds hb))
      (fun q hq => ⟨U, V, hU, hV, hd, hq.1, hq.2⟩)
  have hsub : S ×ˢ T ⊆ n := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨h1, h2⟩ := h a ha b hb
    obtain ⟨U, V, hU, hV, haU, hbV, hd⟩ := hs a b h1 h2
    exact ⟨U, V, hU, hV, hd, haU, hbV⟩
  obtain ⟨u, v, hu, hv, hSu, hTv, huv⟩ := generalized_tube_lemma hS hT hn hsub
  refine ⟨u, v, hu, hv, hSu, hTv, ?_⟩
  rw [Set.disjoint_left]
  intro p hpu hpv
  obtain ⟨U, V, -, -, hd, h1, h2⟩ := huv (Set.mk_mem_prod hpu hpv)
  exact Set.disjoint_left.1 hd h1 h2

theorem clopenSep {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (x : Z) (D : Set Z)
    (hD : IsClosed D) (h : connectedComponent x ∩ D = ∅) :
    ∃ B : Set Z, IsClopen B ∧ x ∈ B ∧ Disjoint B D := by
  rw [connectedComponent_eq_iInter_isClopen, Set.inter_comm] at h
  obtain ⟨u, hu⟩ := hD.isCompact.elim_finite_subfamily_closed
    (fun s : {s : Set Z // IsClopen s ∧ x ∈ s} => s.1) (fun s => s.2.1.isClosed) h
  refine ⟨⋂ i ∈ u, i.1, isClopen_biInter_finset (fun i _ => i.2.1),
    Set.mem_iInter₂.2 (fun i _ => i.2.2), ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
  exact hu

theorem part1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) (hs : IsSeparatedMap f)
    (hl : LocallyUniversallyClosed f) (hc : ∀ y : Y, IsCompact (f ⁻¹' {y})) : PiClosed f := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let y := f x
  let K := f ⁻¹' {y}
  have hxK : x ∈ K := rfl
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 (hc y)
  have : T2Space ↥K := t2fibre f hs y
  have hAC : connectedComponent (⟨x, hxK⟩ : ↥K) ∩ (Subtype.val ⁻¹' C) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨c, hcK⟩ ⟨h1, h2⟩
    apply hx
    refine ⟨c, h2, hcK, ?_⟩
    have e : f ⁻¹' {f c} = K := by rw [show f c = y from hcK]
    rw [e, connectedComponentIn_eq_image hcK]
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    rw [← connectedComponent_eq h1]
    exact mem_connectedComponent
  obtain ⟨B, hB, hxB, hBC⟩ := clopenSep ⟨x, hxK⟩ (Subtype.val ⁻¹' C)
    (hC.preimage continuous_subtype_val) hAC
  have hS : IsCompact (Subtype.val '' B) := hB.isClosed.isCompact.image continuous_subtype_val
  have hT : IsCompact (Subtype.val '' Bᶜ) :=
    hB.compl.isClosed.isCompact.image continuous_subtype_val
  obtain ⟨O1, O2, hO1, hO2, hSO, hTO, hdis⟩ := sepCompact f hs _ _ hS hT (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨(show f a.1 = y from a.2).trans (show f b.1 = y from b.2).symm,
      fun h => hb (by rwa [← Subtype.ext h])⟩)
  choose U V hmaps hU _hUW hV hprop using
    fun k => hl k Set.univ isOpen_univ (Set.mem_univ k)
  obtain ⟨t, htK, hcov⟩ := (hc y).elim_nhds_subcover (fun k => interior (U k))
    (fun k _ => interior_mem_nhds.2 (hU k))
  let N1 : Set X := ⋃ k ∈ t, interior (U k)
  have hN1 : IsOpen N1 := isOpen_biUnion (fun k _ => isOpen_interior)
  let P1 : Set X := O1 ∩ Cᶜ ∩ N1
  let P2 : Set X := O2 ∩ N1
  have hP1 : IsOpen P1 := (hO1.inter hC.isOpen_compl).inter hN1
  have hP2 : IsOpen P2 := hO2.inter hN1
  have hKP : K ⊆ P1 ∪ P2 := by
    intro k hk
    by_cases hkB : (⟨k, hk⟩ : ↥K) ∈ B
    · left
      refine ⟨⟨hSO ⟨_, hkB, rfl⟩, ?_⟩, hcov hk⟩
      intro hkC
      exact Set.disjoint_left.1 hBC hkB hkC
    · right
      exact ⟨hTO ⟨_, hkB, rfl⟩, hcov hk⟩
  have hE : ∀ k ∈ t, {y' | y' ∈ V k ∧ ∀ p ∈ U k, f p = y' → p ∈ P1 ∪ P2} ∈ 𝓝 y := by
    intro k hk
    have hky : f k = y := htK k hk
    have hVy : V k ∈ 𝓝 y := hky ▸ hV k
    have hcl : IsClosed ((Set.MapsTo.restrict f (U k) (V k) (hmaps k)) ''
        (Subtype.val ⁻¹' (P1 ∪ P2)ᶜ)) :=
      (hprop k).isClosedMap _ ((hP1.union hP2).isClosed_compl.preimage continuous_subtype_val)
    have hyV : y ∈ V k := mem_of_mem_nhds hVy
    have hnot : (⟨y, hyV⟩ : ↥(V k)) ∉ (Set.MapsTo.restrict f (U k) (V k) (hmaps k)) ''
        (Subtype.val ⁻¹' (P1 ∪ P2)ᶜ) := by
      rintro ⟨p, hp, hpe⟩
      have hfp : f p.1 = y := congrArg Subtype.val hpe
      exact hp (hKP hfp)
    have h1 := hcl.isOpen_compl.mem_nhds hnot
    rw [mem_nhds_subtype] at h1
    obtain ⟨w, hw, hws⟩ := h1
    filter_upwards [hw, hVy] with y' hy'w hy'V
    refine ⟨hy'V, fun p hp hfp => ?_⟩
    by_contra hpP
    exact hws (show (⟨y', hy'V⟩ : ↥(V k)).1 ∈ w from hy'w) ⟨⟨p, hp⟩, hpP, Subtype.ext hfp⟩
  have hEall : {y' | ∀ k ∈ t, y' ∈ V k ∧ ∀ p ∈ U k, f p = y' → p ∈ P1 ∪ P2} ∈ 𝓝 y := by
    have h := (Filter.biInter_finset_mem t).2 hE
    filter_upwards [h] with y' h' k hk
    exact Set.mem_iInter₂.1 h' k hk
  have hxP1 : x ∈ P1 :=
    ⟨⟨hSO ⟨⟨x, hxK⟩, hxB, rfl⟩, fun h => hx ⟨x, h, rfl, mem_connectedComponentIn rfl⟩⟩, hcov hxK⟩
  have hG : f ⁻¹' {y' | ∀ k ∈ t, y' ∈ V k ∧ ∀ p ∈ U k, f p = y' → p ∈ P1 ∪ P2} ∩ P1 ∈ 𝓝 x :=
    Filter.inter_mem (hf.continuousAt.preimage_mem_nhds hEall) (hP1.mem_nhds hxP1)
  refine Filter.mem_of_superset hG ?_
  rintro z ⟨hzE, hzP⟩ ⟨c, hcC, hfc, hzc⟩
  let Z' := f ⁻¹' {f c}
  have hcZ : c ∈ Z' := rfl
  have : T2Space ↥Z' := t2fibre f hs (f c)
  rw [connectedComponentIn_eq_image hcZ] at hzc
  obtain ⟨z', hz'c, hz'z⟩ := hzc
  have hEz : ∀ k ∈ t, f c ∈ V k ∧ ∀ p ∈ U k, f p = f c → p ∈ P1 ∪ P2 := by
    intro k hk
    have h : f z ∈ V k ∧ ∀ p ∈ U k, f p = f z → p ∈ P1 ∪ P2 := hzE k hk
    rw [← hfc] at h
    exact h
  have hM : IsClosed (Subtype.val ⁻¹' (P1 ∪ P2) : Set ↥Z') := by
    have e : (Subtype.val ⁻¹' (P1 ∪ P2) : Set ↥Z') =
        ⋃ k ∈ t, (Subtype.val ⁻¹' (U k) : Set ↥Z') := by
      ext q
      constructor
      · intro hq
        have hqN : q.1 ∈ N1 := by
          rcases hq with h | h
          · exact h.2
          · exact h.2
        obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.1 hqN
        exact Set.mem_iUnion₂.2 ⟨k, hk, (interior_subset hqk : q.1 ∈ U k)⟩
      · intro hq
        obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.1 hq
        exact (hEz k hk).2 q.1 hqk q.2
    rw [e]
    apply IsCompact.isClosed
    apply t.isCompact_biUnion
    intro k hk
    have hfcV : f c ∈ V k := (hEz k hk).1
    have h1 : IsCompact ((Set.MapsTo.restrict f (U k) (V k) (hmaps k)) ⁻¹' {⟨f c, hfcV⟩}) :=
      (hprop k).isCompact_preimage isCompact_singleton
    have h2 := h1.image continuous_subtype_val
    rw [Subtype.isCompact_iff]
    convert h2 using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.1, hq⟩, Subtype.ext q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q.1, congrArg Subtype.val hq⟩, q.2, rfl⟩
  have hT1 : IsClopen (Subtype.val ⁻¹' P1 : Set ↥Z') := by
    refine ⟨?_, hP1.preimage continuous_subtype_val⟩
    have e : (Subtype.val ⁻¹' P1 : Set ↥Z')ᶜ =
        (Subtype.val ⁻¹' P2) ∪ (Subtype.val ⁻¹' (P1 ∪ P2))ᶜ := by
      ext q
      constructor
      · intro h
        by_cases h2 : q.1 ∈ P2
        · left; exact h2
        · right
          rintro (h3 | h3)
          · exact h h3
          · exact h2 h3
      · rintro (h | h) h1
        · exact Set.disjoint_left.1 hdis h1.1.1 h.1
        · exact h (Or.inl h1)
    rw [← isOpen_compl_iff, e]
    exact (hP2.preimage continuous_subtype_val).union hM.isOpen_compl
  have hcT : (⟨c, hcZ⟩ : ↥Z') ∈ (Subtype.val ⁻¹' P1 : Set ↥Z')ᶜ := fun h => h.1.2 hcC
  have hfin := hT1.compl.connectedComponent_subset hcT hz'c
  exact hfin (show z'.1 ∈ P1 from hz'z ▸ hzP)

theorem lucOfLC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [T2Space Y] (f : X → Y) (hf : Continuous f) : LocallyUniversallyClosed f := by
  intro x W hW hxW
  obtain ⟨U, hU, hUW, hUc⟩ := local_compact_nhds (hW.mem_nhds hxW)
  refine ⟨U, Set.univ, Set.mapsTo_univ f U, hU, hUW, Filter.univ_mem, ?_⟩
  have : CompactSpace ↥U := isCompact_iff_compactSpace.1 hUc
  exact (hf.restrict (Set.mapsTo_univ f U)).isProperMap

end gen

abbrev X2 : Type := ↥({((0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ))

def f2 (p : X2) : ℝ := p.1.2

theorem f2_cont : Continuous f2 := continuous_snd.comp continuous_subtype_val

theorem x2ne (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : (a, b) ∈ ({((0 : ℝ), (0 : ℝ))}ᶜ : Set (ℝ × ℝ)) := by
  intro h'
  rw [Set.mem_singleton_iff, Prod.mk.injEq] at h'
  rcases h with h | h
  · exact h h'.1
  · exact h h'.2

theorem inSat (y : ℝ) (hy : y ≠ 0) :
    (⟨(1, y), x2ne 1 y (Or.inr hy)⟩ : X2) ∈ Sat f2 {p : X2 | p.1.1 = -1} := by
  refine ⟨⟨(-1, y), x2ne (-1) y (Or.inr hy)⟩, rfl, rfl, ?_⟩
  let g : ℝ → X2 := fun t => ⟨(t, y), x2ne t y (Or.inr hy)⟩
  have hg : Continuous g := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
  have hpre : IsPreconnected (Set.range g) := isPreconnected_range hg
  have hsub := hpre.subset_connectedComponentIn (x := g (-1))
    (F := f2 ⁻¹' {f2 ⟨(-1, y), x2ne (-1) y (Or.inr hy)⟩}) ⟨-1, rfl⟩ (by
      rintro _ ⟨t, rfl⟩
      rfl)
  exact hsub ⟨1, rfl⟩

theorem notInSat :
    (⟨(1, 0), x2ne 1 0 (Or.inl one_ne_zero)⟩ : X2) ∉ Sat f2 {p : X2 | p.1.1 = -1} := by
  rintro ⟨c, hcC, hfc, hq⟩
  have hcC' : c.1.1 = -1 := hcC
  have hfc' : f2 c = 0 := hfc
  have hpre : IsPreconnected (connectedComponentIn (f2 ⁻¹' {f2 c}) c) :=
    isPreconnected_connectedComponentIn
  have him := hpre.image (fun p : X2 => p.1.1)
    (continuous_fst.comp continuous_subtype_val).continuousOn
  have h1 : (-1 : ℝ) ∈ (fun p : X2 => p.1.1) '' connectedComponentIn (f2 ⁻¹' {f2 c}) c :=
    ⟨c, mem_connectedComponentIn rfl, hcC'⟩
  have h2 : (1 : ℝ) ∈ (fun p : X2 => p.1.1) '' connectedComponentIn (f2 ⁻¹' {f2 c}) c :=
    ⟨_, hq, rfl⟩
  have h0 := him.Icc_subset h1 h2 (show (0 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)
  obtain ⟨p, hp, hp0⟩ := h0
  have hpF : f2 p = f2 c := (connectedComponentIn_subset (f2 ⁻¹' {f2 c}) c) hp
  have hp1 : p.1.1 = 0 := hp0
  have hp2 : p.1.2 = 0 := hpF.trans hfc'
  exact p.2 (Prod.ext hp1 hp2)

theorem notPi : ¬ PiClosed f2 := by
  intro h
  have hC : IsClosed {p : X2 | p.1.1 = -1} :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hcl := h _ hC
  have htend : Tendsto (fun n : ℕ => (⟨(1, 1 / ((n : ℝ) + 1)),
      x2ne 1 _ (Or.inr (one_div_ne_zero (Nat.cast_add_one_ne_zero n)))⟩ : X2)) atTop
      (𝓝 ⟨(1, 0), x2ne 1 0 (Or.inl one_ne_zero)⟩) := by
    rw [tendsto_subtype_rng]
    exact Tendsto.prodMk_nhds tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
  exact notInSat (hcl.mem_of_tendsto htend (Filter.Eventually.of_forall
    (fun n => inSat _ (one_div_ne_zero (Nat.cast_add_one_ne_zero n)))))

theorem f2_luc : LocallyUniversallyClosed f2 := by
  have : LocallyCompactSpace X2 := IsOpen.locallyCompactSpace isOpen_compl_singleton
  exact lucOfLC f2 f2_cont

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_319180.main :=
  ⟨fun _ _ _ _ f hf hs hl hc => OMA.W253.part1 f hf hs hl hc,
    fun h => OMA.W253.notPi (h OMA.W253.X2 ℝ OMA.W253.f2 OMA.W253.f2_cont
      (T2Space.isSeparatedMap _) OMA.W253.f2_luc)⟩
