import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H4_R1

open Set
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

private abbrev closed {V : Type} (G : SimpleGraph V) (x : V) := insert x (G.neighborSet x)

private def edgesOn {V : Type} (G : SimpleGraph V) (R : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ z ∈ e, z ∈ R}

private theorem edge_mem {V : Type} (G : SimpleGraph V) (R : Set V) (a b : V) :
    s(a,b) ∈ edgesOn G R ↔ G.Adj a b ∧ a ∈ R ∧ b ∈ R := by
  simp [edgesOn, Sym2.mem_iff, or_imp, forall_and]

private theorem edgesOn_card {V : Type} [Finite V] (G : SimpleGraph V) (R : Set V) :
    (edgesOn G R).ncard = (G.induce R).edgeSet.ncard := by
  have h : Sym2.map (Subtype.val : R → V) '' (G.induce R).edgeSet = edgesOn G R := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [edge_mem]
      constructor
      · rintro ⟨e, he, heq⟩
        induction e using Sym2.ind with
        | h u v =>
          rw [← edge_mem, ← heq]
          exact (edge_mem ..).mpr ⟨he, u.property, v.property⟩
      · rintro ⟨h, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
  rw [← h]
  exact (Sym2.map.injective Subtype.val_injective).injOn.ncard_image

private theorem edgesOn_congr {V : Type} {G J : SimpleGraph V} {R : Set V}
    (h : ∀ a ∈ R, ∀ b ∈ R, G.Adj a b ↔ J.Adj a b) :
    edgesOn G R = edgesOn J R := by
  ext e
  induction e using Sym2.ind with
  | h a b => simp only [edge_mem]; by_cases ha : a ∈ R <;> by_cases hb : b ∈ R <;> simp [ha, hb, h]

private theorem edgesOn_insert {V : Type} [Finite V] (G : SimpleGraph V)
    (R : Set V) (v : V) (hv : v ∉ R) :
    (edgesOn G (insert v R)).ncard = (edgesOn G R).ncard + (G.neighborSet v ∩ R).ncard := by
  have h : edgesOn G (insert v R) = edgesOn G R ∪ (fun w => s(v,w)) '' (G.neighborSet v ∩ R) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [edge_mem, mem_union, edge_mem]
      constructor
      · rintro ⟨hab, ha, hb⟩
        rcases mem_insert_iff.mp ha with rfl | haR
        · right
          exact ⟨b, ⟨hab, (mem_insert_iff.mp hb).resolve_left hab.ne.symm⟩, rfl⟩
        rcases mem_insert_iff.mp hb with rfl | hb
        · exact Or.inr ⟨a, ⟨hab.symm, haR⟩, Sym2.eq_swap⟩
        exact Or.inl ⟨hab, haR, hb⟩
      · rintro (⟨hab, ha, hb⟩ | ⟨w, hw, heq⟩)
        · exact ⟨hab, mem_insert_of_mem _ ha, mem_insert_of_mem _ hb⟩
        · rw [← edge_mem, ← heq]
          exact (edge_mem ..).mpr ⟨hw.1, mem_insert _ _, mem_insert_of_mem _ hw.2⟩
  rw [h, Set.ncard_union_eq]
  · rw [(show Function.Injective (fun w => s(v,w)) from fun _ _ h => Sym2.congr_right.mp h).injOn.ncard_image]
  · rw [Set.disjoint_left]
    rintro _ he ⟨w, _, rfl⟩
    exact hv ((edge_mem ..).mp he).2.1

private theorem rho_insert {V : Type} [Finite V] (G : SimpleGraph V) (R : Set V) (v : V)
    (hv : v ∉ R) :
    Classical.choose rhoSpec G (insert v R) =
      Classical.choose rhoSpec G R + 18 - 8 * ((G.neighborSet v ∩ R).ncard : ℤ) := by
  simp only [Classical.choose_spec rhoSpec, ← edgesOn_card, edgesOn_insert G R v hv,
    Set.ncard_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
  ring

private theorem rho_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    Classical.choose rhoSpec G univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  have h : edgesOn G univ = G.edgeSet := by ext; simp [edgesOn]
  simp [Classical.choose_spec rhoSpec, ← edgesOn_card, h, Set.ncard_univ, Nat.card_eq_fintype_card]

private theorem proper_color {V : Type} (G : SimpleGraph V) (R : Set V) (hR : R ≠ univ)
    (hc : Classical.choose criticalSpec G) : (G.induce R).Colorable 4 := by
  rw [Classical.choose_spec criticalSpec] at hc
  rw [G.induce_eq_coe_induce_top]
  apply hc.2
  intro h
  exact hR (congrArg SimpleGraph.Subgraph.verts h)

private theorem free_color {V : Type} [Finite V] (f : V → Fin 4) (S : Set V) (hS : S.ncard ≤ 3) :
    ∃ c, ∀ x ∈ S, f x ≠ c := by
  by_contra! h
  have he : f '' S = univ := eq_univ_of_forall fun c => by simpa [eq_comm] using h c
  have hle := Set.ncard_image_le (s := S) (f := f)
  simp [he, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  omega

private theorem critical_degree {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : Classical.choose criticalSpec G) (v : V) : 4 ≤  (G.neighborSet v).ncard := by
  classical
  by_contra! hv
  obtain ⟨f⟩ := proper_color G ({v}ᶜ) (by simp) hG
  let g (z : V) : Fin 4 := if h : z ≠ v then f ⟨z, h⟩ else 0
  obtain ⟨c, hc⟩ := free_color g (G.neighborSet v) (by change  (G.neighborSet v).ncard ≤ 3; omega)
  have hn := (Classical.choose_spec criticalSpec ▸ hG).1
  refine hn ⟨SimpleGraph.Coloring.mk (fun z => if z = v then c else g z) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    simpa [hab.ne.symm] using (hc b hab).symm
  by_cases hb : b = v
  · subst b
    simpa [ha] using hc a hab.symm
  simpa [g, ha, hb] using f.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

private theorem critical_witness {V : Type} [Finite V] (J : SimpleGraph V)
    (hJ : ¬ J.Colorable 4) : ∃ T : J.Subgraph, Classical.choose criticalSpec T.coe := by
  classical
  let S : Set J.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hs : (⊤ : J.Subgraph) ∈ S := by
    intro h
    exact hJ (h.of_hom (SimpleGraph.Subgraph.topIso (G := J)).symm.toHom)
  obtain ⟨T, hT, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (· < · : J.Subgraph → J.Subgraph → Prop)).has_min S ⟨⊤, hs⟩
  refine ⟨T, ?_⟩
  rw [Classical.choose_spec criticalSpec]
  refine ⟨hT, ?_⟩
  intro H hH
  by_contra hh
  let K := H.map T.hom
  have hle : K ≤ T := by simpa [K, SimpleGraph.Subgraph.map_hom_top] using
    (SimpleGraph.Subgraph.map_mono (f := T.hom) (show H ≤ ⊤ from le_top))
  have hKt : K < T := by
    refine lt_of_le_of_ne hle ?_
    intro he
    apply hH
    have hm : H.map T.hom = (⊤ : T.coe.Subgraph).map T.hom := by simpa [K] using he
    apply SimpleGraph.Subgraph.ext
    · have h := congrArg SimpleGraph.Subgraph.verts hm
      exact Set.image_injective.mpr T.hom_injective h
    · funext a b
      have h := congrArg (fun L : J.Subgraph => L.Adj (T.hom a) (T.hom b)) hm
      simp only [SimpleGraph.Subgraph.map_adj, Relation.Map, T.hom_injective.eq_iff, exists_eq_right_right] at h
      simpa using h
  exact hmin K (fun hc => hh (hc.of_hom (by
    refine { toFun := fun z => ⟨T.hom z, ⟨z, z.property, rfl⟩⟩, map_rel' := ?_ }
    intro a b hab
    exact ⟨a,b,hab,rfl,rfl⟩))) hKt

private theorem sub_edges_card {V : Type} [Finite V] {J : SimpleGraph V} (T : J.Subgraph) :
    T.edgeSet.ncard = T.coe.edgeSet.ncard := by
  rw [← T.image_coe_edgeSet_coe]
  exact (Sym2.map.injective Subtype.val_injective).injOn.ncard_image

private theorem sub_edges_le {V : Type} {J : SimpleGraph V} (T : J.Subgraph) :
    T.edgeSet ⊆ edgesOn J T.verts := by
  intro e
  induction e using Sym2.ind with
  | h a b =>
    intro he
    rw [edge_mem]
    exact ⟨T.adj_sub he, T.edge_vert he, T.edge_vert (SimpleGraph.Subgraph.Adj.symm he)⟩

private theorem sub_vertices {V : Type} [Finite V] {J : SimpleGraph V} (T : J.Subgraph)
    (v : T.verts) :
     (T.coe.neighborSet v).ncard ≤ (J.neighborSet v ∩ T.verts).ncard := by
  change (T.coe.neighborSet v).ncard ≤ _
  rw [← Subtype.val_injective.injOn.ncard_image (s := T.coe.neighborSet v)]
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨T.adj_sub hw, w.property⟩

private theorem critical_size {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : Classical.choose criticalSpec G) : 5 ≤ Fintype.card V := by
  have h := (Classical.choose_spec criticalSpec ▸ hc).1
  by_contra! hh
  exact h (G.colorable_of_fintype.mono (by omega))

private theorem proper_delete_rho {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hb : 8 * G.edgeSet.ncard + 4 < 18 * Fintype.card V) :
    5 + 8 * ( (G.neighborSet v).ncard : ℤ) - 18 ≤ Classical.choose rhoSpec G ({v}ᶜ) := by
  have h := rho_insert G ({v}ᶜ) v (by simp)
  have he : insert v ({v}ᶜ : Set V) = univ := by ext w; by_cases w = v <;> simp [*]
  have hf : G.neighborSet v ∩ ({v}ᶜ : Set V) = G.neighborSet v :=
    inter_eq_left.mpr fun _ h => (SimpleGraph.Adj.ne h).symm
  rw [he, hf, rho_univ] at h
  change _ + 8 * ((G.neighborSet v).ncard : ℤ) - 18 ≤ _
  omega

private def duplicate {V : Type} [DecidableEq V] (G : SimpleGraph V) (x v : V) : SimpleGraph V where
  Adj a b := if a = v then b ≠ v ∧ b ∈ closed G x else
    if b = v then a ∈ closed G x else G.Adj a b
  symm := ⟨by
    intro a b
    by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb, G.adj_comm]⟩
  loopless := ⟨by intro a; by_cases ha : a = v <;> simp [ha]⟩

private theorem duplicate_at {V : Type} [DecidableEq V] (G : SimpleGraph V) (x v : V) :
    (duplicate G x v).neighborSet v = closed G x \ {v} := by
  ext a
  simp [duplicate, and_comm]

private theorem duplicate_noncolor {V : Type} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (x v : V) (C : Set V) (hv : v ∉ C)
    (hC : ∀ a ∈ C, closed G a = closed G x)
    (hsmall : (G.neighborSet v \ C).ncard ≤ 3)
    (hG : Classical.choose criticalSpec G) : ¬ (duplicate G x v).Colorable 4 := by
  classical
  rintro ⟨f⟩
  obtain ⟨c, hc⟩ := free_color f (G.neighborSet v \ C) hsmall
  let g (a : V) : Fin 4 := if a = v then c else if a ∈ C ∧ f a = c then f v else f a
  have hcv (a : V) (ha : a ∈ closed G x) (hav : a ≠ v) : f a ≠ f v :=
    f.valid (show (duplicate G x v).Adj a v by simpa only [duplicate, if_neg hav, if_pos rfl, if_true] using ha)
  have hCC (a : V) (ha : a ∈ C) : a ∈ closed G x := by rw [← hC a ha]; simp [closed]
  have replace_ne (a b : V) (h : G.Adj a b) (ha : a ≠ v) (hb : b ≠ v)
      (hac : a ∈ C ∧ f a = c) : g a ≠ g b := by
    have hbc : b ∈ closed G x := by
      rw [← hC a hac.1]
      exact mem_insert_of_mem _ h
    have hfab : f a ≠ f b := f.valid (show (duplicate G x v).Adj a b by simpa [duplicate, ha, hb])
    have hnot : ¬ (b ∈ C ∧ f b = c) := fun h => hfab (hac.2.trans h.2.symm)
    simpa [g, ha, hb, hac, hnot] using (hcv b hbc hb).symm
  apply (Classical.choose_spec criticalSpec ▸ hG).1
  refine ⟨SimpleGraph.Coloring.mk g ?_⟩
  have away_ne (b : V) (h : G.Adj v b) : c ≠ g b := by
    have hb := h.ne.symm
    by_cases hbc : b ∈ C ∧ f b = c
    · have hfv := hcv b (hCC b hbc.1) hb
      simpa [g, hb, hbc] using hbc.2.symm.trans_ne hfv
    have hfb : f b ≠ c := by
      by_cases hbC : b ∈ C
      · exact fun hh => hbc ⟨hbC, hh⟩
      · exact hc b ⟨h, hbC⟩
    simpa [g, hb, hbc] using hfb.symm
  intro a b hab
  by_cases ha : a = v
  · subst a
    simpa [g] using away_ne b hab
  by_cases hb : b = v
  · subst b
    simpa [g] using (away_ne a hab.symm).symm
  by_cases hac : a ∈ C ∧ f a = c
  · exact replace_ne a b hab ha hb hac
  by_cases hbc : b ∈ C ∧ f b = c
  · exact (replace_ne b a hab.symm hb ha hbc).symm
  simpa [g, ha, hb, hac, hbc] using
    f.valid (show (duplicate G x v).Adj a b by simpa [duplicate, ha, hb])

private theorem dup_witness {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x v : V) (hx :  (G.neighborSet x).ncard = 4) (hxv : G.Adj x v)
    (hc : Classical.choose criticalSpec G)
    (hd : Classical.choose densitySpec)
    (hn : ¬ (duplicate G x v).Colorable 4) :
    ∃ T : (duplicate G x v).Subgraph, Classical.choose criticalSpec T.coe ∧
      v ∈ T.verts ∧ closed G x \ {v} ⊆ T.verts \ {v} ∧
      Classical.choose rhoSpec G (T.verts \ {v}) ≤ 24 := by
  classical
  let J := duplicate G x v
  obtain ⟨T, hT⟩ := critical_witness J hn
  have hvT : v ∈ T.verts := by
    by_contra he
    let f : T.coe →g G.induce ({v}ᶜ : Set V) :=
      { toFun := fun a => ⟨a, fun e => he (e ▸ a.property)⟩
        map_rel' := by
          intro a b hab
          have ha : (a : V) ≠ v := fun e => he (e ▸ a.property)
          have hb : (b : V) ≠ v := fun e => he (e ▸ b.property)
          have hadj := T.adj_sub hab
          change J.Adj _ _ at hadj
          simpa [J, duplicate, ha, hb] using hadj }
    exact (Classical.choose_spec criticalSpec ▸ hT).1 ((proper_color G _ (by simp) hc).of_hom f)
  have hvN : v ∈ closed G x := mem_insert_of_mem _ hxv
  have hcard : (J.neighborSet v).ncard = 4 := by
    rw [duplicate_at, Set.ncard_sdiff_singleton_of_mem hvN, Set.ncard_insert_of_notMem (by simp)]
    change  (G.neighborSet x).ncard + 1 - 1 = _
    omega
  have hi := (critical_degree _ hT ⟨v,hvT⟩).trans (sub_vertices T ⟨v,hvT⟩)
  have hall : J.neighborSet v ∩ T.verts = J.neighborSet v := by
    apply Set.eq_of_subset_of_ncard_le inter_subset_left
    exact hcard.trans_le hi
  have hsub : J.neighborSet v ⊆ T.verts :=
    by intro a h; rw [← hall] at h; exact h.2
  let R := T.verts \ {v}
  have hsub' : closed G x \ {v} ⊆ R := by
    rw [← duplicate_at]
    exact fun a ha => ⟨hsub ha, ((show J.Adj v a from ha).ne).symm⟩
  refine ⟨T, hT, hvT, hsub', ?_⟩
  letI : Fintype T.verts := Fintype.ofFinite _
  have hden := (Classical.choose_spec densitySpec ▸ hd) _ T.coe (Or.inl hT)
  have hvs : Fintype.card T.verts = T.verts.ncard := Set.fintypeCard_eq_ncard _
  have hde := Set.ncard_le_ncard (sub_edges_le T)
  rw [sub_edges_card] at hde
  rw [hvs] at hden
  have he : insert v R = T.verts := by
    ext a
    by_cases h : a = v <;> simp [R, h, hvT]
  have hnr : J.neighborSet v ∩ R = J.neighborSet v :=
    inter_eq_left.mpr (by rwa [duplicate_at])
  have hcR : T.verts.ncard = R.ncard + 1 := by
    rw [← he, Set.ncard_insert_of_notMem (by simp [R])]
  have heR : edgesOn J R = edgesOn G R := by
    apply edgesOn_congr
    intro a ha b hb
    simp [J, duplicate, (show a ≠ v from ha.2), (show b ≠ v from hb.2)]
  have hed := congrArg (fun S => (edgesOn J S).ncard) he
  rw [← hed, edgesOn_insert J R v (by simp [R]), hnr, hcard, heR] at hde
  rw [hcR] at hden
  change Classical.choose rhoSpec G R ≤ 24
  simp only [Classical.choose_spec rhoSpec, ← edgesOn_card]
  omega

private theorem closed_card {V : Type} [Finite V] {G : SimpleGraph V} {x : V} :
    (closed G x).ncard =  (G.neighborSet x).ncard + 1 :=
  Set.ncard_insert_of_notMem (by simp)

private theorem clique_in_closed {V : Type} {G : SimpleGraph V} {R : Set V}
    (hR : G.IsClique R) {x : V} (hx : x ∈ R) : R ⊆ closed G x := by
  intro a ha
  by_cases h : a = x
  · exact Or.inl h
  · exact Or.inr (hR hx ha (Ne.symm h))

private theorem clique_edges {V : Type} [Finite V] (G : SimpleGraph V) (R : Set V)
    (hR : G.IsClique R) : (edgesOn G R).ncard = R.ncard.choose 2 := by
  classical
  letI : Fintype R := Fintype.ofFinite _
  rw [edgesOn_card, G.induce_eq_top.mpr hR, ← Set.fintypeCard_eq_ncard R,
    ← Set.fintypeCard_eq_ncard (⊤ : SimpleGraph R).edgeSet, ← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]


private theorem full_of_large {V : Type} [Fintype V] (R : Set V) (v : V)
    (hv : v ∉ R) (hR : Fintype.card V ≤ R.ncard + 1) : R = ({v}ᶜ : Set V) := by
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · intro x hx he
    exact hv ((show x = v from he) ▸ hx)
  ·
    have h := Set.ncard_compl_add_ncard ({v} : Set V)
    simp [Nat.card_eq_fintype_card] at h
    omega

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H4_R1.H1 := by
  classical
  intro hd V _ G hm hb hp
  dsimp only
  simp only [Classical.choose_spec degreeSpec] at *
  intro x hx hcn v hv hv5 hcase
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hm
  rw [Classical.choose_spec basicSpec] at hb
  rw [Classical.choose_spec strongPotentialSpec] at hp
  let C := Classical.choose clusterSpec G x
  change 2 ≤ C.ncard at hcn
  change v ∈ G.neighborSet x \ C at hv
  change 4 + C.ncard ≤  (G.neighborSet v).ncard
  by_contra! hvlt
  have htc : ∀ a ∈ C, closed G a = closed G x := by
    intro a ha
    simp only [C, Classical.choose_spec clusterSpec, Classical.choose_spec twinsSpec, mem_setOf_eq] at ha
    exact ha.2.symm
  have hvC : C ⊆ G.neighborSet v := by
    intro a ha
    have h : v ∈ closed G a := by rw [htc a ha]; exact mem_insert_of_mem _ hv.1
    exact (mem_insert_iff.mp h).resolve_left (fun he => hv.2 (he ▸ ha)) |>.symm
  have hsmall : (G.neighborSet v \ C).ncard ≤ 3 := by
    rw [Set.ncard_sdiff hvC]
    change  (G.neighborSet v).ncard - C.ncard ≤ 3
    omega
  obtain ⟨T, ht, hvT, hsub, hrho⟩ :=
    dup_witness G x v hx hv.1 hm.1.1 hd (duplicate_noncolor G x v C hv.2 htc hsmall hm.1.1)
  let R := T.verts \ {v}
  change Classical.choose rhoSpec G R ≤ 24 at hrho
  have hR4 : 4 ≤ R.ncard := by
    have h := Set.ncard_le_ncard hsub
    rw [Set.ncard_sdiff_singleton_of_mem (mem_insert_of_mem _ hv.1), closed_card, hx] at h
    exact h
  have hvR : v ∉ R := by simp [R]
  have hxR : x ∈ R := hsub ⟨by simp [closed], hv.1.ne⟩
  by_cases hsize : R.ncard + 2 ≤ Fintype.card V
  · have hs := hp R (by rw [Classical.choose_spec sideSpec]; exact ⟨by omega, hsize⟩)
    obtain ⟨hcard, hclique⟩ := hs.2.1 (le_antisymm hrho hs.1)
    have hRC := clique_in_closed hclique hxR
    rcases hcase with hnone | ⟨Q, hQ, hQ4, hxQ, hvQ⟩
    · apply hnone
      rw [Classical.choose_spec inFourSpec]
      exact ⟨R.toFinset, by simpa using hclique, by simpa [← Set.ncard_eq_toFinset_card'] using hcard, by simpa⟩
    · have hQR : (Q : Set V) \ {v} ⊆ R := by
        have hRC' : R = closed G x \ {v} := by
          apply Set.eq_of_subset_of_ncard_le (fun a ha => (show a ∈ closed G x \ {v} from ⟨hRC ha, fun e => hvR ((show a = v from e) ▸ ha)⟩))
          rw [Set.ncard_sdiff_singleton_of_mem (mem_insert_of_mem _ hv.1), closed_card, hx, hcard]
        rw [hRC']
        exact fun a ha => ⟨clique_in_closed hQ hxQ ha.1, ha.2⟩
      have hlarge : 3 ≤ (G.neighborSet v ∩ R).ncard := by
        have hcard' : ((Q : Set V) \ {v}).ncard = 3 := by
          rw [Set.ncard_sdiff_singleton_of_mem hvQ]
          simpa using congrArg (fun n : ℕ => n - 1) hQ4
        rw [← hcard']
        apply Set.ncard_le_ncard (ht := Set.toFinite _)
        exact fun a ha => ⟨hQ hvQ ha.1 (Ne.symm ha.2), hQR ha⟩
      have hbad := hb.2.2.2.2.1 (insert v R) (by rw [Set.ncard_insert_of_notMem hvR, hcard])
      rw [← edgesOn_card, edgesOn_insert G R v hvR, clique_edges G R hclique, hcard] at hbad
      have hchoose : Nat.choose 4 2 = 6 := by decide
      rw [hchoose] at hbad
      omega
  · have hfull := full_of_large R v hvR (by omega)
    rw [hfull] at hrho
    have hlarge := proper_delete_rho G v hm.1.2.2
    omega
