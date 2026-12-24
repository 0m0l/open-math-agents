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

private abbrev cluster {V : Type} (G : SimpleGraph V) (x : V) :=
  Classical.choose clusterSpec G x

private theorem mem_cluster {V : Type} {G : SimpleGraph V} {x a : V} :
    a ∈ cluster G x ↔  (G.neighborSet a).ncard = 4 ∧ closed G a = closed G x := by
  simp only [cluster, Classical.choose_spec clusterSpec, Classical.choose_spec degreeSpec,
    Classical.choose_spec twinsSpec, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => eq_comm

private theorem closed_symm {V : Type} {G : SimpleGraph V} {a b : V} :
    a ∈ closed G b ↔ b ∈ closed G a := by
  simp only [closed, mem_insert_iff, SimpleGraph.mem_neighborSet]
  exact or_congr eq_comm (G.adj_comm b a)

private theorem closed_adj {V : Type} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (h : closed G a = closed G b) : G.Adj a b := by
  have hmem : b ∈ closed G a := by rw [h]; simp [closed]
  exact (mem_insert_iff.mp hmem).resolve_left hab.symm

private theorem deg_twins {V : Type} [Finite V] {G : SimpleGraph V} {a b : V}
    (h : closed G a = closed G b) :  (G.neighborSet a).ncard =  (G.neighborSet b).ncard := by
  have he := congrArg Set.ncard h
  rw [closed_card, closed_card] at he
  omega

private theorem duplicate_closed_off {V : Type} [DecidableEq V] (G : SimpleGraph V) (x y : V)
    {a b : V} (ha : a ≠ y) (hb : b ≠ y) :
    b ∈ closed (duplicate G x y) a ↔ b ∈ closed G a := by
  simp [closed, duplicate, ha, hb]

private theorem duplicate_twins {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hy :  (G.neighborSet y).ncard = 4)
    (hne : closed G x ≠ closed G y) (hcard : (cluster G y).ncard ≤ (cluster G x).ncard) :
    Classical.choose twinPairsSpec G < Classical.choose twinPairsSpec (duplicate G x y) := by
  classical
  let J := duplicate G x y
  let P (L : SimpleGraph V) : Set (V × V) := {p | p.1 ≠ p.2 ∧ closed L p.1 = closed L p.2}
  have hp (L : SimpleGraph V) : Classical.choose twinPairsSpec L = (P L).ncard := by
    rw [Classical.choose_spec twinPairsSpec]
    apply congrArg Set.ncard
    ext p
    simp only [P, Set.mem_ofPred_eq, Classical.choose_spec twinsSpec]
    exact ⟨fun h => ⟨h.1.ne, h.2⟩, fun h => ⟨closed_adj h.1 h.2, h.2⟩⟩
  let B : Set V := cluster G y \ {y}
  let A : Set V := cluster G x
  let O := {p ∈ P G | p.1 ≠ y ∧ p.2 ≠ y}
  let L (U : Set V) := (fun a => (a,y)) '' U
  let R (U : Set V) := (fun a => (y,a)) '' U
  have hL (U : Set V) : (L U).ncard = U.ncard :=
    (show Function.Injective (fun a : V => (a,y)) from fun _ _ h => congrArg Prod.fst h).injOn.ncard_image
  have hR (U : Set V) : (R U).ncard = U.ncard :=
    (show Function.Injective (fun a : V => (y,a)) from fun _ _ h => congrArg Prod.snd h).injOn.ncard_image
  have hly (U : Set V) : ∀ p ∈ L U, p.2 = y := by rintro _ ⟨a,ha,rfl⟩; rfl
  have hry (U : Set V) : ∀ p ∈ R U, p.1 = y := by rintro _ ⟨a,ha,rfl⟩; rfl
  have hcount (U : Set V) (hU : y ∉ U) :
      (O ∪ L U ∪ R U).ncard = O.ncard + U.ncard + U.ncard := by
    have hd₁ : Disjoint O (L U) := by
      rw [Set.disjoint_left]
      exact fun p ho hl => ho.2.2 (hly U p hl)
    have hd₂ : Disjoint (O ∪ L U) (R U) := by
      rw [Set.disjoint_left]
      intro p hp hr
      rcases hp with ho | hl
      · exact ho.2.1 (hry U p hr)
      · obtain ⟨a, ha, rfl⟩ := hl
        exact hU (hry U (a,y) hr ▸ ha)
    rw [Set.ncard_union_eq hd₂, Set.ncard_union_eq hd₁, hL, hR]
  have hg : P G = O ∪ L B ∪ R B := by
    ext p
    rcases p with ⟨a,b⟩
    constructor
    · intro h
      change a ≠ b ∧ closed G a = closed G b at h
      by_cases ha : a = y
      · subst a
        exact Or.inr ⟨b, ⟨mem_cluster.mpr ⟨(deg_twins h.2).symm.trans hy, h.2.symm⟩, h.1.symm⟩, rfl⟩
      by_cases hb : b = y
      · subst b
        exact Or.inl (Or.inr ⟨a, ⟨mem_cluster.mpr ⟨(deg_twins h.2).trans hy, h.2⟩, ha⟩, rfl⟩)
      exact Or.inl (Or.inl ⟨h, ha, hb⟩)
    · rintro ((h | ⟨u,ha,he⟩) | ⟨w,hb,he⟩)
      · exact h.1
      · rw [← he]
        exact ⟨ha.2, (mem_cluster.mp ha.1).2⟩
      · rw [← he]
        exact ⟨Ne.symm hb.2, (mem_cluster.mp hb.1).2.symm⟩
  have haY : y ∉ A := fun h => hne (mem_cluster.mp h).2.symm
  have hnew (a : V) (ha : a ∈ A) : closed J a = closed J y := by
    have hne' : a ≠ y := fun he => haY (he ▸ ha)
    have h := (mem_cluster.mp ha).2
    ext b
    by_cases hb : b = y
    · subst b
      have hmem : a ∈ closed G x := by rw [← h]; simp [closed]
      have hAdj : J.Adj y a := by simp only [J, duplicate, if_pos rfl, if_true]; exact ⟨hne', hmem⟩
      exact iff_of_true (mem_insert_of_mem _ hAdj.symm) (mem_insert _ _)
    · rw [duplicate_closed_off G x y hne' hb, h]
      simp [J, closed, duplicate, hb]
  have hj : O ∪ L A ∪ R A ⊆ P J := by
    intro p hp
    rcases hp with (ho | ⟨a,ha,rfl⟩) | ⟨b,hb,rfl⟩
    · rcases ho with ⟨⟨hne', he⟩, ha, hb⟩
      refine ⟨hne', ?_⟩
      ext z
      by_cases hz : z = y
      · subst z
        have hmem : p.1 ∈ closed G x ↔ p.2 ∈ closed G x := by
          rw [closed_symm, he, ← closed_symm]
        simpa [J, closed, duplicate, ha, hb, Ne.symm ha, Ne.symm hb] using hmem
      · rw [duplicate_closed_off G x y ha hz, duplicate_closed_off G x y hb hz, he]
    · exact ⟨fun h => haY ((show a = y from h) ▸ ha), hnew a ha⟩
    · exact ⟨fun h => haY ((show b = y from h.symm) ▸ hb), (hnew b hb).symm⟩
  have hle := Set.ncard_le_ncard hj
  have hyB : y ∈ cluster G y := mem_cluster.mpr ⟨hy,rfl⟩
  have hB : B.ncard + 1 = (cluster G y).ncard := Set.ncard_sdiff_singleton_add_one hyB
  rw [hcount A haY] at hle
  change O.ncard + (cluster G x).ncard + (cluster G x).ncard ≤ (P (duplicate G x y)).ncard at hle
  rw [hp, hp, hg, hcount B (by simp [B])]
  omega

private theorem duplicate_edges_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x y : V) (hx :  (G.neighborSet x).ncard = 4) (hy :  (G.neighborSet y).ncard = 4) (hxy : G.Adj x y) :
    (duplicate G x y).edgeSet.ncard = G.edgeSet.ncard := by
  let J := duplicate G x y
  let R : Set V := {y}ᶜ
  have hu : insert y R = univ := by ext a; by_cases a = y <;> simp [R, *]
  have hv (K : SimpleGraph V) : K.neighborSet y ∩ R = K.neighborSet y :=
    inter_eq_left.mpr fun _ h => (SimpleGraph.Adj.ne h).symm
  have hed (K : SimpleGraph V) : edgesOn K univ = K.edgeSet := by ext; simp [edgesOn]
  have heJ := edgesOn_insert J R y (by simp [R])
  have heG := edgesOn_insert G R y (by simp [R])
  have heR : edgesOn J R = edgesOn G R := by
    apply edgesOn_congr
    intro a ha b hb
    simpa [J, duplicate, (show a ≠ y from ha), (show b ≠ y from hb)]
  have hdeg :  (J.neighborSet y).ncard = 4 := by
    rw [duplicate_at, Set.ncard_sdiff_singleton_of_mem (show y ∈ closed G x from mem_insert_of_mem _ hxy), closed_card, hx]
  rw [hu, hed, hv, heR, hdeg] at heJ
  rw [hu, hed, hv, hy] at heG
  exact heJ.trans heG.symm

private theorem rho_off_duplicate {V : Type} [DecidableEq V] [Finite V] (G : SimpleGraph V)
    (x y : V) (U : Set V) (hy : y ∉ U) :
    Classical.choose rhoSpec (duplicate G x y) U = Classical.choose rhoSpec G U := by
  simp only [Classical.choose_spec rhoSpec, ← edgesOn_card]
  congr 3
  apply congrArg Set.ncard
  apply edgesOn_congr
  intro a ha b hb
  simp [duplicate, (show a ≠ y from fun h => hy (h ▸ ha)), (show b ≠ y from fun h => hy (h ▸ hb))]

private theorem rho_avoid {V : Type} [Fintype V] {G : SimpleGraph V}
    (hb : 8 * G.edgeSet.ncard + 4 < 18 * Fintype.card V)
    (hp : Classical.choose strongPotentialSpec G)
    {y : V} (hy : 4 ≤  (G.neighborSet y).ncard) (U : Set V) (hU : y ∉ U) (hsize : 2 ≤ U.ncard) :
    18 < Classical.choose rhoSpec G U := by
  rw [Classical.choose_spec strongPotentialSpec] at hp
  by_cases hs : U.ncard + 2 ≤ Fintype.card V
  · exact (hp U (by rw [Classical.choose_spec sideSpec]; exact ⟨hsize,hs⟩)).2.2
  rw [full_of_large U y hU (by omega)]
  have h := proper_delete_rho G y hb
  omega

private theorem sub_eq_top {V : Type} {J : SimpleGraph V} (T : J.Subgraph)
    (hV : T.verts = univ) (hE : T.edgeSet = J.edgeSet) : T = ⊤ := by
  apply SimpleGraph.Subgraph.ext hV
  funext a b
  exact congrArg (fun E : Set (Sym2 V) => s(a,b) ∈ E) hE

private theorem duplicate_degree_le {V : Type} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (x y a : V) [Decidable (G.Adj a y)] (ha : a ≠ y) :
    (G.neighborSet a).ncard ≤ ((duplicate G x y).neighborSet a).ncard +
      (if G.Adj a y then 1 else 0 : ℕ) := by
  classical
  let J := duplicate G x y
  have hsub : G.neighborSet a \ {y} ⊆ J.neighborSet a := by
    intro b hb
    simpa [J, duplicate, ha, (show b ≠ y from hb.2)] using hb.1
  have hle := Set.ncard_le_ncard hsub
  change _ ≤ (J.neighborSet a).ncard + _
  split
  · rename_i h
    rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ G.neighborSet a from h)] at hle
    omega
  · rename_i h
    rw [Set.sdiff_singleton_eq_self (show y ∉ G.neighborSet a from h)] at hle
    omega

private theorem at_most_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : Classical.choose basicSpec G) {Q : Set V} (hcl : G.IsClique Q) (hQ : Q.ncard = 4)
    {y : V} (hy : y ∉ Q) : (G.neighborSet y ∩ Q).ncard ≤ 2 := by
  rw [Classical.choose_spec basicSpec] at hb
  have h5 := hb.2.2.2.2.1 (insert y Q) (by rw [Set.ncard_insert_of_notMem hy, hQ])
  rw [← edgesOn_card, edgesOn_insert G Q y hy, clique_edges G Q hcl, hQ] at h5
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc] at h5
  omega

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H4_R1.H2 := by
  classical
  intro hd _hBounds _hSplit hOre V _ G hm hb hp hBig
  have hbasic := hb
  rw [Classical.choose_spec basicSpec] at hb
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hm
  rw [Classical.choose_spec adjacentClustersSpec]
  simp only [Classical.choose_spec degreeSpec, Classical.choose_spec twinsSpec]
  intro x y hxy hx hy hne hcard
  change closed G x ≠ closed G y at hne
  have hc := hm.1.1
  have hIn : Classical.choose inFourSpec G x := by
    by_contra hNo
    let J := duplicate G x y
    have hsmall : (G.neighborSet y \ {x}).ncard ≤ 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (show x ∈ G.neighborSet y from hxy.symm)]
      omega
    have hn := duplicate_noncolor G x y {x} hxy.ne.symm
      (fun a ha => (show a = x from ha) ▸ rfl) hsmall hc
    obtain ⟨T, ht, hyT, hsub, hrho⟩ := dup_witness G x y hx hxy hc hd hn
    let R := T.verts \ {y}
    have hyR : y ∉ R := by simp [R]
    have hxR : x ∈ R := hsub ⟨by simp [closed], hxy.ne⟩
    have hR4 : 4 ≤ R.ncard := by
      have h := Set.ncard_le_ncard hsub
      rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ closed G x from mem_insert_of_mem _ hxy),
        closed_card, hx] at h
      exact h
    have hfull : R = ({y}ᶜ : Set V) := by
      apply full_of_large R y hyR
      by_contra! hs
      have hs' : Classical.choose sideSpec R := by rw [Classical.choose_spec sideSpec]; exact ⟨by omega,by omega⟩
      have hh := (Classical.choose_spec strongPotentialSpec ▸ hp) R hs'
      obtain ⟨hR, hcl⟩ := hh.2.1 (le_antisymm hrho hh.1)
      apply hNo
      rw [Classical.choose_spec inFourSpec]
      exact ⟨R.toFinset, by simpa using hcl, by simpa [← Set.ncard_eq_toFinset_card'] using hR, by simpa⟩
    have hV : T.verts = univ := by
      ext w
      by_cases hw : w = y
      · simpa [hw] using hyT
      · have hr : w ∈ R := by simp [hfull, hw]
        exact iff_of_true hr.1 trivial
    have heJ := duplicate_edges_eq G x y hx hy hxy
    have hFullRho := proper_delete_rho G y hm.1.2.2
    have hrhoG : 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) ≥ 5 := by omega
    letI : Fintype T.verts := Fintype.ofFinite _
    have hnT : Fintype.card T.verts = Fintype.card V := by
      rw [Set.fintypeCard_eq_ncard]
      exact (congrArg Set.ncard hV).trans (by simp [Nat.card_eq_fintype_card])
    have hTe : T.edgeSet ⊆ J.edgeSet := fun _ hh => (sub_edges_le T hh).1
    have hTen : T.coe.edgeSet.ncard ≤ J.edgeSet.ncard := by simpa [sub_edges_card] using Set.ncard_le_ncard hTe
    have hden := (Classical.choose_spec densitySpec ▸ hd) _ T.coe (Or.inl ht)
    have hTop : T = ⊤ := by
      apply sub_eq_top T hV
      by_contra hn
      have hlt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hTe hn)
      rw [sub_edges_card] at hlt
      change J.edgeSet.ncard = G.edgeSet.ncard at heJ
      omega
    have hcritJ : Classical.choose criticalSpec J := by
      rw [hTop] at ht
      rw [Classical.choose_spec criticalSpec]
      rw [Classical.choose_spec criticalSpec] at ht
      let e : (⊤ : J.Subgraph).coe ≃g J := SimpleGraph.Subgraph.topIso
      refine ⟨fun h => ht.1 (h.of_hom e.toHom), ?_⟩
      -- A proper subgraph of J pulls back along the spanning isomorphism.
      intro K hK
      let L := K.map e.symm.toHom
      have hL : L ≠ ⊤ := by
        intro hh
        apply hK
        have he : L.map e.toHom = K := by
          rw [← SimpleGraph.Subgraph.map_comp]
          have hid : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by ext a; exact e.apply_symm_apply a
          rw [hid, SimpleGraph.Subgraph.map_id]
        rw [← he, hh, SimpleGraph.Subgraph.map_iso_top]
      let q : K.coe →g L.coe := {
        toFun := fun a => ⟨e.symm a, ⟨a, a.property, rfl⟩⟩
        map_rel' := by
          intro a b h
          change L.Adj (e.symm a) (e.symm b)
          exact ⟨a,b,h,rfl,rfl⟩ }
      exact (ht.2 L hL).of_hom q
    have hlt := key_lt_of_more_twins J G rfl heJ (duplicate_twins G hy hne hcard)
    have hore : Classical.choose oreSpec J := by
      by_contra hnOre
      exact hm.2 V J hlt ⟨hcritJ, hnOre, heJ.symm ▸ hm.1.2.2⟩
    rw [Classical.choose_spec oreCliqueSpec] at hOre
    obtain ⟨Q, hclJ, hQ, hyQ, hdeg, _⟩ := hOre V J hore y (by
      intro U hyU hu
      rw [rho_off_duplicate G x y U hyU]
      exact rho_avoid hm.1.2.2 hp (by omega) U hyU hu)
    have hcl : G.IsClique (Q : Set V) := by
      intro a ha b hb hab
      have ha' : a ≠ y := fun e => hyQ (e ▸ ha)
      have hb' : b ≠ y := fun e => hyQ (e ▸ hb)
      simpa [J, duplicate, ha', hb'] using hclJ ha hb hab
    have hdegG (a : V) (ha : a ∈ Q) :
        (G.neighborSet a).ncard ≤ 4 + (if G.Adj a y then 1 else 0 : ℕ) := by
      have hh := duplicate_degree_le G x y a (fun e => hyQ (e ▸ ha))
      have he := hdeg a ha
      simp only [Classical.choose_spec degreeSpec] at he
      change (J.neighborSet a).ncard = 4 at he
      change _ ≤ (J.neighborSet a).ncard + _ at hh
      rw [he] at hh
      exact hh
    have hlow : 2 ≤ ({a ∈ (Q : Set V) | (G.neighborSet a).ncard = 4} : Set V).ncard := by
      have htwo := at_most_two G hbasic hcl (by simpa using hQ) hyQ
      have hsd : 2 ≤ ((Q : Set V) \ (G.neighborSet y ∩ Q)).ncard := by
        rw [Set.ncard_sdiff inter_subset_right]
        simp only [Set.ncard_coe_finset, hQ]
        omega
      refine hsd.trans (Set.ncard_le_ncard ?_ (ht := Set.toFinite _))
      intro a ha
      have hny : ¬ G.Adj a y := fun h => ha.2 ⟨h.symm,ha.1⟩
      have h1 := hdegG a ha.1
      have h2 := hb.1 a
      simp only [Classical.choose_spec degreeSpec] at h2
      simp [hny] at h1
      exact ⟨ha.1, by omega⟩
    have hpos : ({a ∈ (Q : Set V) | (G.neighborSet a).ncard = 4} : Set V).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨a, haQ, ha4⟩ := hpos
    have hCa := hb.2.2.2.2.2.2.1 Q hcl hQ a haQ (by simpa [Classical.choose_spec degreeSpec] using ha4)
    simp only [Classical.choose_spec degreeSpec] at hCa
    have hCa2 : 2 ≤ (cluster G a).ncard := by simpa [hCa] using hlow
    have hhigh : ∃ b ∈ Q, b ∉ cluster G a := by
      by_contra! hh
      have hle := Set.ncard_le_ncard (show (Q : Set V) ⊆ cluster G a from hh)
      have hc2 := hb.2.2.2.2.2.1 a (by simpa [Classical.choose_spec degreeSpec] using ha4)
      simp [hQ] at hle
      change (cluster G a).ncard ≤ 2 at hc2
      omega
    obtain ⟨b, hbQ, hbC⟩ := hhigh
    have hab : a ≠ b := by
      intro he
      exact hbC (mem_cluster.mpr ⟨he ▸ ha4, by rw [he]⟩)
    have hbound := hBig a (by simpa [Classical.choose_spec degreeSpec] using ha4) hCa2 b
      ⟨hcl haQ hbQ hab, hbC⟩ ⟨Q,hcl,hQ,haQ,hbQ⟩
    have heq : Classical.choose degreeSpec G b = (G.neighborSet b).ncard := by simp only [Classical.choose_spec degreeSpec]
    rw [heq] at hbound
    change 4 + (cluster G a).ncard ≤ _ at hbound
    have h5 := hdegG b hbQ
    split at h5 <;> omega
  refine ⟨hIn, ?_⟩
  obtain ⟨Q, hQ, hQ4, hxQ⟩ := (Classical.choose_spec inFourSpec ▸ hIn)
  have hSubQ := clique_in_closed hQ hxQ
  have hSubY : cluster G y ⊆ closed G x := by
    intro a ha
    have hh := (mem_cluster.mp ha).2
    apply closed_symm.mp
    rw [hh]
    exact mem_insert_of_mem _ hxy.symm
  have hDis : Disjoint (Q : Set V) (cluster G y) := by
    rw [Set.disjoint_left]
    intro a haQ haY
    have h := mem_cluster.mp haY
    have hC := hb.2.2.2.2.2.2.1 Q hQ hQ4 x hxQ (by simpa [Classical.choose_spec degreeSpec] using hx)
    have hxA : a ∈ cluster G x := by
      rw [cluster,hC]
      exact ⟨haQ, by simpa [Classical.choose_spec degreeSpec] using h.1⟩
    exact hne ((mem_cluster.mp hxA).2.symm.trans h.2)
  have hbound := Set.ncard_le_ncard (Set.union_subset hSubQ hSubY)
  rw [Set.ncard_union_eq hDis, Set.ncard_coe_finset, hQ4, closed_card, hx] at hbound
  have hpos := (show (cluster G y).Nonempty from ⟨y, mem_cluster.mpr ⟨hy,rfl⟩⟩).ncard_pos
  change (cluster G y).ncard = 1
  omega
