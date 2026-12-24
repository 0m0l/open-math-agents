import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H4_R1

open Set
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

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

private theorem closed_adj {V : Type} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (h : closed G a = closed G b) : G.Adj a b := by
  have hmem : b ∈ closed G a := by rw [h]; simp [closed]
  exact (mem_insert_iff.mp hmem).resolve_left hab.symm

private theorem sub_eq_top {V : Type} {J : SimpleGraph V} (T : J.Subgraph)
    (hV : T.verts = univ) (hE : T.edgeSet = J.edgeSet) : T = ⊤ := by
  apply SimpleGraph.Subgraph.ext hV
  funext a b
  exact congrArg (fun E : Set (Sym2 V) => s(a,b) ∈ E) hE

private theorem at_most_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : Classical.choose basicSpec G) {Q : Set V} (hcl : G.IsClique Q) (hQ : Q.ncard = 4)
    {y : V} (hy : y ∉ Q) : (G.neighborSet y ∩ Q).ncard ≤ 2 := by
  rw [Classical.choose_spec basicSpec] at hb
  have h5 := hb.2.2.2.2.1 (insert y Q) (by rw [Set.ncard_insert_of_notMem hy, hQ])
  rw [← edgesOn_card, edgesOn_insert G Q y hy, clique_edges G Q hcl, hQ] at h5
  have hc : Nat.choose 4 2 = 6 := by decide
  rw [hc] at h5
  omega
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


private theorem critical_of_top {V : Type} {J : SimpleGraph V}
    (ht : Classical.choose criticalSpec (⊤ : J.Subgraph).coe) :
    Classical.choose criticalSpec J := by
  rw [Classical.choose_spec criticalSpec] at ht ⊢
  let e : (⊤ : J.Subgraph).coe ≃g J := SimpleGraph.Subgraph.topIso
  refine ⟨fun h => ht.1 (h.of_hom e.toHom), ?_⟩
  intro K hK
  let L := K.map e.symm.toHom
  have hL : L ≠ ⊤ := by
    intro hh
    apply hK
    have he : L.map e.toHom = K := by
      rw [← SimpleGraph.Subgraph.map_comp]
      have hid : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
        ext a
        exact e.apply_symm_apply a
      rw [hid, SimpleGraph.Subgraph.map_id]
    rw [← he, hh, SimpleGraph.Subgraph.map_iso_top]
  let q : K.coe →g L.coe := {
    toFun := fun a => ⟨e.symm a, ⟨a, a.property, rfl⟩⟩
    map_rel' := by
      intro a b h
      change L.Adj (e.symm a) (e.symm b)
      exact ⟨a,b,h,rfl,rfl⟩ }
  exact (ht.2 L hL).of_hom q

private def mergeGraph {V : Type} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (G.Adj i j ∨ i = a ∧ G.Adj b j ∨ j = a ∧ G.Adj i b)
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by simpa [G.adj_comm j i, G.adj_comm b i, G.adj_comm j b, or_comm, or_left_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem merge_off {V : Type} (G : SimpleGraph V) (a b : V) {i j : V}
    (hi : i ≠ a) (hj : j ≠ a) : (mergeGraph G a b).Adj i j ↔ G.Adj i j := by
  exact ⟨fun h => by simpa [hi, hj] using h.2, fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem induced_edgesOn {V : Type} [Finite V] (K : SimpleGraph V)
    (D : Set V) (U : Set D) :
    (edgesOn (K.induce D) U).ncard = (edgesOn K (Subtype.val '' U)).ncard := by
  have h : Sym2.map (Subtype.val : D → V) '' edgesOn (K.induce D) U =
      edgesOn K (Subtype.val '' U) := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      constructor
      · rintro ⟨e, he, heq⟩
        rw [← heq]
        induction e using Sym2.ind with
        | h u v =>
          obtain ⟨h, hu, hv⟩ := (edge_mem ..).mp he
          exact (edge_mem ..).mpr ⟨h, ⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩⟩
      · intro he
        obtain ⟨h, ⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩⟩ := (edge_mem ..).mp he
        exact ⟨s(u,v), (edge_mem ..).mpr ⟨h,hu,hv⟩, rfl⟩
  rw [← h, (Sym2.map.injective Subtype.val_injective).injOn.ncard_image]

private theorem merge_noncolor {V : Type} [Finite V] (G : SimpleGraph V) (x y a b c : V)
    (hxy : G.Adj x y) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnab : ¬ G.Adj a b)
    (hNx : G.neighborSet x = {y,a,b,c}) (hNy : G.neighborSet y = {x,a,b,c})
    (hc : Classical.choose criticalSpec G) :
    ¬ ((mergeGraph G a b).induce ({x,y,b}ᶜ : Set V)).Colorable 4 := by
  classical
  let D : Set V := {x,y,b}ᶜ
  let a' : D := ⟨a, by simp [D, hxa.ne.symm, hab, show a ≠ y from by
    intro he; have : y ∈ G.neighborSet y := by rw [hNy, ← he]; simp
    exact G.irrefl this]⟩
  let c' : D := ⟨c, by simp [D, hxc.ne.symm, hbc.symm, show c ≠ y from by
    intro he; have : y ∈ G.neighborSet y := by rw [hNy, ← he]; simp
    exact G.irrefl this]⟩
  rintro ⟨f⟩
  let F (v : V) : Fin 4 := if h : v ∈ D then f ⟨v,h⟩ else f a'
  have hFa : F a = f a' := by simp only [F, dif_pos (show a ∈ D from a'.property)]; rfl
  have hFb : F b = f a' := by simp [F,D]
  have hFc : F c = f c' := by simp only [F, dif_pos (show c ∈ D from c'.property)]; rfl
  obtain ⟨i, hi⟩ := free_color id ({f a', f c'} : Set (Fin 4))
    (by have := Set.ncard_insert_le (f a') ({f c'} : Set (Fin 4)); simp at this; omega)
  obtain ⟨j, hj⟩ := free_color id ({i, f a', f c'} : Set (Fin 4))
    (by have h1 := Set.ncard_insert_le i ({f a', f c'} : Set (Fin 4))
        have h2 := Set.ncard_insert_le (f a') ({f c'} : Set (Fin 4))
        simp at h2
        omega)
  have havoid (k : Fin 4) (hk : f a' ≠ k ∧ f c' ≠ k) :
      ∀ v ∈ ({a,b,c} : Set V), k ≠ F v := by
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hFa.trans_ne hk.1).symm
    · exact (hFb.trans_ne hk.1).symm
    · exact (hFc.trans_ne hk.2).symm
  let g (v : V) := if v = x then i else if v = y then j else F v
  have hi' := havoid i ⟨hi _ (by simp), hi _ (by simp)⟩
  have hj' := havoid j ⟨hj _ (by simp), hj _ (by simp)⟩
  have hij : i ≠ j := hj i (by simp)
  have hx_valid (v : V) (hv : G.Adj x v) : g x ≠ g v := by
    by_cases he : v = y
    · subst v
      simpa [g, hxy.ne.symm] using hij
    have hmem : v ∈ ({a,b,c} : Set V) := by
      have h : v ∈ G.neighborSet x := hv
      simpa [hNx, he] using h
    simpa [g, hv.ne.symm, he] using hi' v hmem
  have hy_valid (v : V) (hv : G.Adj y v) : g y ≠ g v := by
    by_cases he : v = x
    · subst v
      simpa [g, hxy.ne.symm] using hij.symm
    have hmem : v ∈ ({a,b,c} : Set V) := by
      have h : v ∈ G.neighborSet y := hv
      simpa [hNy, he] using h
    simpa [g, hv.ne.symm, he, hxy.ne.symm] using hj' v hmem
  have h_b (v : V) (hv : v ∈ D) (h : G.Adj b v) : F b ≠ F v := by
    have hva : v ≠ a := fun he => hnab (he ▸ h.symm)
    rw [hFb, show F v = f ⟨v,hv⟩ by simp [F,hv]]
    exact f.valid (show ((mergeGraph G a b).induce D).Adj a' ⟨v,hv⟩ from
      ⟨hva.symm, Or.inr (Or.inl ⟨rfl,h⟩)⟩)
  apply (Classical.choose_spec criticalSpec ▸ hc).1
  refine ⟨SimpleGraph.Coloring.mk g ?_⟩
  intro u v huv
  by_cases hux : u = x
  · subst u
    exact hx_valid v huv
  by_cases hvx : v = x
  · subst v
    exact (hx_valid u huv.symm).symm
  by_cases huy : u = y
  · subst u
    exact hy_valid v huv
  by_cases hvy : v = y
  · subst v
    exact (hy_valid u huv.symm).symm
  simp only [g, hux, hvx, huy, hvy, if_false]
  by_cases hub : u = b
  · subst u
    exact h_b v (by simp [D,hvx,hvy,huv.ne.symm]) huv
  by_cases hvb : v = b
  · subst v
    exact (h_b u (by simp [D,hux,huy,huv.ne]) huv.symm).symm
  have huD : u ∈ D := by simp [D,hux,huy,hub]
  have hvD : v ∈ D := by simp [D,hvx,hvy,hvb]
  simpa [F,huD,hvD] using f.valid (show ((mergeGraph G a b).induce D).Adj
    ⟨u,huD⟩ ⟨v,hvD⟩ from ⟨huv.ne,Or.inl huv⟩)

private theorem merge_edge_count {V : Type} [Finite V] (G : SimpleGraph V) (a b : V)
    (hab : a ≠ b) (hnab : ¬ G.Adj a b) (U : Set V) (ha : a ∉ U) (hb : b ∉ U) :
    (edgesOn G (insert a (insert b U))).ncard =
      (edgesOn (mergeGraph G a b) (insert a U)).ncard +
        (G.neighborSet a ∩ G.neighborSet b ∩ U).ncard := by
  let K := mergeGraph G a b
  have hK : edgesOn K U = edgesOn G U :=
    edgesOn_congr (fun u hu v hv => merge_off G a b
      (fun e => ha (e ▸ hu)) (fun e => ha (e ▸ hv)))
  have hNa : G.neighborSet a ∩ insert b U = G.neighborSet a ∩ U := by
    ext v
    by_cases hv : v = b
    · subst v
      simp [hnab]
    · simp [hv]
  have hNa' : K.neighborSet a ∩ U = (G.neighborSet a ∩ U) ∪ (G.neighborSet b ∩ U) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hadj, hvU⟩ := hv
      have hvA : v ≠ a := fun e => ha (e ▸ hvU)
      rcases hadj.2 with h | ⟨_,h⟩ | ⟨h,_⟩
      · exact Or.inl ⟨h,hvU⟩
      · exact Or.inr ⟨h,hvU⟩
      · exact (hvA h).elim
    · rintro (⟨h,hvU⟩ | ⟨h,hvU⟩)
      · exact ⟨⟨SimpleGraph.Adj.ne h, Or.inl h⟩, hvU⟩
      · exact ⟨⟨fun e => ha (e.symm ▸ hvU), Or.inr (Or.inl ⟨rfl,h⟩)⟩, hvU⟩
  have hint : (G.neighborSet a ∩ U) ∩ (G.neighborSet b ∩ U) =
      G.neighborSet a ∩ G.neighborSet b ∩ U := by ext; simp only [mem_inter_iff]; tauto
  rw [edgesOn_insert G _ a (by simp [hab,ha]), edgesOn_insert G U b hb,
    edgesOn_insert _ U a ha, hNa, hNa', hK]
  have hh := Set.ncard_union_add_ncard_inter (G.neighborSet a ∩ U) (G.neighborSet b ∩ U)
  rw [hint] at hh
  omega

private theorem four_clique {V : Type} (G : SimpleGraph V) {x y a b : V}
    (hxy : G.Adj x y) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hab : G.Adj a b) :
    G.IsClique ({x,y,a,b} : Set V) := by
  rw [SimpleGraph.IsClique]
  simp [Set.pairwise_insert_of_symm, hxy, hxa, hxb, hya, hyb, hab]

private theorem forbid_two_neighbor_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : Classical.choose basicSpec G) {x y a b c : V}
    (hxy : G.Adj x y) (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hyc : G.Adj y c)
    (hbc : b ≠ c) (hab : G.Adj a b) (hac : G.Adj a c) : False := by
  have h4 : ({x,y,a,b} : Set V).ncard = 4 := by
    simp [Set.ncard_insert_of_notMem, hxy.ne, hxa.ne, hxb.ne, hya.ne, hyb.ne, hab.ne]
  have hv : c ∉ ({x,y,a,b} : Set V) := by simp [hxc.ne.symm, hyc.ne.symm, hac.ne.symm, hbc.symm]
  have h2 := at_most_two G hb (four_clique G hxy hxa hxb hya hyb hab) h4 hv
  have hi : ({x,y,a} : Set V) ⊆ G.neighborSet c ∩ ({x,y,a,b} : Set V) := by
    intro i hi
    simp only [mem_insert_iff, mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨hxc.symm, by simp⟩
    · exact ⟨hyc.symm, by simp⟩
    · exact ⟨hac.symm, by simp⟩
  have hh := Set.ncard_le_ncard hi
  have h3 : ({x,y,a} : Set V).ncard = 3 := by
    simp [Set.ncard_insert_of_notMem, hxy.ne, hxa.ne, hya.ne]
  omega

private theorem order_neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : Classical.choose basicSpec G) (x y : V) (hxy : G.Adj x y)
    (hx : (G.neighborSet x).ncard = 4) (ht : closed G x = closed G y) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.neighborSet x = {y,a,b,c} ∧ G.neighborSet y = {x,a,b,c} ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧
      (G.Adj b c ∨ ¬ Classical.choose inFourSpec G x) := by
  have hthree : (G.neighborSet x \ {y}).ncard = 3 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show y ∈ G.neighborSet x from hxy), hx]
  obtain ⟨a,b,c,hab,hac,hbc,hS⟩ := Set.ncard_eq_three.mp hthree
  have hNx : G.neighborSet x = {y,a,b,c} := by
    rw [← hS, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (show y ∈ G.neighborSet x from hxy)]
  have ha : G.Adj x a := by change a ∈ G.neighborSet x; rw [hNx]; simp
  have hb' : G.Adj x b := by change b ∈ G.neighborSet x; rw [hNx]; simp
  have hc : G.Adj x c := by change c ∈ G.neighborSet x; rw [hNx]; simp
  have hNy : G.neighborSet y = {x,a,b,c} := by
    have hclosed : closed G y = ({x,y,a,b,c} : Set V) := by rw [← ht]; simp only [closed,hNx]
    have he : G.neighborSet y = closed G y \ {y} := by
      ext w
      by_cases hw : w = y
      · simp [hw]
      · simp [closed,hw]
    have hay : a ≠ y := by
      have h : a ∈ G.neighborSet x \ {y} := by rw [hS]; simp
      exact h.2
    have hby : b ≠ y := by
      have h : b ∈ G.neighborSet x \ {y} := by rw [hS]; simp
      exact h.2
    have hcy : c ≠ y := by
      have h : c ∈ G.neighborSet x \ {y} := by rw [hS]; simp
      exact h.2
    rw [he,hclosed]
    ext w
    by_cases hw : w = y
    · subst w
      simp [hxy.ne.symm, hay.symm, hby.symm, hcy.symm]
    · simp [hw]
  have hya : G.Adj y a := by change a ∈ G.neighborSet y; rw [hNy]; simp
  have hyb : G.Adj y b := by change b ∈ G.neighborSet y; rw [hNy]; simp
  have hyc : G.Adj y c := by change c ∈ G.neighborSet y; rw [hNy]; simp
  by_cases hab' : G.Adj a b
  · have hnac (h : G.Adj a c) := forbid_two_neighbor_edges G hb hxy ha hb' hc hya hyb hyc hbc hab' h
    have hnbc (h : G.Adj b c) := forbid_two_neighbor_edges G hb hxy hb' ha hc hyb hya hyc hac hab'.symm h
    exact ⟨c,a,b,hac.symm,hbc.symm,hab,
      by rw [hNx]; ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
      by rw [hNy]; ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
      fun h => hnac h.symm, fun h => hnbc h.symm, Or.inl hab'⟩
  by_cases hac' : G.Adj a c
  · have hnbc (h : G.Adj b c) := forbid_two_neighbor_edges G hb hxy hc ha hb' hyc hya hyb hab hac'.symm h.symm
    exact ⟨b,a,c,hab.symm,hbc,hac,
      by rw [hNx]; ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
      by rw [hNy]; ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto,
      fun h => hab' h.symm, hnbc, Or.inl hac'⟩
  by_cases hbc' : G.Adj b c
  · exact ⟨a,b,c,hab,hac,hbc,hNx,hNy,hab',hac',Or.inl hbc'⟩
  refine ⟨a,b,c,hab,hac,hbc,hNx,hNy,hab',hac',Or.inr ?_⟩
  rw [Classical.choose_spec inFourSpec]
  rintro ⟨Q,hQ,hQ4,hxQ⟩
  let W : Set V := (Q : Set V) \ {x,y}
  have hW : 2 ≤ W.ncard := by
    have h1 := Set.ncard_le_ncard_sdiff_add_ncard (Q : Set V) ({x,y} : Set V) (Set.toFinite _)
    have h2 := Set.ncard_le_ncard (inter_subset_right : (Q : Set V) ∩ {x,y} ⊆ _)
    rw [Set.ncard_pair hxy.ne] at h2
    rw [Set.ncard_coe_finset, hQ4, Set.ncard_pair hxy.ne] at h1
    change 2 ≤ ((Q : Set V) \ {x,y}).ncard
    omega
  have hsub : W ⊆ ({a,b,c} : Set V) := by
    intro w hw
    have hmem := clique_in_closed hQ hxQ hw.1
    have hxwy : w ≠ x ∧ w ≠ y := by simpa using hw.2
    simpa [closed,hNx,hxwy.1,hxwy.2] using hmem
  have hi : W.Subsingleton := by
    intro i hi j hj
    by_contra hne
    have h := hQ hi.1 hj.1 hne
    have hai := hsub hi
    have haj := hsub hj
    simp only [mem_insert_iff, mem_singleton_iff] at hai haj
    rcases hai with rfl | rfl | rfl <;> rcases haj with rfl | rfl | rfl <;>
      first | exact hne rfl | exact hab' h | exact hab' h.symm | exact hac' h |
        exact hac' h.symm | exact hbc' h | exact hbc' h.symm
  have hle := Set.ncard_le_one_iff_subsingleton.mpr hi
  omega

private theorem star_pair_count {V : Type} [Finite V] (G : SimpleGraph V) (x y a b c : V)
    (hNx : G.neighborSet x = {y,a,b,c}) (hNy : G.neighborSet y = {x,a,b,c})
    (hxy : x ≠ y) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (U : Set V) (ha : a ∉ U) (hb : b ∉ U) (hx : x ∉ U) (hy : y ∉ U) :
    (G.neighborSet y ∩ insert a (insert b U)).ncard +
      (G.neighborSet x ∩ insert y (insert a (insert b U))).ncard =
      5 + 2 * (({c} : Set V) ∩ U).ncard := by
  have h1 : G.neighborSet y ∩ insert a (insert b U) = insert a (insert b ({c} ∩ U)) := by
    rw [hNy]
    ext w
    simp only [mem_insert_iff, mem_inter_iff, mem_singleton_iff]
    by_cases hwa : w = a
    · simp [hwa]
    by_cases hwb : w = b
    · simp [hwb]
    by_cases hwx : w = x
    · simp [hwx, hx, hwa, hwb]
    tauto
  have h2 : G.neighborSet x ∩ insert y (insert a (insert b U)) =
      insert y (insert a (insert b ({c} ∩ U))) := by
    rw [hNx]
    ext w
    simp only [mem_insert_iff, mem_inter_iff, mem_singleton_iff]
    tauto
  have h3 : a ∉ insert b (({c} : Set V) ∩ U) := by simp [hab,hac]
  have h4 : b ∉ ({c} : Set V) ∩ U := by simp [hbc]
  have h5 : y ∉ insert a (insert b (({c} : Set V) ∩ U)) := by simp [hya,hyb,hyc]
  rw [h1,h2, Set.ncard_insert_of_notMem h5, Set.ncard_insert_of_notMem h3,
    Set.ncard_insert_of_notMem h4]
  omega

private theorem merged_degree {V : Type} [Fintype V] (G : SimpleGraph V) (x y a b c : V)
    (hNx : G.neighborSet x = {y,a,b,c}) (hNy : G.neighborSet y = {x,a,b,c})
    (ha : a ∈ ({x,y,b}ᶜ : Set V)) (hn : ∀ w, G.Adj a w → G.Adj b w → w = x ∨ w = y)
    (q : ({x,y,b}ᶜ : Set V)) (hqa : (q : V) ≠ a) (hqc : (q : V) ≠ c) :
    (G.neighborSet q).ncard ≤ (((mergeGraph G a b).induce ({x,y,b}ᶜ : Set V)).neighborSet q).ncard := by
  classical
  let D : Set V := {x,y,b}ᶜ
  let K := mergeGraph G a b
  have hp : (q : V) ≠ x ∧ (q : V) ≠ y ∧ (q : V) ≠ b := by
    have hh : (q : V) ∈ D := q.property
    simp only [D,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hh
    exact hh
  have hqx : ¬ G.Adj (q : V) x := by
    intro h
    have hh : (q : V) ∈ G.neighborSet x := h.symm
    simpa [hNx,hp.2.1,hqa,hp.2.2,hqc] using hh
  have hqy : ¬ G.Adj (q : V) y := by
    intro h
    have hh : (q : V) ∈ G.neighborSet y := h.symm
    simpa [hNy,hp.1,hqa,hp.2.2,hqc] using hh
  let f (w : V) := if w = b then a else w
  have hf : ∀ w ∈ G.neighborSet q, f w ∈ K.neighborSet q ∩ D := by
    intro w hw
    by_cases hwb : w = b
    · subst w
      simp only [f, if_pos rfl, if_true]
      exact ⟨
          (show K.Adj q a from ⟨hqa, Or.inr (Or.inr ⟨rfl,hw⟩)⟩), ha⟩
    have hwx : w ≠ x := fun h => hqx (h ▸ hw)
    have hwy : w ≠ y := fun h => hqy (h ▸ hw)
    exact ⟨by simpa [f,hwb] using (show K.Adj q w from ⟨SimpleGraph.Adj.ne hw,Or.inl hw⟩),
      by simp [f,D,hwx,hwy,hwb]⟩
  have hinj : Set.InjOn f (G.neighborSet q) := by
    intro u hu v hv huv
    by_cases hub : u = b <;> by_cases hvb : v = b
    · exact hub.trans hvb.symm
    · subst u
      have hea : a = v := by simpa [f,hvb] using huv
      have hh := hn q (hea.symm ▸ (show G.Adj v q from G.adj_symm hv)) (G.adj_symm hu)
      exact (hh.elim hp.1 hp.2.1).elim
    · subst v
      have hea : u = a := by simpa [f,hub] using huv
      have hh := hn q (hea ▸ (show G.Adj u q from G.adj_symm hu)) (G.adj_symm hv)
      exact (hh.elim hp.1 hp.2.1).elim
    · simpa [f,hub,hvb] using huv
  have he : Subtype.val '' ((K.induce D).neighborSet q) = K.neighborSet q ∩ D := by
    ext w; exact ⟨by rintro ⟨u,hu,rfl⟩; exact ⟨hu,u.property⟩,
      fun h => ⟨⟨w,h.2⟩,h.1,rfl⟩⟩
  have hle := Set.ncard_le_ncard_of_injOn f hf hinj
  rwa [← he, Subtype.val_injective.injOn.ncard_image] at hle

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H4_R1.H3 := by
  classical
  intro hd _hBounds _hSplits hOre V _ G hm hb hp hBig
  have hb0 := hb
  rw [Classical.choose_spec basicSpec] at hb
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hm
  have hc := hm.1.1
  have hbad := hm.1.2.2
  rw [Classical.choose_spec singletonClustersSpec]
  simp only [Classical.choose_spec degreeSpec]
  intro x hx
  change (cluster G x).ncard = 1
  have hxC : x ∈ cluster G x := mem_cluster.mpr ⟨hx,rfl⟩
  have hpos := (show (cluster G x).Nonempty from ⟨x, hxC⟩).ncard_pos
  have hmax := hb.2.2.2.2.2.1 x (by simpa only [Classical.choose_spec degreeSpec] using hx)
  change (cluster G x).ncard ≤ 2 at hmax
  by_contra hne
  have hCx : (cluster G x).ncard = 2 := by omega
  obtain ⟨y, hyC, hyx⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < (cluster G x).ncard by omega) x
  have htw := (mem_cluster.mp hyC).2.symm
  have hxy := closed_adj hyx.symm htw
  have hpair : cluster G x = {x,y} := by
    symm
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · intro w hw
      rcases mem_insert_iff.mp hw with rfl | he
      · exact hxC
      · exact (show w = y from he) ▸ hyC
    · rw [Set.ncard_pair hxy.ne, hCx]
  obtain ⟨a,b,c,hab,hac,hbc,hNx,hNy,hnab,hnac,hCase⟩ :=
    order_neighbors G hb0 x y hxy hx htw
  have hxa : G.Adj x a := by change a ∈ G.neighborSet x; rw [hNx]; simp
  have hxb : G.Adj x b := by change b ∈ G.neighborSet x; rw [hNx]; simp
  have hxc : G.Adj x c := by change c ∈ G.neighborSet x; rw [hNx]; simp
  have hya : G.Adj y a := by change a ∈ G.neighborSet y; rw [hNy]; simp
  have hyb : G.Adj y b := by change b ∈ G.neighborSet y; rw [hNy]; simp
  have hyc : G.Adj y c := by change c ∈ G.neighborSet y; rw [hNy]; simp
  have hc6 : 6 ≤ (G.neighborSet c).ncard := by
    rw [Classical.choose_spec clusterDegreesSpec] at hBig
    have h := hBig x (by simpa [Classical.choose_spec degreeSpec] using hx) (by rw [← cluster,hCx])
      c ⟨hxc, by rw [← cluster,hpair]; simp [hxc.ne.symm,hyc.ne.symm]⟩ (by
        rcases hCase with hbc' | hn
        · right
          refine ⟨{x,y,b,c}, ?_, ?_, by simp, by simp⟩
          · simpa using four_clique G hxy hxb hxc hyb hyc hbc'
          · simp [Finset.card_insert_of_notMem, hxy.ne, hxb.ne, hxc.ne, hyb.ne, hyc.ne,hbc]
        · exact Or.inl hn)
    simp only [Classical.choose_spec degreeSpec] at h
    change 4 + (cluster G x).ncard ≤ _ at h
    omega
  let D : Set V := {x,y,b}ᶜ
  let K := mergeGraph G a b
  let J := K.induce D
  letI : Fintype D := Fintype.ofFinite _
  have haD : a ∈ D := by simp [D,hxa.ne.symm,hya.ne.symm,hab]
  let a' : D := ⟨a,haD⟩
  have hnJ := merge_noncolor G x y a b c hxy hxa hxb hxc hab hac hbc hnab hNx hNy hc
  obtain ⟨T,hT⟩ := critical_witness J hnJ
  have haT : a' ∈ T.verts := by
    by_contra ha'
    let f : T.coe →g G.induce ({x}ᶜ : Set V) :=
      { toFun := fun w => ⟨(w.val : V), fun e => (show (w.val : V) ≠ x from by
            have this : (w.val : V) ∈ D := w.val.property
            simp only [D,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at this
            exact this.1) e⟩
        map_rel' := by
          intro u v huv
          have hu : (u.val : V) ≠ a := fun e => ha' ((Subtype.ext e : u.val = a') ▸ u.property)
          have hv : (v.val : V) ≠ a := fun e => ha' ((Subtype.ext e : v.val = a') ▸ v.property)
          exact (merge_off G a b hu hv).mp (T.adj_sub huv) }
    exact (Classical.choose_spec criticalSpec ▸ hT).1 ((proper_color G _ (by simp) hc).of_hom f)
  let S : Set V := Subtype.val '' T.verts
  let U := S \ {a}
  let W : Set V := insert x (insert y (insert a (insert b U)))
  have hS : S ⊆ D := by rintro _ ⟨u,hu,rfl⟩; exact u.property
  have haS : a ∈ S := ⟨a',haT,rfl⟩
  have hSU : insert a U = S := by simp [U, Set.insert_sdiff_singleton, Set.insert_eq_of_mem haS]
  have hxU : x ∉ U := fun h => (show x ∉ D by simp [D]) (hS h.1)
  have hyU : y ∉ U := fun h => (show y ∉ D by simp [D]) (hS h.1)
  have hbU : b ∉ U := fun h => (show b ∉ D by simp [D]) (hS h.1)
  have haU : a ∉ U := by simp [U]
  have habU : a ∉ insert b U := by simp [hab,haU]
  have hyaU : y ∉ insert a (insert b U) := by simp [hya.ne,hyb.ne,hyU]
  have hxyU : x ∉ insert y (insert a (insert b U)) := by simp [hxy.ne,hxa.ne,hxb.ne,hxU]
  letI : Fintype T.verts := Fintype.ofFinite _
  have hST : S.ncard = Fintype.card T.verts := by
    change (Subtype.val '' T.verts).ncard = _
    rw [Subtype.val_injective.injOn.ncard_image, Set.fintypeCard_eq_ncard]
  have hWT : W.ncard = Fintype.card T.verts + 3 := by
    have hs : S.ncard = U.ncard + 1 := by rw [← hSU, Set.ncard_insert_of_notMem haU]
    change (insert x (insert y (insert a (insert b U)))).ncard = _
    rw [Set.ncard_insert_of_notMem hxyU, Set.ncard_insert_of_notMem hyaU,
      Set.ncard_insert_of_notMem habU, Set.ncard_insert_of_notMem hbU]
    omega
  have hNT : Fintype.card T.verts < Fintype.card V := by
    have h := Set.ncard_le_card W
    rw [Nat.card_eq_fintype_card] at h
    omega
  have hden := (Classical.choose_spec densitySpec ▸ hd) _ T.coe (Or.inl hT)
  have hrel : (edgesOn J T.verts).ncard = (edgesOn K S).ncard := induced_edgesOn K D _
  have heT := Set.ncard_le_ncard (sub_edges_le T)
  rw [sub_edges_card, hrel] at heT
  let M := G.neighborSet a ∩ G.neighborSet b ∩ U
  let A : Set V := ({c} : Set V) ∩ U
  -- Undo the merge, then restore the two degree-four vertices.
  have heW : (edgesOn G W).ncard = (edgesOn K S).ncard + M.ncard + 5 + 2 * A.ncard := by
    have h1 := star_pair_count G x y a b c hNx hNy hxy.ne hab hac hbc hya.ne hyb.ne hyc.ne
      U haU hbU hxU hyU
    have h2 := merge_edge_count G a b hab hnab U haU hbU
    rw [hSU] at h2
    change _ = (edgesOn K S).ncard + _ at h2
    change (edgesOn G (insert x (insert y (insert a (insert b U))))).ncard = _
    rw [edgesOn_insert G _ _ hxyU, edgesOn_insert G _ _ hyaU, h2]
    change _ = _ + (G.neighborSet a ∩ G.neighborSet b ∩ U).ncard + 5 + 2 * (({c} : Set V) ∩ U).ncard
    omega
  have hrhoW : Classical.choose rhoSpec G W =
      18 * (Fintype.card T.verts : ℤ) - 8 * ((edgesOn K S).ncard : ℤ) +
      14 - 8 * (M.ncard : ℤ) - 16 * (A.ncard : ℤ) := by
    simp only [Classical.choose_spec rhoSpec, ← edgesOn_card, hWT, heW, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hW5 : 5 ≤ W.ncard := by have hh := critical_size T.coe hT; omega
  -- The two cases are distinguished by whether the lifted set contains c.
  have hWfull : W = univ := by
    by_cases hcU : c ∈ U
    · have hA : A.ncard = 1 := by
        change (({c} : Set V) ∩ U).ncard = 1
        rw [inter_eq_left.mpr (Set.singleton_subset_iff.mpr hcU), Set.ncard_singleton]
      by_contra hw
      have hl := hb.2.2.1 W (Set.nonempty_of_ncard_ne_zero (by omega)) hw
      rw [rho_univ] at hl
      omega
    · have hcW : c ∉ W := by simp [W,hxc.ne.symm,hyc.ne.symm,hac.symm,hbc.symm,hcU]
      have hWsmall : Classical.choose rhoSpec G W ≤ 24 := by omega
      by_cases hs : W.ncard + 2 ≤ Fintype.card V
      · have h := (Classical.choose_spec strongPotentialSpec ▸ hp) W (by
          rw [Classical.choose_spec sideSpec]; exact ⟨by omega,hs⟩)
        have hh := (h.2.1 (le_antisymm hWsmall h.1)).1
        omega
      · rw [full_of_large W c hcW (by omega)] at hWsmall
        have h := proper_delete_rho G c hbad
        omega
  have hcU : c ∈ U := by
    have hcW : c ∈ W := hWfull ▸ mem_univ _
    simpa [W,hxc.ne.symm,hyc.ne.symm,hac.symm,hbc.symm] using hcW
  have hA : A.ncard = 1 := by
        change (({c} : Set V) ∩ U).ncard = 1
        rw [inter_eq_left.mpr (Set.singleton_subset_iff.mpr hcU), Set.ncard_singleton]
  have hrhoG : 5 ≤ Classical.choose rhoSpec G W := by rw [hWfull,rho_univ]; omega
  have hM : M.ncard = 0 := by omega
  have hNoCommon (w : V) (haw : G.Adj a w) (hbw : G.Adj b w) : w = x ∨ w = y := by
    by_contra hn
    push Not at hn
    have hwa : w ≠ a := haw.ne.symm
    have hwb : w ≠ b := hbw.ne.symm
    have hwW : w ∈ W := hWfull ▸ mem_univ _
    have hwU : w ∈ U := by simpa [W,hn.1,hn.2,hwa,hwb] using hwW
    have hpos := (show M.Nonempty from ⟨w,⟨haw,hbw⟩,hwU⟩).ncard_pos
    omega
  have hSTfull : T.verts = univ := by
    apply eq_univ_of_forall
    intro w
    by_cases hw : (w : V) = a
    · exact (show w = a' from Subtype.ext hw).symm ▸ haT
    have hp : (w : V) ≠ x ∧ (w : V) ≠ y ∧ (w : V) ≠ b := by
      have hh : (w : V) ∈ D := w.property
      simp only [D,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hh
      exact hh
    have hwW : (w : V) ∈ W := hWfull ▸ mem_univ _
    have hwU : (w : V) ∈ U := by simpa [W, hp.1,hp.2.1,hw,hp.2.2] using hwW
    obtain ⟨v,hv,he⟩ := hwU.1
    exact (Subtype.ext he : v = w) ▸ hv
  have hTop : T = ⊤ := by
    apply sub_eq_top T hSTfull
    have htSub : T.edgeSet ⊆ J.edgeSet := fun _ h => (sub_edges_le T h).1
    by_contra hh
    have hlt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne htSub hh)
    have he' : (edgesOn J T.verts).ncard = J.edgeSet.ncard := by
      have he : edgesOn J univ = J.edgeSet := by ext; simp [edgesOn]
      exact (congrArg (fun Q => (edgesOn J Q).ncard) hSTfull).trans (congrArg Set.ncard he)
    rw [sub_edges_card, ← he', hrel] at hlt
    omega
  have horeJ : Classical.choose oreSpec J := by
    by_contra h
    have hcrit := critical_of_top (hTop ▸ hT)
    have hjV : Fintype.card T.verts = Fintype.card D := by
      rw [Set.fintypeCard_eq_ncard]
      exact (congrArg Set.ncard hSTfull).trans (by simp [Nat.card_eq_fintype_card])
    have hjE : T.coe.edgeSet.ncard = J.edgeSet.ncard := by
      rw [← sub_edges_card]
      have he : T.edgeSet = J.edgeSet := by rw [hTop]; rfl
      rw [he]
    have hjSmall : Classical.choose lexSpec (Classical.choose keySpec J) (Classical.choose keySpec G) := by
      simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec, Prod.lex_iff]
      exact Or.inl (hjV ▸ hNT)
    have hnot := hm.2 _ J hjSmall
    have he' : (edgesOn J T.verts).ncard = J.edgeSet.ncard := by
      have he : edgesOn J univ = J.edgeSet := by ext; simp [edgesOn]
      exact (congrArg (fun Q => (edgesOn J Q).ncard) hSTfull).trans (congrArg Set.ncard he)
    rw [hrel, ← hjE] at he'
    exact hnot ⟨hcrit,h,by omega⟩
  -- The Ore clique certificate applies directly with the merged vertex excluded.
  rw [Classical.choose_spec oreCliqueSpec] at hOre
  obtain ⟨Q,hQj,hQ4,haQ,hQd,_⟩ := hOre D J horeJ a' (by
    intro P haP hP
    let I : Set V := Subtype.val '' P
    have hPa : a ∉ I := by
      rintro ⟨w,hw,he⟩
      exact haP ((Subtype.ext he : w = a') ▸ hw)
    have hPx : x ∉ I := by
      rintro ⟨w,hw,he⟩
      have hh : (w : V) ∈ D := w.property
      simp only [D,mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hh
      exact hh.1 he
    have hnI : I.ncard = P.ncard := Subtype.val_injective.injOn.ncard_image
    have hE : edgesOn K I = edgesOn G I :=
      edgesOn_congr (fun i hi j hj => merge_off G a b (fun e => hPa (e ▸ hi)) (fun e => hPa (e ▸ hj)))
    have he := induced_edgesOn K D P
    change (edgesOn J P).ncard = (edgesOn K I).ncard at he
    have hEq : Classical.choose rhoSpec J P = Classical.choose rhoSpec G I := by
      simp only [Classical.choose_spec rhoSpec, ← edgesOn_card, he, hE, hnI]
    rw [hEq]
    exact rho_avoid hbad hp (by omega) I hPx (by omega))
  let QG : Finset V := Q.map ⟨Subtype.val,Subtype.val_injective⟩
  have hQG4 : QG.card = 4 := by simp [QG,hQ4]
  have hQlift (v : V) (hv : v ∈ QG) : ∃ w : D, w ∈ Q ∧ (w : V) = v := by
    simpa only [QG, Finset.mem_map, Function.Embedding.coeFn_mk] using hv
  have hQa (w : D) (hw : w ∈ Q) : (w : V) ≠ a := fun e =>
    haQ ((Subtype.ext e : w = a') ▸ hw)
  have hQG : G.IsClique (QG : Set V) := by
    intro i hi j hj hij
    obtain ⟨u,hu,rfl⟩ := hQlift i hi
    obtain ⟨v,hv,rfl⟩ := hQlift j hj
    exact (merge_off G a b (hQa u hu) (hQa v hv)).mp
      (hQj hu hv (fun e => hij (congrArg Subtype.val e)))
  have hl : (QG : Set V) \ {c} ⊆ {v ∈ (QG : Set V) | (G.neighborSet v).ncard = 4} := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := hQlift v hv.1
    have hh := merged_degree G x y a b c hNx hNy haD hNoCommon w (hQa w hw) hv.2
    change (G.neighborSet w).ncard ≤ (J.neighborSet w).ncard at hh
    have hs := hQd w hw
    have hs' := hb.1 (w : V)
    simp only [Classical.choose_spec degreeSpec] at hs hs'
    exact ⟨hv.1,by omega⟩
  have h3 : 3 ≤ ({v ∈ (QG : Set V) | (G.neighborSet v).ncard = 4} : Set V).ncard := by
    have h := Set.ncard_le_ncard hl
    have h' := Set.ncard_le_ncard_sdiff_add_ncard (QG : Set V) ({c} : Set V) (Set.toFinite _)
    rw [Set.ncard_coe_finset, hQG4, Set.ncard_singleton] at h'
    omega
  obtain ⟨z,hz,hz4⟩ : ({v ∈ (QG : Set V) | (G.neighborSet v).ncard = 4} : Set V).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hC := hb.2.2.2.2.2.2.1 QG hQG hQG4 z hz (by simpa only [Classical.choose_spec degreeSpec] using hz4)
  have hC2 := hb.2.2.2.2.2.1 z (by simpa only [Classical.choose_spec degreeSpec] using hz4)
  rw [hC] at hC2
  simp only [Classical.choose_spec degreeSpec] at hC2
  omega
