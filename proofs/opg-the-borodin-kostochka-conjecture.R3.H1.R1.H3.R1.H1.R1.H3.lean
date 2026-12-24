import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1

open Set SimpleGraph
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

namespace BK5


private abbrev Ore {V : Type} (G : SimpleGraph V) := Classical.choose oreSpec G
private noncomputable abbrev rho {V : Type} (G : SimpleGraph V) (U : Set V) : ℤ :=
  18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
private abbrev del {V : Type} (G : SimpleGraph V) (x y : V) :=
  G \ SimpleGraph.fromEdgeSet {s(x,y)}

private theorem del_adj {V : Type} (G : SimpleGraph V) {x y a b : V} :
    (del G x y).Adj a b ↔ G.Adj a b ∧ s(a,b) ≠ s(x,y) := by
  simp only [del, sdiff_adj, fromEdgeSet_adj, mem_singleton_iff]
  exact ⟨fun ⟨h, hn⟩ => ⟨h, fun he => hn ⟨he, h.ne⟩⟩,
    fun ⟨h, hn⟩ => ⟨h, fun he => hn he.1⟩⟩

private theorem rho_image {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f) (U : Set V)
    (h : ∀ a ∈ U, ∀ b ∈ U, H.Adj (f a) (f b) ↔ G.Adj a b) :
    rho H (f '' U) = rho G U := by
  let e : U ≃ ↥(f '' U) := Equiv.ofBijective
    (fun a => ⟨f a, mem_image_of_mem f a.property⟩)
    ⟨fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)), by
      rintro ⟨b, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩⟩
  let i : G.induce U ≃g H.induce (f '' U) :=
    ⟨e, fun {a b} => h a a.property b b.property⟩
  unfold rho
  rw [ncard_image_of_injective _ hf, ncard_congr' i.mapEdgeSet]

private theorem rho_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    rho G univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  let i : G.induce univ ≃g G :=
    ⟨Equiv.Set.univ V, fun {_ _} => Iff.rfl⟩
  unfold rho
  rw [ncard_univ, Nat.card_eq_fintype_card, ncard_congr' i.mapEdgeSet]

private theorem del_edges {V : Type} (G : SimpleGraph V) (x y : V) :
    (del G x y).edgeSet = G.edgeSet \ {s(x,y)} := by
  ext p
  induction p using Sym2.ind with
  | h a b => exact del_adj G

private theorem rho_del_univ {V : Type} [Fintype V] (G : SimpleGraph V) {x y : V}
    (h : G.Adj x y) : rho (del G x y) univ = rho G univ + 8 := by
  rw [rho_univ, rho_univ, del_edges]
  have hc := ncard_sdiff_singleton_add_one (show s(x,y) ∈ G.edgeSet from h)
  omega

private theorem ore_rho18 {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) (U : Set V)
    (hn : U.Nonempty) (hp : U ≠ univ) : 18 ≤ rho G U := by
  rw [Classical.choose_spec oreBoundsSpec] at bound
  have ht := (bound V G U ho).2 hn hp
  unfold rho
  omega

private theorem ore_rho10 {V : Type} [Fintype V] (G : SimpleGraph V)
    (bound : Classical.choose oreBoundsSpec) (ho : Ore G) : rho G univ = 10 := by
  rw [Classical.choose_spec oreBoundsSpec] at bound
  have ht := (bound V G univ ho).1
  rw [rho_univ]
  omega

private abbrev add {V : Type} (G : SimpleGraph V) (a b : V) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a,b)}

private abbrev internal {V : Type} (G : SimpleGraph V) (U : Set V) :=
  G.edgeSet ∩ U.sym2

private theorem internal_card {V : Type} (G : SimpleGraph V) (U : Set V) :
    (internal G U).ncard = (G.induce U).edgeSet.ncard := by
  have h : Sym2.map (Subtype.val : U → V) '' (G.induce U).edgeSet = internal G U := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      constructor
      · rintro ⟨p, hp, he⟩
        induction p using Sym2.ind with
        | h c d =>
          rw [Sym2.map_mk] at he
          rw [← he]
          exact ⟨hp, c.property, d.property⟩
      · rintro ⟨hab, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [← h, ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private theorem rho_mono {V : Type} [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (U : Set V) :
    rho H U ≤ rho G U := by
  have c : (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard :=
    ncard_le_ncard (edgeSet_subset_edgeSet.mpr (fun _ _ ha => h ha))
  unfold rho
  omega

private theorem rho_add {V : Type} [Finite V] (G : SimpleGraph V) (x y : V) (U : Set V) :
    rho G U - 8 ≤ rho (add G x y) U := by
  have h : internal (add G x y) U ⊆ insert s(x,y) (internal G U) := by
    intro p hp
    obtain ⟨hp, hu⟩ := hp
    change p ∈ (G ⊔ fromEdgeSet {s(x,y)}).edgeSet at hp
    rw [edgeSet_sup, edgeSet_fromEdgeSet] at hp
    exact hp.elim (fun a => Or.inr ⟨a, hu⟩) (fun a => Or.inl a.1)
  have hc := ncard_le_ncard h
  have hi := ncard_insert_le s(x,y) (internal G U)
  rw [internal_card] at hc hi
  unfold rho
  omega

private theorem rho_one {V : Type} (G : SimpleGraph V) (U : Set V) (h : U.ncard = 1) :
    rho G U = 18 := by
  obtain ⟨u, rfl⟩ := ncard_eq_one.mp h
  rw [ncard_singleton] at h
  have H : G.induce ({u} : Set V) = ⊥ := by
    ext a b
    exact ⟨fun ha => ha.ne (Subsingleton.elim _ _), False.elim⟩
  simp [rho, H]

private theorem color_sparse (density : Classical.choose densitySpec) {V : Type} [Fintype V]
    (G : SimpleGraph V) (h : ∀ U : Set V, U.Nonempty → 10 < rho G U) : G.Colorable 4 := by
  classical
  by_contra hn
  let noncolorable : Set G.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hTop : (⊤ : G.Subgraph) ∈ noncolorable := by
    intro hc
    exact hn (hc.of_hom ⟨fun v => ⟨v, mem_univ v⟩, fun ha => ha⟩)
  obtain ⟨T, hT, hMin⟩ := noncolorable.toFinite.exists_minimal ⟨⊤, hTop⟩
  have crit : Classical.choose criticalSpec T.coe := by
    rw [Classical.choose_spec criticalSpec]
    refine ⟨hT, ?_⟩
    intro U hU
    by_contra hNU
    let U' := U.map T.hom
    have hU' : U' ∈ noncolorable := by
      intro hCol
      apply hNU
      let f : U.coe →g U'.coe :=
        ⟨fun v => ⟨T.hom v, ⟨v, v.2, rfl⟩⟩, fun ha => ⟨_, _, ha, rfl, rfl⟩⟩
      exact hCol.of_hom f
    have hLe : U' ≤ T := (Subgraph.map_mono le_top).trans_eq T.map_hom_top
    have he := le_antisymm hLe (hMin hU' hLe)
    apply hU
    apply le_antisymm le_top
    constructor
    · intro v _
      have hv : (v : V) ∈ U'.verts := he.symm ▸ v.property
      obtain ⟨w, hw, hwv⟩ := hv
      exact (show w = v from Subtype.ext hwv) ▸ hw
    · intro a b hab
      have hh : U'.Adj a b := he.symm ▸ (show T.Adj a b from hab)
      obtain ⟨a', b', hh, ha, hb⟩ := hh
      simpa only [show a' = a from Subtype.ext ha, show b' = b from Subtype.ext hb] using hh
  let _ : Fintype T.verts := Fintype.ofFinite _
  rw [Classical.choose_spec densitySpec] at density
  have hd := density T.verts T.coe (Or.inl crit)
  have hle : T.coe ≤ G.induce T.verts := fun _ _ ha => T.adj_sub ha
  have he := ncard_le_ncard (edgeSet_subset_edgeSet.mpr hle)
  have hne : T.verts.Nonempty := by
    by_contra hn'
    have : IsEmpty T.verts := ⟨fun v => hn' ⟨v, v.property⟩⟩
    exact hT ⟨Coloring.ofIsEmpty⟩
  have hc : T.verts.ncard = Fintype.card T.verts := by
    rw [ncard_eq_toFinset_card', Set.toFinset_card]
  have ht := h T.verts hne
  unfold rho at ht
  omega

private theorem ore_induct {V : Type} (G : SimpleGraph V) (ho : Ore G)
    (P : (V : Type) → SimpleGraph V → Prop)
    (base : ∀ W (K : SimpleGraph W), (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K)
    (step : ∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      Ore A → Ore B → Ore K → P M A → P N B →
      A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
      (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
      (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
        B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K) : P V G := by
  change Classical.choose oreSpec G at ho
  rw [Classical.choose_spec oreSpec] at ho
  refine (ho (fun W K => Ore K ∧ P W K) ?_ ?_).2
  · intro W K hK
    refine ⟨?_, base W K ((Classical.choose_spec completeSpec ▸ hK).some)⟩
    change Classical.choose oreSpec K
    rw [Classical.choose_spec oreSpec]
    exact fun _ hb _ => hb W K hK
  · intro M N W A B K x y z S e ⟨oa, ha⟩ ⟨ob, hb⟩ hxy hx hy haa hbb hab
    have ok : Ore K := by
      change Classical.choose oreSpec K
      change Classical.choose oreSpec A at oa
      change Classical.choose oreSpec B at ob
      rw [Classical.choose_spec oreSpec] at oa ob ⊢
      intro Q hbase hstep
      exact hstep M N W A B K x y z S e (oa Q hbase hstep) (ob Q hbase hstep)
        hxy hx hy haa hbb hab
    exact ⟨ok, step M N W A B K x y z S e oa ob ok ha hb hxy hx hy haa hbb hab⟩

private theorem color_del_eq {V : Type} (G : SimpleGraph V) (h : ¬ G.Colorable 4) {x y : V}
    (f : (del G x y).Coloring (Fin 4)) : f x = f y := by
  by_contra hn
  apply h
  refine ⟨Coloring.mk f (fun {a b} hab => ?_)⟩
  by_cases he : s(a,b) = s(x,y)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn
    · exact fun he => hn he.symm
  · exact f.valid ((del_adj G).mpr ⟨hab, he⟩)

private theorem ore_nocolor {V : Type} (G : SimpleGraph V) (ho : Ore G) : ¬ G.Colorable 4 := by
  classical
  refine ore_induct G ho (fun _ K => ¬ K.Colorable 4) ?_ ?_
  · intro W K i ⟨f⟩
    let g : Fin 5 → Fin 4 := fun a => f (i.symm a)
    have hg : Function.Injective g := by
      intro a b he
      by_contra h
      exact f.valid (i.symm.map_rel_iff.mpr ((top_adj _ _).mpr h)) he
    have hc := Fintype.card_le_of_injective g hg
    norm_num at hc
  · intro M N W A B K x y z S e _ _ _ nA nB _ _ _ haa hbb hab ⟨f⟩
    let fa : (del A x y).Coloring (Fin 4) := Coloring.mk (fun a => f (e (.inl a)))
      (fun {a b} h => f.valid ((haa a b).mpr ((del_adj A).mp h)))
    have he := color_del_eq A nA fa
    change f (e (.inl x)) = f (e (.inl y)) at he
    let g (t : N) : Fin 4 := if ht : t = z then f (e (.inl x)) else f (e (.inr ⟨t, ht⟩))
    apply nB
    refine ⟨Coloring.mk g (fun {a b} hadj => ?_)⟩
    have center (b : N) (h : B.Adj z b) : g z ≠ g b := by
      simp only [g, dif_pos rfl, dif_neg h.ne.symm]
      by_cases hs : b ∈ S
      · exact f.valid ((hab x ⟨b, h.ne.symm⟩).mpr ⟨h, Or.inl ⟨rfl, hs⟩⟩)
      · rw [he]
        exact f.valid ((hab y ⟨b, h.ne.symm⟩).mpr ⟨h, Or.inr ⟨rfl, hs⟩⟩)
    by_cases ha : a = z
    · subst a
      exact center b hadj
    by_cases hb : b = z
    · subst b
      exact (center a hadj.symm).symm
    simp only [g, dif_neg ha, dif_neg hb]
    exact f.valid ((hbb ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj)

private theorem ore_color_del (bound : Classical.choose oreBoundsSpec)
    (density : Classical.choose densitySpec) {V : Type} [Fintype V] (G : SimpleGraph V)
    (ho : Ore G) {x y : V} (hxy : G.Adj x y) : (del G x y).Colorable 4 := by
  apply color_sparse density
  intro U hn
  by_cases he : U = univ
  · subst U
    rw [rho_del_univ G hxy, ore_rho10 G bound ho]
    norm_num
  · exact lt_of_lt_of_le (by norm_num : (10 : ℤ) < 18)
      ((ore_rho18 G bound ho U hn he).trans (rho_mono sdiff_le U))

private theorem rho_transfer_compl {M V : Type} [Fintype M] [Fintype V]
    (A : SimpleGraph M) (K : SimpleGraph V) (a : M ↪ V) (U : Set M)
    (hi : ∀ m ∉ U, ∀ n, K.Adj (a m) (a n) ↔ A.Adj m n)
    (hr : ∀ m ∉ U, ∀ v, K.Adj (a m) v → v ∈ range a)
    (ht : rho K univ = rho A univ) :
    rho K ((a '' Uᶜ)ᶜ) = rho A U := by
  let T := (a '' Uᶜ)ᶜ
  have hmem (m : M) : a m ∈ T ↔ m ∈ U := by
    simp [T, image, a.injective.eq_iff]
  have he :
      Sym2.map a '' (A.edgeSet \ internal A U) = K.edgeSet \ internal K T := by
    ext p
    induction p using Sym2.ind with
    | h v w =>
      constructor
      · rintro ⟨q, ⟨hq, hqn⟩, he⟩
        induction q using Sym2.ind with
        | h m n =>
          have hmn : A.Adj m n := hq
          have hmu : ¬ (m ∈ U ∧ n ∈ U) := fun h => hqn ⟨hq, h⟩
          have hk : K.Adj (a m) (a n) := by
            by_cases hm : m ∈ U
            · exact ((hi n (fun hn => hmu ⟨hm, hn⟩) m).mpr hmn.symm).symm
            · exact (hi m hm n).mpr hmn
          exact he ▸ ⟨hk, fun hh => hmu ⟨(hmem m).mp hh.2.1, (hmem n).mp hh.2.2⟩⟩
      · rintro ⟨hvw, hN⟩
        have hOut : v ∉ T ∨ w ∉ T := by
          by_contra hn
          push Not at hn
          exact hN ⟨hvw, hn⟩
        have out (v w : V) (hvw : K.Adj v w) (hv : v ∉ T) :
            ∃ m n, m ∉ U ∧ a m = v ∧ a n = w := by
          have hv' : v ∈ a '' Uᶜ := by simpa [T] using hv
          obtain ⟨m, hm, rfl⟩ := hv'
          obtain ⟨n, rfl⟩ := hr m hm w hvw
          exact ⟨m, n, hm, rfl, rfl⟩
        rcases hOut with hv | hw
        · obtain ⟨m, n, hm, rfl, rfl⟩ := out v w hvw hv
          exact ⟨s(m,n), ⟨(hi m hm n).mp hvw, fun hp => hm hp.2.1⟩, rfl⟩
        · obtain ⟨n, m, hn, rfl, rfl⟩ := out w v (K.adj_symm hvw) hw
          exact ⟨s(m,n), ⟨((hi n hn m).mp (K.adj_symm hvw)).symm, fun hp => hn hp.2.2⟩, rfl⟩
  have hcount := congrArg Set.ncard he
  rw [ncard_image_of_injective _ (Sym2.map.injective a.injective)] at hcount
  have ea := ncard_sdiff_add_ncard_of_subset (show internal A U ⊆ A.edgeSet from inter_subset_left)
  have ek := ncard_sdiff_add_ncard_of_subset (show internal K T ⊆ K.edgeSet from inter_subset_left)
  rw [internal_card] at ea ek
  have ca := ncard_add_ncard_compl U
  have ck := ncard_compl_add_ncard (a '' Uᶜ)
  rw [ncard_image_of_injective _ a.injective] at ck
  rw [Nat.card_eq_fintype_card] at ca ck
  rw [rho_univ, rho_univ] at ht
  change rho K T = rho A U
  change T.ncard + Uᶜ.ncard = Fintype.card V at ck
  unfold rho
  omega

private theorem paint_pair (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm (Fin 4), p a = c ∧ p b = d := by
  let q := Equiv.swap a c
  have hqa : q a = c := Equiv.swap_apply_left _ _
  have hqb : q b ≠ c := fun h => hab (q.injective (hqa.trans h.symm))
  refine ⟨q.trans (Equiv.swap (q b) d), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (q b) d (q a) = c
  rw [hqa, Equiv.swap_apply_of_ne_of_ne hqb.symm hcd]

private abbrev EdgeConclusion {V : Type} (G : SimpleGraph V) (u v w : V) :=
  ∃ f : (del G u v).Coloring (Fin 4), f w ≠ f u ∧ f u = f v

private theorem edge_base {V : Type} (G : SimpleGraph V)
    (i : G ≃g (⊤ : SimpleGraph (Fin 5))) {u v w : V} (h : G.Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : EdgeConclusion G u v w := by
  classical
  let c := i u
  let J := {t : Fin 5 // t ≠ c}
  have hc := Fintype.card_congr (Equiv.optionSubtypeNe c)
  rw [Fintype.card_option, Fintype.card_fin] at hc
  have hj : Fintype.card J = Fintype.card (Fin 4) := by
    simp [J, (show Fintype.card {t : Fin 5 // t ≠ c} = 4 by omega)]
  let j : J ≃ Fin 4 := Fintype.equivOfCardEq hj
  let f : V → Fin 4 := fun t => j (if ht : t = u then ⟨i v, fun he => h.ne.symm (i.injective he)⟩
    else ⟨i t, fun he => ht (i.injective he)⟩)
  have fu : f u = f v := by simp [f, h.ne.symm]
  have fv (a b : V) (ha : a ≠ u) (hb : b ≠ u) (hn : a ≠ b) : f a ≠ f b := by
    simp only [f, dif_neg ha, dif_neg hb, ne_eq, j.injective.eq_iff]
    exact fun he => hn (i.injective (congrArg Subtype.val he))
  refine ⟨Coloring.mk f (fun {a b} ha => ?_), ?_, fu⟩
  · have hh := (del_adj G).mp ha
    by_cases hau : a = u
    · subst a
      rw [fu]
      exact fv v b h.ne.symm hh.1.ne.symm (fun he => hh.2 (he ▸ rfl))
    by_cases hbu : b = u
    · subst b
      rw [fu]
      exact fv a v hau h.ne.symm (fun he => hh.2 (he ▸ Sym2.eq_swap))
    exact fv a b hau hbu hh.1.ne
  · change f w ≠ f u
    rw [fu]
    exact fv w v hwu h.ne.symm hwv

private def EdgeProperty {V : Type} (G : SimpleGraph V) :=
  ∀ [Fintype V], ∀ u v, G.Adj u v →
    (∀ U : Set V, U ≠ univ → 2 ≤ U.ncard → 18 < rho (del G u v) U) →
    ∀ w, w ≠ u → w ≠ v → EdgeConclusion G u v w

set_option maxHeartbeats 1000000 in
private theorem edge_ore (bound : Classical.choose oreBoundsSpec)
    (density : Classical.choose densitySpec) {V : Type} (G : SimpleGraph V) (ho : Ore G) :
    EdgeProperty G := by
  classical
  refine ore_induct G ho (fun _ K => EdgeProperty K) ?_ ?_
  · intro W K i _ u v huv _ w hwu hwv
    exact edge_base K i huv hwu hwv
  · intro M N W A B K x y z S e oa ob ok indA _ hxy hx _ haa hbb hab _ u v huv strict w hwu hwv
    let I := {n : N // n ≠ z}
    let a : M ↪ W := Function.Embedding.inl.trans e.toEmbedding
    let b : I ↪ W := Function.Embedding.inr.trans e.toEmbedding
    let _ : Fintype M := Fintype.ofInjective a a.injective
    let _ : Fintype I := Fintype.ofInjective b b.injective
    let _ : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    have ab (m : M) (n : I) : a m ≠ b n := fun he => Sum.inl_ne_inr (e.injective he)
    have cover (t : W) : (∃ m, a m = t) ∨ ∃ n, b n = t := by
      cases he : e.symm t with
      | inl m => exact Or.inl ⟨m, (e.symm_apply_eq.mp he).symm⟩
      | inr n => exact Or.inr ⟨n, (e.symm_apply_eq.mp he).symm⟩
    have rA : rho K (range a) = 18 := by
      rw [← image_univ, rho_image (del A x y) K a a.injective univ
        (fun m _ n _ => (haa m n).trans (del_adj A).symm), rho_del_univ A hxy,
        ore_rho10 A bound oa]
      norm_num
    have sizeA : 2 ≤ (range a).ncard := by
      have c := ncard_le_ncard (show ({a x, a y} : Set W) ⊆ range a from by intro t ht; simp only [mem_insert_iff, mem_singleton_iff] at ht; rcases ht with rfl | rfl <;> exact mem_range_self _)
      simpa [a.injective.ne hxy.ne] using c
    have properA : range a ≠ univ := by
      obtain ⟨n, _, hzn⟩ := hx
      intro he
      obtain ⟨m, hm⟩ := show b ⟨n, hzn.ne.symm⟩ ∈ range a from he.symm ▸ mem_univ _
      exact ab m _ hm
    have huvA : u ∈ range a ∧ v ∈ range a := by
      by_contra hn
      have hd : rho (del K u v) (range a) = rho K (range a) := by
        have he : (del K u v).induce (range a) = K.induce (range a) := by
          ext p q
          change (del K u v).Adj (p : W) q ↔ K.Adj (p : W) q
          rw [del_adj K, and_iff_left_iff_imp]
          intro _ hs
          rcases Sym2.eq_iff.mp hs with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact hn ⟨hp ▸ p.property, hq ▸ q.property⟩
          · exact hn ⟨hq ▸ q.property, hp ▸ p.property⟩
        simp only [rho, he]
      exact (not_lt_of_ge (hd.trans rA).le) (strict _ properA sizeA)
    obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩⟩ := huvA
    have huv' := (haa u' v').mp huv
    let H := del K (a u') (a v')
    let L := del A u' v'
    have aa (m n : M) : H.Adj (a m) (a n) ↔ L.Adj m n ∧ s(m,n) ≠ s(x,y) := by
      simp only [H, L, del_adj, show K.Adj (a m) (a n) ↔ _ from haa m n]
      have hm : s(a m, a n) = s(a u', a v') ↔ s(m,n) = s(u',v') :=
        ((Sym2.map.injective a.injective).eq_iff : Sym2.map a s(m,n) = Sym2.map a s(u',v') ↔ _)
      exact ⟨fun ⟨⟨ha, hxy⟩, huv⟩ => ⟨⟨ha, fun h => huv (hm.mpr h)⟩, hxy⟩,
        fun ⟨⟨ha, huv⟩, hxy⟩ => ⟨⟨ha, hxy⟩, fun h => huv (hm.mp h)⟩⟩
    have strictA (U : Set M) (hp : U ≠ univ) (hc : 2 ≤ U.ncard) : 18 < rho L U := by
      by_cases hxyU : x ∈ U ∧ y ∈ U
      · let T := (a '' Uᶜ)ᶜ
        have he : rho H T = rho L U := by
          refine rho_transfer_compl L H a U ?_ ?_ ?_
          · intro m hm n
            refine (aa m n).trans (and_iff_left ?_)
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hm hxyU.1
            · exact hm hxyU.2
          · intro m hm t ht
            rcases cover t with ⟨n, rfl⟩ | ⟨n, rfl⟩
            · exact mem_range_self _
            · have hh := ((hab m n).mp ((del_adj K).mp ht).1).2
              rcases hh with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact (hm hxyU.1).elim
              · exact (hm hxyU.2).elim
          · rw [rho_del_univ K huv, rho_del_univ A huv'.1,
              ore_rho10 K bound ok, ore_rho10 A bound oa]
        rw [← he]
        apply strict
        · obtain ⟨m, hm⟩ := (ssubset_univ_iff_nonempty_compl.mp (ssubset_univ_iff.mpr hp))
          exact fun he => (show a m ∈ T from he.symm ▸ mem_univ _) (mem_image_of_mem a hm)
        · rw [← ncard_image_of_injective U a.injective] at hc
          exact hc.trans (ncard_le_ncard (by
            rintro _ ⟨m, hm, rfl⟩ ⟨n, hn, he⟩
            exact hn ((a.injective he).symm ▸ hm)))
      · have he : rho H (a '' U) = rho L U := by
          apply rho_image L H a a.injective U
          intro m hm n hn
          refine (aa m n).trans (and_iff_left ?_)
          intro hs
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxyU ⟨hm, hn⟩
          · exact hxyU ⟨hn, hm⟩
        rw [← he]
        exact strict _ (fun he => properA (univ_subset_iff.mp (he ▸ image_subset_range _ _)))
          (by rwa [ncard_image_of_injective _ a.injective])
    let D : Set W := {t | ∀ m, a m = t → m = x ∨ m = y}
    have dx : a x ∈ D := fun _ h => Or.inl (a.injective h)
    have dy : a y ∈ D := fun _ h => Or.inr (a.injective h)
    have db (n : I) : b n ∈ D := fun m h => (ab m n h).elim
    have duv : ¬ (a u' ∈ D ∧ a v' ∈ D) := by
      rintro ⟨hu, hv⟩
      rcases hu u' rfl with rfl | rfl <;> rcases hv v' rfl with he | he
      all_goals subst he; first
        | exact hxy.ne rfl
        | exact huv'.1.ne rfl
        | exact huv'.2 rfl
        | exact huv'.2 Sym2.eq_swap
    have Dproper : D ≠ univ := by
      intro he
      exact duv ⟨he.symm ▸ mem_univ _, he.symm ▸ mem_univ _⟩
    have strictD (U : Set D) (hs : 2 ≤ U.ncard) : 18 < rho (K.induce D) U := by
      have hr : rho H ((Subtype.val : D → W) '' U) = rho (K.induce D) U := by
        apply rho_image (K.induce D) H Subtype.val Subtype.coe_injective U
        intro p _ q _
        change (del K (a u') (a v')).Adj (p : W) q ↔ K.Adj (p : W) q
        refine (del_adj K).trans (and_iff_left ?_)
        intro he
        rcases Sym2.eq_iff.mp he with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact duv ⟨hp ▸ p.property, hq ▸ q.property⟩
        · exact duv ⟨hq ▸ q.property, hp ▸ p.property⟩
      rw [← hr]
      exact strict _ (fun he => Dproper
        (univ_subset_iff.mp (he ▸ (by rintro _ ⟨q, _, rfl⟩; exact q.property))))
        (by rwa [ncard_image_of_injective _ Subtype.coe_injective])
    let X : D := ⟨a x, dx⟩
    let Y : D := ⟨a y, dy⟩
    let J := K.induce D
    have allD : J.Colorable 4 :=
      color_sparse density J (by
        intro U hn
        by_cases hs : 2 ≤ U.ncard
        · exact lt_trans (by norm_num : (10 : ℤ) < 18) (strictD U hs)
        · rw [rho_one J U (by have := hn.ncard_pos; omega)]
          norm_num)
    have addD (t r : D) : (add J t r).Colorable 4 := by
      apply color_sparse density
      intro U hn
      by_cases hs : 2 ≤ U.ncard
      · have h : 18 < rho J U := strictD U hs
        have hh := rho_add J t r U
        omega
      · rw [rho_one _ U (by have := hn.ncard_pos; omega)]
        norm_num
    have Ddistinct (g : J.Coloring (Fin 4)) : g X ≠ g Y := by
      intro he
      let f (t : N) : Fin 4 := if ht : t = z then g X else g ⟨b ⟨t, ht⟩, db ⟨t, ht⟩⟩
      apply ore_nocolor B ob
      refine ⟨Coloring.mk f (fun {p q} hpq => ?_)⟩
      have center (q : N) (hq : B.Adj z q) : f z ≠ f q := by
        simp only [f, dif_pos rfl, dif_neg hq.ne.symm]
        by_cases hs : q ∈ S
        · exact g.valid ((hab x ⟨q, hq.ne.symm⟩).mpr ⟨hq, Or.inl ⟨rfl, hs⟩⟩)
        · rw [he]
          exact g.valid ((hab y ⟨q, hq.ne.symm⟩).mpr ⟨hq, Or.inr ⟨rfl, hs⟩⟩)
      by_cases hp : p = z
      · subst p
        exact center q hpq
      by_cases hq : q = z
      · subst q
        exact (center p hpq.symm).symm
      simp only [f, dif_neg hp, dif_neg hq]
      exact g.valid ((hbb _ _).mpr hpq)
    have glue (f : L.Coloring (Fin 4)) (g : J.Coloring (Fin 4))
        (hx : g X = f x) (hy : g Y = f y) :
        ∃ F : H.Coloring (Fin 4), (∀ m, F (a m) = f m) ∧
          (∀ n : I, F (b n) = g ⟨b n, db n⟩) := by
      let F (v : W) : Fin 4 := (e.symm v).elim f (fun n => g ⟨b n, db n⟩)
      have fa (m : M) : F (a m) = f m := by simp [F, a]
      have fb (n : I) : F (b n) = g ⟨b n, db n⟩ := by simp [F, b]
      refine ⟨Coloring.mk F ?_, fa, fb⟩
      have mixed (m : M) (n : I) (hn : H.Adj (a m) (b n)) : F (a m) ≠ F (b n) := by
        have hh := ((hab m n).mp ((del_adj K).mp hn).1).2
        rw [fa, fb]
        rcases hh with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [← hx]
          exact g.valid ((del_adj K).mp hn).1
        · rw [← hy]
          exact g.valid ((del_adj K).mp hn).1
      intro p q hpq
      rcases cover p with ⟨m, rfl⟩ | ⟨n, rfl⟩ <;>
        rcases cover q with ⟨m', rfl⟩ | ⟨n', rfl⟩
      · rw [fa, fa]
        exact f.valid ((aa _ _).mp hpq).1
      · exact mixed m n' hpq
      · exact (mixed m' n hpq.symm).symm
      · rw [fb, fb]
        exact g.valid ((del_adj K).mp hpq).1
    have fxy (f : L.Coloring (Fin 4)) : f x ≠ f y :=
      f.valid ((del_adj A).mpr ⟨hxy, huv'.2.symm⟩)
    have rename (f : L.Coloring (Fin 4)) (g : J.Coloring (Fin 4)) :
        ∃ h : J.Coloring (Fin 4), h X = f x ∧ h Y = f y ∧
          ∀ t r : D, g t ≠ g r → h t ≠ h r := by
      obtain ⟨p, hp, hq⟩ := paint_pair (g X) (g Y) (f x) (f y) (Ddistinct g) (fxy f)
      exact ⟨Coloring.mk (p ∘ g) (fun ha => p.injective.ne (g.valid ha)), hp, hq,
        fun _ _ he => p.injective.ne he⟩
    rcases cover w with ⟨m, rfl⟩ | ⟨n, rfl⟩
    · obtain ⟨f, hm, he⟩ := indA u' v' huv'.1 strictA m
        (fun h => hwu (congrArg a h)) (fun h => hwv (congrArg a h))
      obtain ⟨g⟩ := allD
      obtain ⟨g', gx, gy, _⟩ := rename f g
      obtain ⟨F, ha, _⟩ := glue f g' gx gy
      exact ⟨F, by simpa only [ha] using hm, by simpa only [ha] using he⟩
    · obtain ⟨f⟩ := ore_color_del bound density A oa huv'.1
      have hEq := color_del_eq A (ore_nocolor A oa) f
      let t : D := ⟨b n, db n⟩
      have find : ∃ g : J.Coloring (Fin 4), g X = f x ∧ g Y = f y ∧ g t ≠ f u' := by
        have force (r : D) (he : t ≠ r) : ∃ g : J.Coloring (Fin 4), g t ≠ g r := by
          obtain ⟨g⟩ := addD t r
          exact ⟨Coloring.mk g (fun h => g.valid (Or.inl h)),
            g.valid (Or.inr ⟨rfl, he⟩)⟩
        by_cases hx : f u' = f x
        · obtain ⟨g, hg⟩ := force X (fun he => ab x n (congrArg Subtype.val he).symm)
          obtain ⟨g', gx, gy, hn⟩ := rename f g
          exact ⟨g', gx, gy, by simpa only [hx, ← gx] using hn t X hg⟩
        by_cases hy : f u' = f y
        · obtain ⟨g, hg⟩ := force Y (fun he => ab y n (congrArg Subtype.val he).symm)
          obtain ⟨g', gx, gy, hn⟩ := rename f g
          exact ⟨g', gx, gy, by simpa only [hy, ← gy] using hn t Y hg⟩
        obtain ⟨g⟩ := allD
        obtain ⟨g', gx, gy, _⟩ := rename f g
        by_cases hg : g' t = f u'
        · obtain ⟨c, cx, cy, cu⟩ := (show ∀ a b d : Fin 4, ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ c ≠ d by decide)
            (f x) (f y) (f u')
          let p := Equiv.swap (f u') c
          refine ⟨Coloring.mk (p ∘ g') (fun ha => p.injective.ne (g'.valid ha)), ?_, ?_, ?_⟩
          · change p (g' X) = f x
            rw [gx, Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) cx.symm]
          · change p (g' Y) = f y
            rw [gy, Equiv.swap_apply_of_ne_of_ne (Ne.symm hy) cy.symm]
          · change p (g' t) ≠ f u'
            rw [hg, Equiv.swap_apply_left]
            exact cu
        · exact ⟨g', gx, gy, hg⟩
      obtain ⟨g, gx, gy, gt⟩ := find
      obtain ⟨F, ha, hb⟩ := glue f g gx gy
      exact ⟨F, by simpa only [ha, hb] using gt, by simpa only [ha] using hEq⟩

end BK5

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1.H3 := by
  unfold OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H1_R1.H3
  rw [Classical.choose_spec edgeColoringSpec]
  simp only [Classical.choose_spec rhoSpec, Classical.choose_spec deleteSpec]
  intro density bound _ V _ G ho u v huv strict w hwu hwv
  obtain ⟨f, hf, he⟩ := BK5.edge_ore bound density G ho u v huv strict w hwu hwv
  rw [Classical.choose_spec deleteSpec]
  exact ⟨f, hf, he⟩
