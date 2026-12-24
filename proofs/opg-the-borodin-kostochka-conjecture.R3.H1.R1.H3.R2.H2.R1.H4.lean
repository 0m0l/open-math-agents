import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1

open Set SimpleGraph
noncomputable section
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1
  (min_degree_of_critical)

private abbrev addEdge {V : Type} (G : SimpleGraph V) (x y : V) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x,y)}

private theorem avoid_four (K : Finset (Fin 4 × Fin 4)) (hK : K.card ≤ 4)
    (hfst : ∃ p ∈ K, ∃ q ∈ K, p.1 ≠ q.1)
    (hsnd : ∃ p ∈ K, ∃ q ∈ K, p.2 ≠ q.2) :
    ∃ e : Fin 4 → Fin 4, Function.Injective e ∧ ∀ i, (i,e i) ∉ K := by
  classical
  let L (i : Fin 4) := Finset.univ.filter (fun j => (i,j) ∉ K)
  suffices hh : ∀ A : Finset (Fin 4), A.card ≤ (A.biUnion L).card by
    obtain ⟨e,he,he'⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hh
    exact ⟨e,he,fun i => (Finset.mem_filter.mp (he' i)).2⟩
  intro A
  by_contra! hA
  let B := (A.biUnion L)ᶜ
  have hB := Finset.card_compl (A.biUnion L)
  rw [Fintype.card_fin] at hB
  change B.card = _ at hB
  have hsub : A ×ˢ B ⊆ K := by
    intro p hp
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    by_contra hn
    have hmem : p.2 ∈ A.biUnion L :=
      Finset.mem_biUnion.mpr ⟨p.1,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
    exact (Finset.mem_compl.mp hq) hmem
  have hprod := Finset.card_le_card hsub
  rw [Finset.card_product] at hprod
  have hcard : A.card ≤ 4 := by
    simpa using Finset.card_le_univ A
  have h1 : A.card = 1 ∨ B.card = 1 := by
    interval_cases A.card <;> omega
  have h4 : (A ×ˢ B).card = 4 := by
    rw [Finset.card_product]
    interval_cases A.card <;> omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  rcases h1 with h1 | h1
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p,hp,q,hq,hn⟩ := hfst
    rw [← heq] at hp hq
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp hq).1
    rw [ha,Finset.mem_singleton] at hp' hq'
    exact hn (hp'.trans hq'.symm)
  · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p,hp,q,hq,hn⟩ := hsnd
    rw [← heq] at hp hq
    have hp' := (Finset.mem_product.mp hp).2
    have hq' := (Finset.mem_product.mp hq).2
    rw [hb,Finset.mem_singleton] at hp' hq'
    exact hn (hp'.trans hq'.symm)

private theorem side_border_colors {V : Type} [Fintype V] {G : SimpleGraph V}
    (hdeg : ∀ x, 4 ≤ Classical.choose degreeSpec G x)
    (hborder : ∀ R : Set V, R ≠ univ → 3 ≤ R.ncard →
      3 ≤ (Classical.choose borderSpec G R).ncard)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (R : Set V) (hR : R ≠ univ) (hcard : 2 ≤ R.ncard) :
    ∃ (f : (G.induce R).Coloring (Fin 4)) (x y : R),
      f x ≠ f y ∧ (∃ u ∉ R, G.Adj x u) ∧ (∃ u ∉ R, G.Adj y u) := by
  classical
  let B := Classical.choose borderSpec G R
  have hB : 2 ≤ B.ncard := by
    by_cases h : 3 ≤ R.ncard
    · exact (by have hh := hborder R hR h; change 3 ≤ B.ncard at hh; omega)
    · have heq : B = R := by
        dsimp only [B]
        rw [Classical.choose_spec borderSpec]
        ext x
        refine ⟨fun h => h.1,fun hx => ⟨hx,?_⟩⟩
        by_contra! hn
        have hsub : G.neighborSet x ⊆ R := fun y hy => by
          by_contra hnot
          exact hn y hnot hy
        have hc := Set.ncard_le_ncard hsub
        have hd := hdeg x
        rw [Classical.choose_spec degreeSpec] at hd
        change 4 ≤ (G.neighborSet x).ncard at hd
        omega
      rw [heq]
      exact hcard
  have hB' : ∃ x ∈ B, ∃ y ∈ B, y ≠ x := by
    obtain ⟨x,hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B.ncard)
    have hh := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hx)
    rw [Set.ncard_singleton] at hh
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (B \ {x}).ncard)
    exact ⟨x,hx,y,hy.1,hy.2⟩
  obtain ⟨x,hx,y,hy,hne⟩ := hB'
  dsimp only [B] at hx hy
  rw [Classical.choose_spec borderSpec] at hx hy
  let x' : R := ⟨x,hx.1⟩
  let y' : R := ⟨y,hy.1⟩
  obtain ⟨f⟩ := hAdd R hR x' y'
  let i : G.induce R →g addEdge (G.induce R) x' y' := ⟨id,fun h => Or.inl h⟩
  refine ⟨f.comp i,x',y',f.valid (Or.inr ⟨rfl,?_⟩),hx.2,hy.2⟩
  exact fun h => hne (congrArg (Subtype.val : R → V) h).symm

private theorem cut_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : Classical.choose criticalSpec G)
    (hborder : ∀ R : Set V, R ≠ univ → 3 ≤ R.ncard →
      3 ≤ (Classical.choose borderSpec G R).ncard)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (R : Set V) (hR : Classical.choose sideSpec R) :
    5 ≤ Classical.choose cutSpec G R Rᶜ := by
  classical
  rw [Classical.choose_spec sideSpec] at hR
  change 2 ≤ R.ncard ∧ R.ncard + 2 ≤ Fintype.card V at hR
  have hc := Set.ncard_add_ncard_compl R
  rw [Nat.card_eq_fintype_card] at hc
  have hB : 2 ≤ Rᶜ.ncard := by omega
  have hproper : R ≠ univ := by
    intro h
    rw [h,Set.ncard_univ,Nat.card_eq_fintype_card] at hR
    omega
  have hproper' : Rᶜ ≠ univ := by
    intro h
    have he : R = ∅ := by simpa using h
    rw [he,Set.ncard_empty] at hR
    omega
  have hdeg := min_degree_of_critical hcrit
  obtain ⟨f,x,y,hxy,⟨u,hu,hxu⟩,⟨v,hv,hyv⟩⟩ :=
    side_border_colors hdeg hborder hAdd R hproper hR.1
  obtain ⟨g,x',y',hxy',⟨u',hu',hxu'⟩,⟨v',hv',hyv'⟩⟩ :=
    side_border_colors hdeg hborder hAdd Rᶜ hproper' hB
  rw [Classical.choose_spec cutSpec]
  let D : Set (V × V) := {p | p.1 ∈ R ∧ p.2 ∈ Rᶜ ∧ G.Adj p.1 p.2}
  change 5 ≤ D.ncard
  by_contra! hn
  let K : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p =>
    ∃ a : R, ∃ b : ↥(Rᶜ : Set V), G.Adj a b ∧ g b = p.1 ∧ f a = p.2
  have hk (a : R) (b : ↥(Rᶜ : Set V)) (h : G.Adj a b) : (g b,f a) ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,h,rfl,rfl⟩
  let map (p : V × V) : Fin 4 × Fin 4 :=
    if h₁ : p.1 ∈ R then
      if h₂ : p.2 ∈ Rᶜ then (g ⟨p.2,h₂⟩,f ⟨p.1,h₁⟩) else (0,0)
    else (0,0)
  have hsub : (↑K : Set (Fin 4 × Fin 4)) ⊆ map '' D := by
    intro p hp
    obtain ⟨a,b,hab,ha,hb⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨(a,b),⟨a.2,b.2,hab⟩,?_⟩
    simp only [map,dif_pos a.2,dif_pos b.2]
    exact Prod.ext ha hb
  have hK := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  rw [Set.ncard_coe_finset] at hK
  have hfst : ∃ p ∈ K, ∃ q ∈ K, p.1 ≠ q.1 := by
    exact ⟨_,hk ⟨u', by simpa using hu'⟩ x' hxu'.symm,
      _,hk ⟨v', by simpa using hv'⟩ y' hyv'.symm,hxy'⟩
  have hsnd : ∃ p ∈ K, ∃ q ∈ K, p.2 ≠ q.2 :=
    ⟨_,hk x ⟨u,hu⟩ hxu,_,hk y ⟨v,hv⟩ hyv,hxy⟩
  obtain ⟨e,he,heK⟩ := avoid_four K (by omega) hfst hsnd
  rw [Classical.choose_spec criticalSpec] at hcrit
  apply hcrit.1
  refine ⟨Coloring.mk (fun a => if ha : a ∈ R then f ⟨a,ha⟩ else e (g ⟨a,ha⟩)) ?_⟩
  intro a b hab
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · simp only [dif_pos ha,dif_pos hb]
    exact f.valid hab
  · simp only [dif_pos ha,dif_neg hb]
    exact fun heq => heK (g ⟨b,hb⟩) (heq ▸ hk ⟨a,ha⟩ ⟨b,hb⟩ hab)
  · simp only [dif_neg ha,dif_pos hb]
    exact fun heq => heK (g ⟨a,ha⟩) (heq.symm ▸ hk ⟨b,hb⟩ ⟨a,ha⟩ hab.symm)
  · simp only [dif_neg ha,dif_neg hb]
    exact fun heq => g.valid (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) hab (he heq)

private abbrev Degree {V : Type} (G : SimpleGraph V) := Classical.choose degreeSpec G
private abbrev Ore {V : Type} (G : SimpleGraph V) := Classical.choose oreSpec G

private def iso_on_image {T V : Type} {K : SimpleGraph T} {G : SimpleGraph V}
    {U : Set T} (f : T → V) (hi : U.InjOn f)
    (ha : ∀ a ∈ U, ∀ b ∈ U, G.Adj (f a) (f b) ↔ K.Adj a b) :
    K.induce U ≃g G.induce (f '' U) :=
  ⟨Equiv.ofBijective (fun a => ⟨f a, mem_image_of_mem f a.property⟩)
    ⟨fun a b h => Subtype.ext (hi a.property b.property (congrArg Subtype.val h)), by
      rintro ⟨v, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩⟩, fun {a b} => ha a a.property b b.property⟩

private theorem transfer_added_coloring {T V : Type} {K : SimpleGraph T} {G : SimpleGraph V}
    {U : Set T} {S : Set V} (i : K.induce U ≃g G.induce S) (x y : U)
    (h : (addEdge (G.induce S) (i x) (i y)).Colorable 4) :
    (addEdge (K.induce U) x y).Colorable 4 := by
  obtain ⟨g⟩ := h
  apply Nonempty.intro
  apply g.comp
  refine ⟨i, ?_⟩
  intro a b hab
  rcases hab with hab | ⟨hab, hn⟩
  · exact Or.inl (i.map_rel_iff.mpr hab)
  · apply Or.inr
    refine ⟨?_, fun h => hn (i.injective h)⟩
    change s(i a, i b) ∈ ({s(i x, i y)} : Set (Sym2 S))
    change s(a,b) = s(x,y) at hab
    exact congrArg (Sym2.map i) hab

private theorem three_low (V : Type) [Finite V] {G : SimpleGraph V}
    (hSmall : ∀ x, Degree G x = 4 → (Classical.choose clusterSpec G x).ncard ≤ 2)
    (hCluster : ∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, Degree G x = 4 →
        Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Degree G y = 4})
    (Q : Finset V) (hQ : G.IsClique Q) (hFour : Q.card = 4)
    (S : Set V) (hS : S ⊆ (Q : Set V)) (hThree : 3 ≤ S.ncard)
    (hD : ∀ x ∈ S, Degree G x = 4) : False := by
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < S.ncard)
  have h := hSmall x (hD x hx)
  rw [hCluster Q hQ hFour x (hS hx) (hD x hx)] at h
  have hle := Set.ncard_le_ncard (show S ⊆ {y ∈ (Q : Set V) | Degree G y = 4} from
    fun y hy => ⟨hS hy, hD y hy⟩)
  omega

private theorem ore_piece_obstruction {T V : Type} [Fintype T] [Finite V]
    {K : SimpleGraph T} {G : SimpleGraph V} (hOre : Ore K)
    (tight : Classical.choose tightSubsetsSpec) (oreClique : Classical.choose oreCliqueSpec)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (hSmall : ∀ x, Degree G x = 4 → (Classical.choose clusterSpec G x).ncard ≤ 2)
    (hCluster : ∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, Degree G x = 4 →
        Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Degree G y = 4})
    (u w : T) (f : T → V) (hi : ({u}ᶜ : Set T).InjOn f) (hp : f '' ({u}ᶜ : Set T) ≠ univ)
    (ha : ∀ a ≠ u, ∀ b ≠ u, G.Adj (f a) (f b) ↔ K.Adj a b)
    (hd : ∀ a ≠ u, a ≠ w → Degree K a = Degree G (f a)) : False := by
  classical
  rw [Classical.choose_spec tightSubsetsSpec] at tight
  rw [Classical.choose_spec oreCliqueSpec] at oreClique
  have hsparse : ∀ W : Set T, u ∉ W → 2 ≤ W.ncard → 18 < Classical.choose rhoSpec K W := by
    intro W hu hTwo
    by_contra! h
    have hproper : W ≠ univ := fun h => hu (h ▸ trivial)
    obtain ⟨_, S, hSW, hStd⟩ := tight T K hOre W hproper hTwo h
    rw [Classical.choose_spec standardSpec] at hStd
    obtain ⟨_, x, y, _, _, _, hNC⟩ := hStd
    have hn (a : T) (h : a ∈ S) : a ≠ u := fun he => hu (he ▸ hSW h)
    have hsub : S ⊆ ({u}ᶜ : Set T) := hn
    let i := iso_on_image f (hi.mono hsub) (fun a ha' b hb' => ha a (hn a ha') b (hn b hb'))
    apply hNC
    rw [Classical.choose_spec addSpec]
    apply transfer_added_coloring i x y
    apply hAdd
    intro he
    apply hp
    exact Set.eq_univ_of_univ_subset (he ▸ Set.image_mono hsub)
  obtain ⟨Q, hQ, hFour, hu, hD, _⟩ := oreClique T K hOre u hsparse
  have hsub : (Q : Set T) ⊆ ({u}ᶜ : Set T) := fun a ha he => hu (he ▸ ha)
  let P := Q.image f
  have hP : (P : Set V) = f '' (Q : Set T) := Finset.coe_image
  have hcard : P.card = 4 := (Finset.card_image_of_injOn (hi.mono hsub)).trans hFour
  have hc : G.IsClique P := by
    intro a ha' b hb' hab
    rw [hP] at ha' hb'
    obtain ⟨a, ha', rfl⟩ := ha'
    obtain ⟨b, hb', rfl⟩ := hb'
    exact (ha a (hsub ha') b (hsub hb')).mpr (hQ ha' hb' (fun he => hab (congrArg f he)))
  let S : Set T := (Q : Set T) \ {w}
  have hS : S ⊆ (Q : Set T) := Set.sdiff_subset
  have h3 : 3 ≤ S.ncard := by
    change 3 ≤ ((Q : Set T) \ {w}).ncard
    have h := Set.ncard_le_ncard_sdiff_add_ncard (Q : Set T) ({w} : Set T)
    rw [Set.ncard_coe_finset, hFour, Set.ncard_singleton] at h
    omega
  refine three_low V hSmall hCluster P hc hcard (f '' S) (by rw [hP]; exact Set.image_mono hS) ?_ ?_
  · rwa [(hi.mono (hS.trans hsub)).ncard_image]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← hd a (hsub (hS ha)) ha.2]
    exact hD a (hS ha)


private theorem replacement_neighbor_count {V : Type} [Finite V]
    {G : SimpleGraph V} {R : Set V} (f : (G.induce R).Coloring (Fin 4))
    (v : ↥(Rᶜ : Set V)) :
    Degree (Classical.choose replaceSpec f) (.inl v) = Degree G v ↔
      ∀ a b : R, G.Adj v a → G.Adj v b → f a = f b → a = b := by
  classical
  let Y := Classical.choose replaceSpec f
  let C := Classical.choose colorsSpec f
  have active (a : R) (ha : G.Adj v a) : f a ∈ C := by
    dsimp only [C]
    rw [Classical.choose_spec colorsSpec]
    refine ⟨a, ?_, rfl⟩
    rw [Classical.choose_spec borderSpec]
    exact ⟨a.2, v, v.2, ha.symm⟩
  let rep (a : G.neighborSet v) : ↥(Rᶜ : Set V) ⊕ C :=
    if ha : a.val ∈ R then .inr ⟨f ⟨a, ha⟩, active ⟨a, ha⟩ a.2⟩ else .inl ⟨a, ha⟩
  have hom (a : G.neighborSet v) : Y.Adj (.inl v) (rep a) := by
    dsimp only [Y]
    rw [Classical.choose_spec replaceSpec]
    by_cases ha : a.val ∈ R
    · simp only [rep, dif_pos ha]
      exact ⟨⟨a, ha⟩, a.2.symm, rfl⟩
    · simp only [rep, dif_neg ha]
      exact a.2
  let m (a : G.neighborSet v) : Y.neighborSet (.inl v) := ⟨rep a, hom a⟩
  have hs : Function.Surjective m := by
    rintro ⟨a|c, ha⟩
    · change Y.Adj (.inl v) (.inl a) at ha
      dsimp only [Y] at ha
      rw [Classical.choose_spec replaceSpec] at ha
      exact ⟨⟨a, ha⟩, Subtype.ext (by simp only [m, rep, dif_neg (show a.val ∉ R from a.2)])⟩
    · change Y.Adj (.inl v) (.inr c) at ha
      dsimp only [Y] at ha
      rw [Classical.choose_spec replaceSpec] at ha
      obtain ⟨a, ha, hc⟩ := ha
      refine ⟨⟨a, ha.symm⟩, Subtype.ext ?_⟩
      simp only [m, rep, dif_pos a.2, Sum.inr.injEq, Subtype.ext_iff]
      exact hc
  simp only [Degree, Classical.choose_spec degreeSpec]
  change (Y.neighborSet (.inl v)).ncard = (G.neighborSet v).ncard ↔ _
  constructor
  · intro h a b ha hb hc
    let : Fintype ↥(G.neighborSet v) := Fintype.ofFinite _
    let : Fintype ↥(Y.neighborSet (.inl v)) := Fintype.ofFinite _
    have hcard : Fintype.card ↥(G.neighborSet v) = Fintype.card ↥(Y.neighborSet (.inl v)) := by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using h.symm
    have hi := ((Fintype.bijective_iff_surjective_and_card m).mpr ⟨hs,hcard⟩).1
    have he : (⟨a,ha⟩ : G.neighborSet v) = ⟨b,hb⟩ := by
      apply hi
      apply Subtype.ext
      simp only [m, rep, dif_pos a.2, dif_pos b.2, Sum.inr.injEq, Subtype.mk.injEq]
      exact hc
    exact Subtype.ext (congrArg (Subtype.val : G.neighborSet v → V) he)
  · intro h
    refine (Set.ncard_congr' (Equiv.ofBijective m ⟨?_, hs⟩)).symm
    intro a b hab
    have he : rep a = rep b := congrArg Subtype.val hab
    by_cases ha : a.val ∈ R <;> by_cases hb : b.val ∈ R
    · simp only [rep, dif_pos ha, dif_pos hb, Sum.inr.injEq, Subtype.mk.injEq] at he
      exact Subtype.ext (congrArg (Subtype.val : R → V) (h ⟨a, ha⟩ ⟨b, hb⟩ a.2 b.2 he))
    · simp [rep, ha, hb] at he
    · simp [rep, ha, hb] at he
    · simpa only [rep, dif_neg ha, dif_neg hb, Sum.inl.injEq, Subtype.mk.injEq, Subtype.ext_iff] using he


private abbrev rho {V : Type} (G : SimpleGraph V) (R : Set V) : ℤ :=
  18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)

private def inducedEdges {V : Type} (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ S}

private theorem mem_inducedEdges {V : Type} {G : SimpleGraph V} {S : Set V} {a b : V} :
    s(a, b) ∈ inducedEdges G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  simp [inducedEdges, Sym2.mem_iff, or_imp, forall_and]

private theorem inducedEdges_card {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (inducedEdges G S).ncard = (G.induce S).edgeSet.ncard := by
  have h : Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet = inducedEdges G S := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_inducedEdges]
      constructor
      · rintro ⟨e, he, heq⟩
        induction e using Sym2.ind with
        | h u v =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          change G.Adj u.val v.val at he
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he, u.2, v.2⟩
          · exact ⟨he.symm, v.2, u.2⟩
      · rintro ⟨hab, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [← h, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]

private theorem active_color {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (v : R) (u : ↥(Rᶜ : Set V))
    (h : G.Adj v u) : f v ∈ Classical.choose colorsSpec f := by
  rw [Classical.choose_spec colorsSpec]
  refine ⟨v, ?_, rfl⟩
  rw [Classical.choose_spec borderSpec]
  exact ⟨v.2, u, u.2, h⟩


set_option maxHeartbeats 1600000 in
/-- Each original vertex that loses degree supplies a distinct cut edge outside
    a section of the replacement map. Charge these edges in the potential. -/
private theorem replacement_degree_loss {V : Type} [Fintype V] {G : SimpleGraph V}
    (density : Classical.choose densitySpec)
    (hBad : 8 * G.edgeSet.ncard + 4 < 18 * Fintype.card V)
    {R : Set V} (f : (G.induce R).Coloring (Fin 4)) (hR : rho G R ≤ 26)
    (hOre : Ore (Classical.choose replaceSpec f)) :
    let C := Classical.choose colorsSpec f
    let B : Set ↥(Rᶜ : Set V) :=
      {v | Degree (Classical.choose replaceSpec f) (.inl v) ≠ Degree G v}
    B.Subsingleton ∧ (2 ≤ C.ncard → B = ∅) := by
  classical
  let C := Classical.choose colorsSpec f
  let O := ↥(Rᶜ : Set V)
  let W := O ⊕ C
  let Y : SimpleGraph W := Classical.choose replaceSpec f
  let X : Set W := range Sum.inr
  let B : Set O := {v | Degree Y (.inl v) ≠ Degree G v}
  let E := Y.edgeSet \ inducedEdges Y X
  let F := G.edgeSet \ inducedEdges G R
  let q : V → Option W := fun v =>
    if hv : v ∈ R then
      if hc : f ⟨v,hv⟩ ∈ C then some (.inr ⟨f ⟨v,hv⟩,hc⟩) else none
    else some (.inl ⟨v,hv⟩)
  have qO (u : O) : q u = some (.inl u) := by
    simp [q, dif_neg (show (u : V) ∉ R from u.2)]
  have qR (v : R) (c : C) (hc : f v = c) : q v = some (.inr c) := by
    have h : f v ∈ C := hc.symm ▸ c.2
    simp only [q, dif_pos v.2, dif_pos h]
    congr
  have cutMem (u : O) (v : R) (hv : G.Adj v u) : s(u.val,v.val) ∈ F :=
    ⟨hv.symm, fun h => u.2 (mem_inducedEdges.mp h).2.1⟩
  have liftEdge (a : E) : ∃ b : F, Sym2.map q b.val = Sym2.map some a.val := by
    obtain ⟨e,he⟩ := a
    induction e using Sym2.ind with
    | h a b =>
      have hab := he.1
      change Y.Adj a b at hab
      dsimp only [Y] at hab
      rw [Classical.choose_spec replaceSpec] at hab
      rcases a with u|c <;> rcases b with v|d
      · exact ⟨⟨s(u.val,v.val),hab,fun h => u.2 (mem_inducedEdges.mp h).2.1⟩,
          by rw [Sym2.map_mk, Sym2.map_mk, qO, qO]⟩
      · obtain ⟨v,hv,hf⟩ := hab
        exact ⟨⟨s(u.val,v.val),cutMem u v hv⟩, by rw [Sym2.map_mk, Sym2.map_mk, qO, qR v d hf]⟩
      · obtain ⟨u,hu,hf⟩ := hab
        exact ⟨⟨s(v.val,u.val),cutMem v u hu⟩,
          by rw [Sym2.map_mk, Sym2.map_mk, qO, qR u c hf, Sym2.eq_swap]⟩
      · exact (he.2 (mem_inducedEdges.mpr ⟨he.1,⟨c,rfl⟩,⟨d,rfl⟩⟩)).elim
  choose lift hlift using liftEdge
  have liftInj : Function.Injective lift := by
    intro a b h
    apply Subtype.ext
    apply Sym2.map.injective (Option.some_injective _)
    rw [← hlift a, ← hlift b,h]
  have missingEdge (u : B) : ∃ v : R, G.Adj v u.val ∧
      ∀ a : E, (lift a).val ≠ s(u.val.val, v.val) := by
    have hn := u.2
    change ¬ Degree (Classical.choose replaceSpec f) (.inl u.val) = Degree G u.val at hn
    rw [replacement_neighbor_count f u.val] at hn
    push Not at hn
    obtain ⟨a,b,ha,hb,hc,hab⟩ := hn
    let c : C := ⟨f a, active_color f a u.val ha.symm⟩
    let e : E := ⟨s(.inl u.val,.inr c), by
      constructor
      · change Y.Adj (.inl u.val) (.inr c)
        dsimp only [Y]
        rw [Classical.choose_spec replaceSpec]
        exact ⟨a,ha.symm,rfl⟩
      · simp [mem_inducedEdges, X]⟩
    have same (v : R) (hv : f v = c) : Sym2.map q s(u.val.val,v.val) = Sym2.map some e.val := by
      change Sym2.map q s(u.val.val,v.val) = Sym2.map some s(.inl u.val,.inr c)
      rw [Sym2.map_mk, Sym2.map_mk, qO, qR v c hv]
    have uniqueLift (v : R) (hv : f v = c) (a : E)
        (he : (lift a).val = s(u.val.val,v.val)) : a = e := by
      apply Subtype.ext
      apply Sym2.map.injective (Option.some_injective _)
      rw [← hlift a,he,same v hv]
    by_cases h : (lift e).val = s(u.val.val,a.val)
    · refine ⟨b,hb.symm,fun t ht => ?_⟩
      have het := uniqueLift b hc.symm t ht
      rw [het,h,Sym2.eq_iff] at ht
      rcases ht with ht|ht
      · exact hab (Subtype.ext ht.2)
      · exact u.val.2 (ht.1.symm ▸ b.2)
    · exact ⟨a,ha.symm,fun t ht => h (uniqueLift a rfl t ht ▸ ht)⟩
  choose missing hAdj hMissing using missingEdge
  let extra (u : B) : F := ⟨s(u.val.val,(missing u).val),cutMem u.val _ (hAdj u)⟩
  have extraInj : Function.Injective extra := by
    intro u v h
    have he : s(u.val.val,(missing u).val) = s(v.val.val,(missing v).val) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.mp he with he|he
    · exact Subtype.ext (Subtype.ext he.1)
    · exact (u.val.2 (he.1.symm ▸ (missing v).2)).elim
  have edgeCount : E.ncard + B.ncard ≤ F.ncard := by
    have hi : Function.Injective (Sum.elim lift extra) := by
      intro a b h
      rcases a with a|a <;> rcases b with b|b
      · exact congrArg Sum.inl (liftInj h)
      · exact (hMissing b a (congrArg Subtype.val h)).elim
      · exact (hMissing a b (congrArg Subtype.val h.symm)).elim
      · exact congrArg Sum.inr (extraInj h)
    simpa only [Nat.card_sum, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ hi
  have hE : E.ncard + (Y.induce X).edgeSet.ncard = Y.edgeSet.ncard := by
    rw [← inducedEdges_card]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)
  have hF : F.ncard + (G.induce R).edgeSet.ncard = G.edgeSet.ncard := by
    rw [← inducedEdges_card]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)
  have hX : X.ncard = (Classical.choose colorsSpec f).ncard := by
    dsimp only [X,C]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_coe_set_eq]
  let : Fintype W := Fintype.ofFinite W
  have hW : Fintype.card W = (Rᶜ : Set V).ncard + X.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq,hX]
  have hV := Set.ncard_add_ncard_compl R
  rw [Nat.card_eq_fintype_card] at hV
  rw [Classical.choose_spec densitySpec] at density
  have hY := density W Y (Or.inr hOre)
  have hBudget : 4 < 36 - rho Y X - 8 * (B.ncard : ℤ) := by
    dsimp only [rho] at hR ⊢
    omega
  let : Fintype X := Fintype.ofFinite X
  have hXle := Set.ncard_le_card (Classical.choose colorsSpec f)
  rw [Nat.card_fin, ← hX] at hXle
  have hXCard : Fintype.card X = X.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hXe : (Y.induce X).edgeSet.ncard ≤ X.ncard.choose 2 := by
    let : DecidableRel (Y.induce X).Adj := Classical.decRel _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hXCard]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have hZero (h : X.ncard = 0) : B = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hv := active_color f (missing ⟨u,hu⟩) u (hAdj ⟨u,hu⟩)
    exact Set.notMem_empty (.inr ⟨_,hv⟩ : W) ((Set.ncard_eq_zero (Set.toFinite X)).mp h ▸
      (show (.inr ⟨_,hv⟩ : W) ∈ X from ⟨_,rfl⟩))
  have h₁ : Nat.choose 1 2 = 0 := by decide
  have h₂ : Nat.choose 2 2 = 1 := by decide
  have h₃ : Nat.choose 3 2 = 3 := by decide
  have h₄ : Nat.choose 4 2 = 6 := by decide
  have hLoss : B.ncard ≤ 1 ∧ (2 ≤ X.ncard → B.ncard = 0) := by
    dsimp only [rho] at hBudget
    interval_cases h : X.ncard
    · simp [hZero rfl]
    all_goals
      simp only [h₁,h₂,h₃,h₄] at hXe
      omega
  exact ⟨Set.ncard_le_one_iff_subsingleton.mp hLoss.1,
    fun h => (Set.ncard_eq_zero (Set.toFinite B)).mp (hLoss.2 (hX.symm ▸ h))⟩

section Split

variable {M N W : Type} {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
variable {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}

private theorem split_degree_left
    (haa : ∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y))
    (hab : ∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
      B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S))
    (a : M) (hx : a ≠ x) (hy : a ≠ y) : Degree A a = Degree K (e (.inl a)) := by
  have hne (b : M) : s(a,b) ≠ s(x,y) := by
    intro he
    rw [Sym2.eq_iff] at he
    exact he.elim (fun h => hx h.1) (fun h => hy h.1)
  have hl (b : A.neighborSet a) : K.Adj (e (.inl a)) (e (.inl b)) :=
    (haa a b).mpr ⟨b.2, hne b⟩
  simp only [Degree, Classical.choose_spec degreeSpec]
  refine Set.ncard_congr' (Equiv.ofBijective (fun b => ⟨e (.inl b), hl b⟩) ⟨?_, ?_⟩)
  · intro b c h
    exact Subtype.ext (Sum.inl.inj (e.injective (congrArg Subtype.val h)))
  · rintro ⟨b, hb⟩
    obtain ⟨b|b, rfl⟩ := e.surjective b
    · exact ⟨⟨b, ((haa a b).mp hb).1⟩, rfl⟩
    · exact (((hab a b).mp hb).2.elim (fun h => hx h.1) (fun h => hy h.1)).elim

private theorem split_degree_right
    (hbb : ∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b)
    (hab : ∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
      B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S))
    (b : {n : N // n ≠ z}) : Degree B b = Degree K (e (.inr b)) := by
  classical
  let endpoint := if b.val ∈ S then x else y
  let send (a : N) : W := if h : a = z then e (.inl endpoint) else e (.inr ⟨a, h⟩)
  have ha (a : B.neighborSet b) : K.Adj (e (.inr b)) (send a) := by
    by_cases h : a.val = z
    · simp only [send, dif_pos h]
      apply Adj.symm
      apply (hab endpoint b).mpr
      refine ⟨?_, ?_⟩
      · have hh : B.Adj b a := a.2
        rw [h] at hh
        exact hh.symm
      · by_cases hs : b.val ∈ S
        · exact Or.inl ⟨if_pos hs, hs⟩
        · exact Or.inr ⟨if_neg hs, hs⟩
    · simpa only [send, dif_neg h, hbb] using (show B.Adj b a from a.2)
  have hInv (a : N) :
      (match e.symm (send a) with | .inl _ => z | .inr a => a.val) = a := by
    by_cases h : a = z <;> simp [send, h]
  simp only [Degree, Classical.choose_spec degreeSpec]
  refine Set.ncard_congr' (Equiv.ofBijective (fun a => ⟨send a, ha a⟩) ⟨?_, ?_⟩)
  · intro a c h
    have hh := congrArg (fun w => match e.symm w with | .inl _ => z | .inr a => a.val)
      (congrArg Subtype.val h)
    exact Subtype.ext ((hInv a).symm.trans (hh.trans (hInv c)))
  · rintro ⟨a, ha'⟩
    obtain ⟨a|a, rfl⟩ := e.surjective a
    · obtain ⟨hadj, hs⟩ := (hab a b).mp ha'.symm
      have he : endpoint = a := by
        rcases hs with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · exact if_pos hs
        · exact if_neg hs
      exact ⟨⟨z, hadj.symm⟩, Subtype.ext (by simp [send, he])⟩
    · exact ⟨⟨a, (hbb b a).mp ha'⟩, Subtype.ext (by simp [send, a.2])⟩

end Split


private theorem bounded_ore_replacement {V : Type} [Fintype V] {G : SimpleGraph V}
    (splits : Classical.choose splitsSpec) (tight : Classical.choose tightSubsetsSpec)
    (oreClique : Classical.choose oreCliqueSpec)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (hSmall : ∀ x, Degree G x = 4 → (Classical.choose clusterSpec G x).ncard ≤ 2)
    (hCluster : ∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, Degree G x = 4 →
        Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Degree G y = 4})
    {R : Set V} (f : (G.induce R).Coloring (Fin 4))
    (hLoss : ({v : ↥(Rᶜ : Set V) |
      Degree (Classical.choose replaceSpec f) (.inl v) ≠ Degree G v} : Set _).Subsingleton)
    (hMany : 2 ≤ (Classical.choose colorsSpec f).ncard →
      ∀ v : ↥(Rᶜ : Set V), Degree (Classical.choose replaceSpec f) (.inl v) = Degree G v)
    (hOre : Ore (Classical.choose replaceSpec f)) :
    Classical.choose completeSpec (Classical.choose replaceSpec f) 5 := by
  classical
  let C := Classical.choose colorsSpec f
  let W := ↥(Rᶜ : Set V) ⊕ C
  let Y : SimpleGraph W := Classical.choose replaceSpec f
  rw [Classical.choose_spec splitsSpec] at splits
  rcases splits W Y hOre with h | ⟨M, N, A, B, x, y, z, S, e, hA, hB, hSplit⟩
  · exact h
  rw [Classical.choose_spec splitSpec] at hSplit
  obtain ⟨hxy, _, _, haa, hbb, hab⟩ := hSplit
  have hRemove : ¬ Y.Adj (e (.inl x)) (e (.inl y)) :=
    fun h => ((haa x y).mp h).2 rfl
  have hColor {c d : C} (hne : c ≠ d) : Y.Adj (.inr c) (.inr d) := by
    dsimp only [Y]
    rw [Classical.choose_spec replaceSpec]
    exact hne
  have hOrig (a b : ↥(Rᶜ : Set V)) : Y.Adj (.inl a) (.inl b) ↔ G.Adj a b := by
    dsimp only [Y]
    rw [Classical.choose_spec replaceSpec]
  let Original : W → Prop := fun p => ∃ v : ↥(Rᶜ : Set V), p = .inl v
  have two_colors {a b : W} (h : a ≠ b) (ha : ¬ Original a) (hb : ¬ Original b) :
      Y.Adj a b := by
    rcases a with a|a
    · exact (ha ⟨a,rfl⟩).elim
    rcases b with b|b
    · exact (hb ⟨b,rfl⟩).elim
    exact hColor (fun he => h (congrArg Sum.inr he))
  have leftFinite : Finite M := Finite.of_injective (fun a => e (.inl a))
    (fun _ _ h => Sum.inl.inj (e.injective h))
  have rightFinite : Finite {n : N // n ≠ z} := Finite.of_injective (fun b => e (.inr b))
    (fun _ _ h => Sum.inr.inj (e.injective h))
  let : Fintype M := Fintype.ofFinite M
  let : Finite N := by
    let enc (n : N) : Option {n : N // n ≠ z} := if h : n = z then none else some ⟨n,h⟩
    apply Finite.of_injective enc
    intro a b h
    by_cases ha : a = z <;> by_cases hb : b = z
    · exact ha.trans hb.symm
    · simp [enc, ha, hb] at h
    · simp [enc, ha, hb] at h
    · simpa [enc, ha, hb] using h
  let : Fintype N := Fintype.ofFinite N
  have hV : Nonempty V := by
    cases he : e (.inl x) with
    | inl a => exact ⟨a⟩
    | inr c =>
      have hc := c.2
      change c.val ∈ Classical.choose colorsSpec f at hc
      rw [Classical.choose_spec colorsSpec] at hc
      obtain ⟨a, _, _⟩ := hc
      exact ⟨a⟩
  let out (a : W) : V := match a with
    | .inl a => a
    | .inr _ => Classical.choice hV
  have out_inj {a b : W} (ha : Original a) (hb : Original b) (h : out a = out b) : a = b := by
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact congrArg Sum.inl (Subtype.ext h)
  have disagree {T : Type} {p : T → W} {u : T} (ho : ∀ a ≠ u, Original (p a))
      (q : W) (hq : ∀ a ≠ u, p a ≠ q) : (out ∘ p) '' ({u}ᶜ : Set T) ≠ univ := by
    intro h
    have hr : R = ∅ := by
      by_contra hne
      obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨a, hau, he⟩ := Set.eq_univ_iff_forall.mp h r
      obtain ⟨v, hv⟩ := ho a hau
      have hrv : (v : V) = r := by simpa only [Function.comp_apply, hv, out] using he
      exact v.2 (hrv.symm ▸ hr)
    have hq' : Original q := by
      rcases q with q|q
      · exact ⟨q,rfl⟩
      · have hc := q.2
        change q.val ∈ Classical.choose colorsSpec f at hc
        rw [Classical.choose_spec colorsSpec] at hc
        obtain ⟨r, _, _⟩ := hc
        exact (by simpa [hr] using r.2 : False).elim
    obtain ⟨a, hau, he⟩ := Set.eq_univ_iff_forall.mp h (out q)
    exact hq a hau (out_inj (ho a hau) hq' he)
  by_cases hRight : ∀ b : {n : N // n ≠ z}, Original (e (.inr b))
  · let p (b : N) := if hb : b ≠ z then e (.inr ⟨b,hb⟩) else e (.inl x)
    have ho (b : N) (hb : b ≠ z) : Original (p b) := by
      simpa only [p, dif_pos hb] using hRight ⟨b,hb⟩
    -- Omit the split vertex and the sole possible degree loss on this side.
    let Bad (b : {n : N // n ≠ z}) : Prop :=
      ∃ v : ↥(Rᶜ : Set V), e (.inr b) = .inl v ∧ Degree Y (.inl v) ≠ Degree G v
    let w : N := if h : ∃ b, Bad b then (Classical.choose h).val else z
    have keep (a : N) (ha : a ≠ z) (hw : a ≠ w) (v : ↥(Rᶜ : Set V))
        (hv : p a = .inl v) : Degree Y (.inl v) = Degree G v := by
      by_contra hn
      have hb : Bad ⟨a,ha⟩ := ⟨v, by simpa only [p,dif_pos ha] using hv, hn⟩
      have hex : ∃ b, Bad b := ⟨⟨a,ha⟩,hb⟩
      obtain ⟨v',hv',hn'⟩ := Classical.choose_spec hex
      have he : v = v' := hLoss hn hn'
      have hp : e (.inr ⟨a,ha⟩) = .inl v := by simpa only [p,dif_pos ha] using hv
      change a ≠ (if h : ∃ b, Bad b then (Classical.choose h).val else z) at hw
      rw [dif_pos hex] at hw
      rw [← he] at hv'
      exact hw (congrArg Subtype.val (Sum.inr.inj (e.injective (hp.trans hv'.symm))))
    exfalso
    apply ore_piece_obstruction hB tight oreClique hAdd hSmall hCluster z w (out ∘ p)
    · intro a ha b hb h
      have he := out_inj (ho a ha) (ho b hb) h
      simp only [p, dif_pos (show a ≠ z from ha), dif_pos (show b ≠ z from hb),
        e.apply_eq_iff_eq, Sum.inr.injEq, Subtype.mk.injEq] at he
      exact he
    · apply disagree ho (e (.inl x))
      intro a ha h
      simp [p, ha] at h
    · intro a ha b hb
      obtain ⟨av, hav⟩ := ho a ha
      obtain ⟨bv, hbv⟩ := ho b hb
      have h := hbb ⟨a, ha⟩ ⟨b, hb⟩
      have hpa : p a = e (.inr ⟨a,ha⟩) := dif_pos ha
      have hpb : p b = e (.inr ⟨b,hb⟩) := dif_pos hb
      rw [← hpa, ← hpb] at h
      rw [hav, hbv, hOrig] at h
      simpa only [Function.comp_apply, hav, hbv, out] using h
    · intro a ha hw
      obtain ⟨v, hv⟩ := ho a ha
      have h := split_degree_right hbb hab ⟨a,ha⟩
      change Degree B a = Degree Y (e (.inr ⟨a,ha⟩)) at h
      have hp : p a = e (.inr ⟨a,ha⟩) := dif_pos ha
      rw [← hp, hv] at h
      simpa only [Function.comp_apply, hv, out] using h.trans (keep a ha hw v hv)
  · push Not at hRight
    obtain ⟨b, hb⟩ := hRight
    let p (a : M) := e (.inl a)
    have ho₀ (a : M) (hx : a ≠ x) (hy : a ≠ y) : Original (p a) := by
      by_contra hn
      have h := two_colors (show p a ≠ e (.inr b) by simp [p]) hn hb
      exact ((hab a b).mp h).2.elim (fun h => hx h.1) (fun h => hy h.1)
    have keep (a : M) (hx : a ≠ x) (hy : a ≠ y) (v : ↥(Rᶜ : Set V))
        (hv : p a = .inl v) : Degree Y (.inl v) = Degree G v := by
      by_cases hTwo : 2 ≤ C.ncard
      · exact hMany hTwo v
      · -- With one active color on the split side, an internal edge-side vertex
        -- has no neighbor in R.
        apply (replacement_neighbor_count f v).mpr
        intro r _ hr _ _
        have hSub : C.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨c,hc⟩ : ∃ c : C, e (.inr b) = .inr c := by
          cases he : e (.inr b) with
          | inl u => exact (hb ⟨u,he⟩).elim
          | inr c => exact ⟨c,rfl⟩
        have hf : f r = c := hSub (active_color f r v hr.symm) c.2
        have hAdj : Y.Adj (p a) (e (.inr b)) := by
          rw [hv,hc]
          dsimp only [Y]
          rw [Classical.choose_spec replaceSpec]
          exact ⟨r,hr.symm,hf⟩
        exact (((hab a b).mp hAdj).2.elim (fun h => hx h.1) (fun h => hy h.1) : False).elim
    have key (u w : M) (hEnd : (u = x ∧ w = y) ∨ (u = y ∧ w = x))
        (hw : Original (p w)) : False := by
      have ho (a : M) (hau : a ≠ u) : Original (p a) := by
        by_cases he : a = w
        · exact he ▸ hw
        · rcases hEnd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ho₀ a hau he
          · exact ho₀ a he hau
      apply ore_piece_obstruction hA tight oreClique hAdd hSmall hCluster u w (out ∘ p)
      · intro a ha b hb h
        exact Sum.inl.inj (e.injective (out_inj (ho a ha) (ho b hb) h))
      · apply disagree ho (e (.inr b))
        intro a _ h
        simp [p] at h
      · intro a ha b hb
        obtain ⟨av, hav⟩ := ho a ha
        obtain ⟨bv, hbv⟩ := ho b hb
        have hne : s(a,b) ≠ s(x,y) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases hEnd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h with h|h
          · exact ha h.1
          · exact hb h.2
          · exact hb h.2
          · exact ha h.1
        have h : Y.Adj (p a) (p b) ↔ A.Adj a b := (haa a b).trans (and_iff_left hne)
        rw [hav, hbv, hOrig] at h
        simpa only [Function.comp_apply, hav, hbv, out] using h
      · intro a ha hb
        obtain ⟨v, hv⟩ := ho a ha
        have hn : a ≠ x ∧ a ≠ y := by
          rcases hEnd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨ha,hb⟩
          · exact ⟨hb,ha⟩
        have h := split_degree_left haa hab a hn.1 hn.2
        change Degree A a = Degree Y (p a) at h
        rw [hv] at h
        simpa only [Function.comp_apply, hv, out] using h.trans (keep a hn.1 hn.2 v hv)
    by_cases hy : Original (p y)
    · exact (key x y (Or.inl ⟨rfl,rfl⟩) hy).elim
    · have hx : Original (p x) := by
        by_contra hn
        apply hRemove
        exact two_colors (fun h => hxy.ne (Sum.inl.inj (e.injective h))) hn hy
      exact (key y x (Or.inr ⟨rfl,rfl⟩) hx).elim


/-- Bounded Claim 34 and Claim 35. -/
theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1.H4 := by
  intro density splits tight clique V _ G hMin hBorder hAdd hSmall hCluster
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hMin
  simp only [Classical.choose_spec addSpec] at hAdd
  refine ⟨?_, cut_bound hMin.1.1 hBorder hAdd⟩
  intro R f _ hR hOre
  have hBound : rho G R ≤ 26 := by
    simpa only [Classical.choose_spec rhoSpec] using hR
  obtain ⟨hLoss,hMany⟩ := replacement_degree_loss density hMin.1.2.2 f hBound hOre
  apply bounded_ore_replacement splits tight clique hAdd hSmall hCluster f hLoss _ hOre
  intro hTwo v
  by_contra hn
  exact Set.notMem_empty v (hMany hTwo ▸ hn)
