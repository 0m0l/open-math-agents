import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H2_R1

open Set SimpleGraph
noncomputable section
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1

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

private theorem critical_subgraph {V : Type} [Finite V] (G : SimpleGraph V)
    (hNo : ¬ G.Colorable 4) :
    ∃ S : G.Subgraph, ¬ S.coe.Colorable 4 ∧
      ∀ T : S.coe.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
  classical
  let noncolorable : Set G.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hTop : (⊤ : G.Subgraph) ∈ noncolorable := by
    intro h
    exact hNo (h.of_hom ⟨fun v => ⟨v, Set.mem_univ v⟩, fun ha => ha⟩)
  obtain ⟨S, hS, hMin⟩ := noncolorable.toFinite.exists_minimal ⟨⊤, hTop⟩
  refine ⟨S, hS, fun T hT => ?_⟩
  by_contra hNT
  let U := T.map S.hom
  have hU : U ∈ noncolorable := by
    intro hCol
    apply hNT
    let f : T.coe →g U.coe :=
      ⟨fun v => ⟨S.hom v, ⟨v, v.2, rfl⟩⟩, fun h => ⟨_, _, h, rfl, rfl⟩⟩
    exact hCol.of_hom f
  have hLe : U ≤ S := by
    calc
      U ≤ (⊤ : S.coe.Subgraph).map S.hom := Subgraph.map_mono le_top
      _ = S := S.map_hom_top
  have hEq : U = S := le_antisymm hLe (hMin hU hLe)
  apply hT
  apply le_antisymm le_top
  constructor
  · intro v _
    have hvU : (v : V) ∈ U.verts := hEq.symm ▸ v.2
    obtain ⟨w, hw, hwv⟩ := hvU
    have he : w = v := Subtype.ext hwv
    exact he ▸ hw
  · intro a b hab
    have habU : U.Adj a b := hEq.symm ▸ (show S.Adj a b from hab)
    obtain ⟨a', b', hAdj, ha, hb⟩ := habU
    have ha' : a' = a := Subtype.ext ha
    have hb' : b' = b := Subtype.ext hb
    simpa only [ha', hb'] using hAdj

private theorem proper_induce_colorable {V : Type} (G : SimpleGraph V)
    (hProper : ∀ (T : G.Subgraph), T ≠ ⊤ → T.coe.Colorable 4)
    (S : Set V) (hS : S ≠ Set.univ) : (G.induce S).Colorable 4 := by
  rw [G.induce_eq_coe_induce_top]
  apply hProper
  intro h
  exact hS (by simpa only [Subgraph.induce_verts, Subgraph.verts_top] using
    (congrArg Subgraph.verts h))


private abbrev Ore {V : Type} (G : SimpleGraph V) := Classical.choose oreSpec G
private abbrev addEdge {V : Type} (G : SimpleGraph V) (x y : V) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x,y)}
private abbrev Del {V : Type} (G : SimpleGraph V) (x y : V) :=
  G \ SimpleGraph.fromEdgeSet {s(x,y)}

private theorem ore_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : Ore G) : Ore H := by
  dsimp only [Ore] at *
  rw [Classical.choose_spec oreSpec] at *
  intro P base step
  let Q := fun U (K : SimpleGraph U) => ∀ Z (D : SimpleGraph Z), (K ≃g D) → P Z D
  apply h Q _ _ W H f
  · intro U K hc Z D g
    rw [Classical.choose_spec completeSpec] at hc
    obtain ⟨hc⟩ := hc
    apply base
    rw [Classical.choose_spec completeSpec]
    exact ⟨g.symm.trans hc⟩
  · intro M N U A B K x y z S e ha hb hxy hl hr hm hn hmn Z D g
    refine step M N Z A B D x y z S (e.trans g.toEquiv)
      (ha M A (SimpleGraph.Iso.refl : A ≃g A)) (hb N B (SimpleGraph.Iso.refl : B ≃g B)) hxy hl hr ?_ ?_ ?_
    · intro a b
      exact (g.map_rel_iff).trans (hm a b)
    · intro a b
      exact (g.map_rel_iff).trans (hn a b)
    · intro a b
      exact (g.map_rel_iff).trans (hmn a b)

private theorem add_adj {V : Type} (G : SimpleGraph V) (a b x y : V) :
    (addEdge G x y).Adj a b ↔ G.Adj a b ∨ (s(a,b) = s(x,y) ∧ a ≠ b) := by
  simp only [sup_adj, fromEdgeSet_adj, mem_singleton_iff]

private theorem add_card {V : Type} [Finite V] (G : SimpleGraph V) {x y : V}
    (h : x ≠ y) (hn : ¬ G.Adj x y) :
    (addEdge G x y).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  have eq : (SimpleGraph.fromEdgeSet {s(x,y)}).edgeSet = {s(x,y)} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [mem_sdiff, mem_singleton_iff]
    constructor
    · exact And.left
    · rintro rfl
      simpa using h
  rw [SimpleGraph.edgeSet_sup, eq, Set.ncard_union_eq]
  · simp
  · simpa [Set.disjoint_singleton_right] using hn

private theorem rho_univ {V : Type} [Fintype V] (G : SimpleGraph V) :
    rho G univ = 18 * (Fintype.card V : ℤ) - 8 * (G.edgeSet.ncard : ℤ) := by
  dsimp only [rho]
  have h := Nat.card_congr (SimpleGraph.Iso.mapEdgeSet G.induceUnivIso)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  rw [Set.ncard_univ, Nat.card_eq_fintype_card,h]

set_option maxHeartbeats 1200000 in


private theorem align_colors (a b c d : Fin 4) (h : a = b ↔ c = d) :
    ∃ e : Fin 4 ≃ Fin 4, e a = c ∧ e b = d := by
  classical
  by_cases hab : a = b
  · subst b
    obtain rfl := h.mp rfl
    exact ⟨Equiv.swap a c, Equiv.swap_apply_left _ _, Equiv.swap_apply_left _ _⟩
  · have hcd : c ≠ d := fun h' => hab (h.mpr h')
    let e := Equiv.swap a c
    have ha : e a = c := Equiv.swap_apply_left _ _
    have hb : e b ≠ c := fun h' => hab (e.injective (ha.trans h'.symm))
    let e' := Equiv.swap (e b) d
    exact ⟨e.trans e', by change e' (e a) = c; rw [ha]; exact Equiv.swap_apply_of_ne_of_ne hb.symm hcd,
      Equiv.swap_apply_left _ _⟩

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H2_R1 (min_degree_of_critical)

private abbrev sideB {V : Type} (R : Set V) (x y : R) : Set V :=
  {v | v ∉ R ∨ v = x.val ∨ v = y.val}

private theorem paste {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hcross : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y)
    (f : (G.induce R).Coloring (Fin 4))
    (g : (G.induce (sideB R x y)).Coloring (Fin 4))
    (h : (g ⟨x,Or.inr (Or.inl rfl)⟩ = g ⟨y,Or.inr (Or.inr rfl)⟩) ↔ f x = f y) :
    G.Colorable 4 := by
  classical
  obtain ⟨e,hx,hy⟩ := align_colors _ _ _ _ h
  let c (v : V) := if hv : v ∈ R then f ⟨v,hv⟩ else e (g ⟨v,Or.inl hv⟩)
  have mixed (a : R) (b : ↥(Rᶜ : Set V)) (hab : G.Adj a b) :
      f a ≠ e (g ⟨b,Or.inl b.2⟩) := by
    rcases hcross a b hab with rfl | rfl
    · rw [← hx]
      exact fun he => g.valid (v := ⟨a,Or.inr (Or.inl rfl)⟩) (w := ⟨b,Or.inl b.2⟩) hab (e.injective he)
    · rw [← hy]
      exact fun he => g.valid (v := ⟨a,Or.inr (Or.inr rfl)⟩) (w := ⟨b,Or.inl b.2⟩) hab (e.injective he)
  refine ⟨Coloring.mk c ?_⟩
  intro a b hab
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · simpa [c, ha, hb] using f.valid (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) hab
  · simpa [c, ha, hb] using mixed ⟨a,ha⟩ ⟨b,hb⟩ hab
  · simpa [c, ha, hb] using (mixed ⟨b,hb⟩ ⟨a,ha⟩ hab.symm).symm
  · simp only [c, dif_neg ha, dif_neg hb]
    exact fun he => g.valid (v := ⟨a,Or.inl ha⟩) (w := ⟨b,Or.inl hb⟩) hab (e.injective he)

private def merged {V : Type} (G : SimpleGraph V) (R : Set V) (x y : R) :
    SimpleGraph (Option ↥(Rᶜ : Set V)) where
  Adj a b := match a,b with
    | some u,some v => G.Adj u v
    | none,some u | some u,none => G.Adj x u ∨ G.Adj y u
    | none,none => False
  symm := ⟨by
    rintro (_|a) (_|b) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by rintro (_|a) h; exact h; exact G.loopless.irrefl _ h⟩

private theorem merged_coloring {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hna : ¬ G.Adj x y) (g : (merged G R x y).Coloring (Fin 4)) :
    ∃ f : (G.induce (sideB R x y)).Coloring (Fin 4),
      f ⟨x,Or.inr (Or.inl rfl)⟩ = f ⟨y,Or.inr (Or.inr rfl)⟩ := by
  classical
  let q (v : sideB R x y) : Option ↥(Rᶜ : Set V) :=
    if hv : v.val ∈ R then none else some ⟨v,hv⟩
  have hq (v : sideB R x y) (hv : v.val ∈ R) : v.val = x.val ∨ v.val = y.val :=
    v.2.resolve_left (fun h => h hv)
  have hh : ∀ {a b}, (G.induce (sideB R x y)).Adj a b → (merged G R x y).Adj (q a) (q b) := by
    intro a b hab
    by_cases ha : a.val ∈ R <;> by_cases hb : b.val ∈ R
    · exfalso
      rcases hq a ha with he | he <;> rcases hq b hb with he' | he'
      · exact hab.ne (Subtype.ext (he.trans he'.symm))
      · exact hna (he ▸ he' ▸ hab)
      · exact hna (he' ▸ he ▸ hab.symm)
      · exact hab.ne (Subtype.ext (he.trans he'.symm))
    · simp only [q,dif_pos ha,dif_neg hb]
      change G.Adj x.val b.val ∨ G.Adj y.val b.val
      change G.Adj a.val b.val at hab
      rcases hq a ha with he | he
      · exact Or.inl (he ▸ hab)
      · exact Or.inr (he ▸ hab)
    · simp only [q,dif_neg ha,dif_pos hb]
      change G.Adj x.val a.val ∨ G.Adj y.val a.val
      change G.Adj a.val b.val at hab
      rcases hq b hb with he | he
      · exact Or.inl (he ▸ hab.symm)
      · exact Or.inr (he ▸ hab.symm)
    · simp only [q,dif_neg ha,dif_neg hb]
      exact hab
  refine ⟨g.comp ⟨q,hh⟩,?_⟩
  change g (q ⟨x,Or.inr (Or.inl rfl)⟩) = g (q ⟨y,Or.inr (Or.inr rfl)⟩)
  simp [q,x.2,y.2]

private theorem mode_left {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hxy : x ≠ y) (f : (G.induce R).Coloring (Fin 4)) (hf : f x ≠ f y) :
    (addEdge (G.induce R) x y).Colorable 4 := by
  refine ⟨Coloring.mk f ?_⟩
  intro a b ha
  rcases (add_adj (G.induce R) a b x y).mp ha with ha | ⟨he,_⟩
  · exact f.valid ha
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hf
    · exact hf.symm

private theorem factors_no_color {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hcrit : Classical.choose criticalSpec G)
    (hR : R ≠ univ) (hB : sideB R x y ≠ univ)
    (hxy : x ≠ y)
    (hcross : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y) :
    ¬ G.Adj x y ∧
      ((¬ (addEdge (G.induce R) x y).Colorable 4 ∧ ¬ (merged G R x y).Colorable 4) ∨
       (¬ (addEdge (G.induce (sideB R x y)) ⟨x,Or.inr (Or.inl rfl)⟩
            ⟨y,Or.inr (Or.inr rfl)⟩).Colorable 4 ∧
        ∀ f : (G.induce R).Coloring (Fin 4), f x ≠ f y)) := by
  rw [Classical.choose_spec criticalSpec] at hcrit
  obtain ⟨f⟩ := proper_induce_colorable G hcrit.2 R hR
  obtain ⟨g⟩ := proper_induce_colorable G hcrit.2 (sideB R x y) hB
  let x' : sideB R x y := ⟨x,Or.inr (Or.inl rfl)⟩
  let y' : sideB R x y := ⟨y,Or.inr (Or.inr rfl)⟩
  have hna : ¬ G.Adj x y := by
    intro h
    exact hcrit.1 (paste hcross f g (iff_of_false (g.valid h) (f.valid h)))
  refine ⟨hna,?_⟩
  by_cases hf : f x = f y
  · left
    have hg : g x' ≠ g y' := fun hh => hcrit.1 (paste hcross f g (iff_of_true hh hf))
    constructor
    · rintro ⟨f'⟩
      let i : G.induce R →g addEdge (G.induce R) x y := ⟨id,fun h => Or.inl h⟩
      exact hcrit.1 (paste hcross (f'.comp i) g (iff_of_false hg (f'.valid (Or.inr ⟨rfl,hxy⟩))))
    · rintro ⟨f'⟩
      obtain ⟨g',hg'⟩ := merged_coloring hna f'
      exact hcrit.1 (paste hcross f g' (iff_of_true hg' hf))
  · right
    have hg : g x' = g y' := by
      by_contra h
      exact hcrit.1 (paste hcross f g (iff_of_false h hf))
    refine ⟨?_,fun f' h => hcrit.1 (paste hcross f' g (iff_of_true hg h))⟩
    rintro ⟨g'⟩
    let i : G.induce (sideB R x y) →g addEdge (G.induce (sideB R x y)) x' y' :=
      ⟨id,fun h => Or.inl h⟩
    have hn : x' ≠ y' := fun h => hxy (Subtype.ext (congrArg (Subtype.val : sideB R x y → V) h))
    exact hcrit.1 (paste hcross f (g'.comp i) (iff_of_false (g'.valid (Or.inr ⟨rfl,hn⟩)) hf))

private theorem spanning_is_full {V : Type} {G : SimpleGraph V} {T : G.Subgraph}
    (h : T.spanningCoe = G) (hne : ∀ x, ∃ y, G.Adj x y) : T = ⊤ := by
  apply le_antisymm le_top
  constructor
  · intro x _
    obtain ⟨y,hy⟩ := hne x
    exact T.edge_vert (show T.spanningCoe.Adj x y from h.symm ▸ hy)
  · intro a b hab
    exact (show T.spanningCoe.Adj a b from h.symm ▸ hab)

private theorem mask_spanning {V : Type} {G J : SimpleGraph V} (hLe : J ≤ G)
    (hc : Classical.choose criticalSpec G) (hn : ¬ J.Colorable 4) : J = G := by
  rw [Classical.choose_spec criticalSpec] at hc
  let T := G.toSubgraph J hLe
  have hT : T = ⊤ := by
    by_contra hh
    apply hn
    exact (hc.2 T hh).of_hom ⟨fun v => ⟨v,trivial⟩,fun h => h⟩
  exact congrArg Subgraph.spanningCoe hT

private theorem critical_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : Classical.choose criticalSpec G) : Classical.choose criticalSpec H := by
  rw [Classical.choose_spec criticalSpec] at h ⊢
  refine ⟨fun hc => h.1 (hc.of_hom e.toHom),fun T ht => ?_⟩
  let U := T.map e.symm.toHom
  have hU : U ≠ ⊤ := by
    intro he
    apply ht
    apply le_antisymm le_top
    constructor
    · intro v _
      have hv : e.symm v ∈ U.verts := he.symm ▸ trivial
      obtain ⟨w, hw, hwe⟩ := hv
      have hh : w = v := e.symm.injective hwe
      exact hh ▸ hw
    · intro a b hab
      have hh : U.Adj (e.symm a) (e.symm b) := he.symm ▸ e.symm.toHom.map_rel hab
      obtain ⟨c,d,hcd,hc,hd⟩ := hh
      have ec : c = a := e.symm.injective hc
      have ed : d = b := e.symm.injective hd
      exact ec ▸ ed ▸ hcd
  apply (h.2 U hU).of_hom
  exact ⟨fun v => ⟨e.symm v,⟨v,v.2,rfl⟩⟩,fun h => ⟨_,_,h,rfl,rfl⟩⟩

set_option maxHeartbeats 900000 in
private theorem factors_critical {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : Classical.choose criticalSpec G)
    {R : Set V} {x y : R} (hR : R ≠ univ) (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hcross : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y)
    (hex : ∃ b : ↥(Rᶜ : Set V), G.Adj x b)
    (hA : ¬ (addEdge (G.induce R) x y).Colorable 4) (hB : ¬ (merged G R x y).Colorable 4) :
    Classical.choose criticalSpec (addEdge (G.induce R) x y) ∧
      Classical.choose criticalSpec (merged G R x y) := by
  classical
  let H := addEdge (G.induce R) x y
  let K := merged G R x y
  obtain ⟨T,hT⟩ := critical_subgraph H hA
  obtain ⟨U,hU⟩ := critical_subgraph K hB
  have hnT : ¬ T.spanningCoe.Colorable 4 :=
    fun h => hT.1 (h.of_hom T.coeEmbeddingSpanningCoe.toHom)
  have hnU : ¬ U.spanningCoe.Colorable 4 :=
    fun h => hU.1 (h.of_hom U.coeEmbeddingSpanningCoe.toHom)
  have hG := hcrit
  rw [Classical.choose_spec criticalSpec] at hG
  have hxyT : T.spanningCoe.Adj x y := by
    by_contra hn
    apply hnT
    apply (proper_induce_colorable G hG.2 R hR).of_hom
    refine ⟨id,fun {a b} h => ?_⟩
    rcases (add_adj (G.induce R) a b x y).mp (T.spanningCoe_le h) with h' | ⟨h',_⟩
    · exact h'
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hn h).elim
      · exact (hn h.symm).elim
  let P : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧
        if ha : a ∈ R then
          if hb : b ∈ R then T.spanningCoe.Adj ⟨a,ha⟩ ⟨b,hb⟩
          else U.spanningCoe.Adj none (some ⟨b,hb⟩)
        else
          if hb : b ∈ R then U.spanningCoe.Adj (some ⟨a,ha⟩) none
          else U.spanningCoe.Adj (some ⟨a,ha⟩) (some ⟨b,hb⟩)
      symm := ⟨by
        intro a b h
        refine ⟨h.1.symm,?_⟩
        by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
        · simp only [dif_pos ha,dif_pos hb] at h ⊢
          exact h.2.symm
        · simp only [dif_pos ha,dif_neg hb] at h ⊢
          exact h.2.symm
        · simp only [dif_neg ha,dif_pos hb] at h ⊢
          exact h.2.symm
        · simp only [dif_neg ha,dif_neg hb] at h ⊢
          exact h.2.symm⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hP : P = G := by
    apply mask_spanning (J := P) (fun _ _ h => h.1) hcrit
    rintro ⟨g⟩
    let f (a : R) := g a.val
    let k (a : Option ↥(Rᶜ : Set V)) := match a with
      | none => f x
      | some b => g b.val
    by_cases hf : f x = f y
    · apply hnU
      refine ⟨Coloring.mk k ?_⟩
      rintro (_|a) (_|b) hab
      · exact (U.spanningCoe.loopless.irrefl _ hab).elim
      · rcases (show G.Adj x b ∨ G.Adj y b from U.spanningCoe_le hab) with hh | hh
        · apply g.valid (v := x.val) (w := b.val)
          refine ⟨hh,?_⟩
          simpa only [dif_neg (show b.val ∉ R from b.2),dif_pos x.2] using hab
        · change f x ≠ g b.val
          rw [hf]
          apply g.valid (v := y.val) (w := b.val)
          refine ⟨hh,?_⟩
          simpa only [dif_neg (show b.val ∉ R from b.2),dif_pos y.2] using hab
      · rcases (show G.Adj x a ∨ G.Adj y a from U.spanningCoe_le hab) with hh | hh
        · apply g.valid (v := a.val) (w := x.val)
          refine ⟨hh.symm,?_⟩
          simpa only [dif_neg (show a.val ∉ R from a.2),dif_pos x.2] using hab
        · change g a.val ≠ f x
          rw [hf]
          apply g.valid (v := a.val) (w := y.val)
          refine ⟨hh.symm,?_⟩
          simpa only [dif_neg (show a.val ∉ R from a.2),dif_pos y.2] using hab
      · have hg : G.Adj a b := U.spanningCoe_le hab
        apply g.valid (v := a.val) (w := b.val)
        refine ⟨hg,?_⟩
        simpa only [dif_neg (show a.val ∉ R from a.2),dif_neg (show b.val ∉ R from b.2)] using hab
    · apply hnT
      refine ⟨Coloring.mk f ?_⟩
      intro a b hab
      rcases (add_adj (G.induce R) a b x y).mp (T.spanningCoe_le hab) with h | ⟨he,_⟩
      · apply g.valid (v := a.val) (w := b.val)
        refine ⟨h,?_⟩
        simpa only [dif_pos a.2, dif_pos b.2] using hab
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hf
        · exact Ne.symm hf
  have hTspan : T.spanningCoe = H := by
    apply le_antisymm T.spanningCoe_le
    intro a b hab
    rcases (add_adj (G.induce R) a b x y).mp hab with h | ⟨he,_⟩
    · have hh : P.Adj a.val b.val := hP.symm ▸ h
      have hh' := hh.2
      simpa only [dif_pos a.2,dif_pos b.2] using hh'
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxyT
      · exact hxyT.symm
  have hUspan : U.spanningCoe = K := by
    apply le_antisymm U.spanningCoe_le
    rintro (_|a) (_|b) hab
    · exact hab.elim
    · rcases (show G.Adj x b ∨ G.Adj y b from hab) with h | h
      · have hh : P.Adj x.val b.val := hP.symm ▸ h
        simpa only [dif_neg (show b.val ∉ R from b.2),dif_pos x.2] using hh.2
      · have hh : P.Adj y.val b.val := hP.symm ▸ h
        simpa only [dif_neg (show b.val ∉ R from b.2),dif_pos y.2] using hh.2
    · rcases (show G.Adj x a ∨ G.Adj y a from hab) with h | h
      · have hh : P.Adj a.val x.val := hP.symm ▸ h.symm
        simpa only [dif_neg (show a.val ∉ R from a.2),dif_pos x.2] using hh.2
      · have hh : P.Adj a.val y.val := hP.symm ▸ h.symm
        simpa only [dif_neg (show a.val ∉ R from a.2),dif_pos y.2] using hh.2
    · have hh : P.Adj a.val b.val := hP.symm ▸ (show G.Adj a b from hab)
      simpa only [dif_neg (show a.val ∉ R from a.2),dif_neg (show b.val ∉ R from b.2)] using hh.2
  have hNbr (a : V) : ∃ b, G.Adj a b := by
    have hh := min_degree_of_critical hcrit a
    rw [Classical.choose_spec degreeSpec] at hh
    change 4 ≤ (G.neighborSet a).ncard at hh
    exact (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (G.neighborSet a).ncard by omega)
  have hTfull : T = ⊤ := by
    apply spanning_is_full hTspan
    intro a
    by_cases hax : a = x
    · exact ⟨y,hax.symm ▸ (Or.inr ⟨rfl,hxy⟩ : H.Adj x y)⟩
    by_cases hay : a = y
    · exact ⟨x,hay.symm ▸ (Or.inr ⟨Sym2.eq_swap,hxy.symm⟩ : H.Adj y x)⟩
    obtain ⟨b,hb⟩ := hNbr a
    by_cases hb' : b ∈ R
    · exact ⟨⟨b,hb'⟩,Or.inl hb⟩
    · exact ((hcross a ⟨b,hb'⟩ hb).elim hax hay).elim
  have hUfull : U = ⊤ := by
    apply spanning_is_full hUspan
    rintro (_|a)
    · obtain ⟨b,hb⟩ := hex
      exact ⟨some b,Or.inl hb⟩
    · obtain ⟨b,hb⟩ := hNbr a
      by_cases hb' : b ∈ R
      · rcases hcross ⟨b,hb'⟩ a hb.symm with he | he
        · exact ⟨none,Or.inl ((congrArg (Subtype.val : R → V) he) ▸ hb.symm)⟩
        · exact ⟨none,Or.inr ((congrArg (Subtype.val : R → V) he) ▸ hb.symm)⟩
      · exact ⟨some ⟨b,hb'⟩,hb⟩
  rw [hTfull] at hT
  rw [hUfull] at hU
  refine ⟨critical_of_iso Subgraph.topIso ?_,critical_of_iso Subgraph.topIso ?_⟩
  · rw [Classical.choose_spec criticalSpec]
    exact hT
  · rw [Classical.choose_spec criticalSpec]
    exact hU

private theorem boundary_hits {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hcrit : Classical.choose criticalSpec G) (hR : R ≠ univ) (hne : x ≠ y)
    (cut : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y) :
    ∃ b : ↥(Rᶜ : Set V), G.Adj x b := by
  classical
  by_contra! hn
  rw [Classical.choose_spec criticalSpec] at hcrit
  have hB : sideB R y y ≠ univ := by
    intro h
    have hh : x.val ∈ sideB R y y := h.symm ▸ trivial
    rcases hh with hh | hh | hh
    · exact hh x.2
    · exact hne (Subtype.ext hh)
    · exact hne (Subtype.ext hh)
  obtain ⟨f⟩ := proper_induce_colorable G hcrit.2 R hR
  obtain ⟨g⟩ := proper_induce_colorable G hcrit.2 (sideB R y y) hB
  apply hcrit.1
  apply paste (x := y) (y := y) ?_ f g
  · simp
  · intro a b hab
    rcases cut a b hab with rfl | h
    · exact (hn b hab).elim
    · exact Or.inl h

private noncomputable def mergeMap {V : Type} (R : Set V) (v : V) : Option ↥(Rᶜ : Set V) := by
  classical
  exact if hv : v ∈ R then none else some ⟨v,hv⟩

private theorem merged_edge_image {V : Type} {G : SimpleGraph V} {R : Set V} (x y : R) :
    (merged G R x y).edgeSet ⊆ Sym2.map (mergeMap R) '' (G.edgeSet \ inducedEdges G R) := by
  classical
  let E := G.edgeSet \ inducedEdges G R
  have he (a b : V) (hab : G.Adj a b) (h : a ∉ R ∨ b ∉ R) : s(a,b) ∈ E := by
    refine ⟨hab,fun h' => ?_⟩
    have hh := mem_inducedEdges.mp h'
    exact h.elim (fun ha => ha hh.2.1) (fun hb => hb hh.2.2)
  intro e h
  induction e using Sym2.ind with
  | h a b =>
      rcases a with _ | a <;> rcases b with _ | b
      · exact h.elim
      · rcases (show G.Adj x b ∨ G.Adj y b from h) with hh | hh
        · exact ⟨s(x.val,b.val),he _ _ hh (Or.inr b.2),
            by rw [Sym2.map_mk]; simp [mergeMap,x.2,show b.val ∉ R from b.2]⟩
        · exact ⟨s(y.val,b.val),he _ _ hh (Or.inr b.2),
            by rw [Sym2.map_mk]; simp [mergeMap,y.2,show b.val ∉ R from b.2]⟩
      · rcases (show G.Adj x a ∨ G.Adj y a from h) with hh | hh
        · exact ⟨s(a.val,x.val),he _ _ hh.symm (Or.inl a.2),
            by rw [Sym2.map_mk]; simp [mergeMap,x.2,show a.val ∉ R from a.2]⟩
        · exact ⟨s(a.val,y.val),he _ _ hh.symm (Or.inl a.2),
            by rw [Sym2.map_mk]; simp [mergeMap,y.2,show a.val ∉ R from a.2]⟩
      · exact ⟨s(a.val,b.val),he _ _ h (Or.inl a.2),
          by rw [Sym2.map_mk]; simp [mergeMap,show a.val ∉ R from a.2,show b.val ∉ R from b.2]⟩

private theorem merged_edge_bound {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (x y : R) : (merged G R x y).edgeSet.ncard + (G.induce R).edgeSet.ncard ≤ G.edgeSet.ncard := by
  let E := G.edgeSet \ inducedEdges G R
  have hsub := merged_edge_image (G := G) x y
  have hle := (Set.ncard_le_ncard hsub).trans Set.ncard_image_le
  change (merged G R x y).edgeSet.ncard ≤ E.ncard at hle
  have hc := Set.ncard_sdiff_add_ncard_of_subset
    (show inducedEdges G R ⊆ G.edgeSet from fun _ he => he.1)
  change E.ncard + (inducedEdges G R).ncard = _ at hc
  rw [inducedEdges_card] at hc
  omega

private theorem compose_back {V : Type} {G : SimpleGraph V} {R : Set V} {x y : R}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y)
    (hcut : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y)
    (hx : ∃ b : ↥(Rᶜ : Set V), G.Adj x b) (hy : ∃ b : ↥(Rᶜ : Set V), G.Adj y b)
    (hNoCommon : ∀ b : ↥(Rᶜ : Set V), ¬ (G.Adj x b ∧ G.Adj y b))
    (hA : Ore (addEdge (G.induce R) x y)) (hB : Ore (merged G R x y)) : Ore G := by
  classical
  let A := addEdge (G.induce R) x y
  let B := merged G R x y
  let W := Option ↥(Rᶜ : Set V)
  let p : {n : W // n ≠ none} → ↥(Rᶜ : Set V)
    | ⟨none,h⟩ => (h rfl).elim
    | ⟨some b,_⟩ => b
  let eB : {n : W // n ≠ none} ≃ ↥(Rᶜ : Set V) :=
    ⟨p,fun b => ⟨some b,by simp⟩,by
      rintro ⟨_|b,h⟩
      · exact (h rfl).elim
      · rfl,fun _ => rfl⟩
  have heB (b : {n : W // n ≠ none}) : b.val = some (eB b) := by
    rcases b with ⟨_|u,h⟩
    · exact (h rfl).elim
    · rfl
  let S : Set W := {a | ∃ b : ↥(Rᶜ : Set V), a = some b ∧ G.Adj x b}
  let e : R ⊕ {n : W // n ≠ none} ≃ V :=
    (Equiv.sumCongr (Equiv.refl R) eB).trans (Equiv.Set.sumCompl R)
  dsimp only [Ore] at *
  rw [Classical.choose_spec oreSpec] at hA hB ⊢
  intro P base step
  refine step R W V A B G x y none S e (hA P base step) (hB P base step)
    (Or.inr ⟨rfl,hxy⟩) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨b,h⟩ := hx
    exact ⟨some b,⟨b,rfl,h⟩,Or.inl h⟩
  · obtain ⟨b,h⟩ := hy
    refine ⟨some b,?_,Or.inr h⟩
    rintro ⟨c,hc,hc'⟩
    exact hNoCommon b ⟨(Option.some.inj hc).symm ▸ hc',h⟩
  · intro a b
    change G.Adj a b ↔ _
    rw [add_adj]
    constructor
    · intro h
      refine ⟨Or.inl h,fun hh => ?_⟩
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hna h
      · exact hna h.symm
    · rintro ⟨h | ⟨he,_⟩,hn⟩
      · exact h
      · exact (hn he).elim
  · intro a b
    change G.Adj (eB a).val (eB b).val ↔ B.Adj a.val b.val
    rw [heB a,heB b]
    rfl
  · intro a b
    change G.Adj a.val (eB b).val ↔ B.Adj none b.val ∧
      (a = x ∧ b.val ∈ S ∨ a = y ∧ b.val ∉ S)
    have hb : b.val ∈ S ↔ G.Adj x (eB b).val := by
      rw [heB b]
      constructor
      · rintro ⟨u,hu,h⟩
        exact (Option.some.inj hu).symm ▸ h
      · exact fun h => ⟨_,rfl,h⟩
    have hb' : B.Adj none b.val ↔ G.Adj x (eB b).val ∨ G.Adj y (eB b).val := by
      rw [heB b]
      rfl
    rw [hb,hb']
    constructor
    · intro h
      rcases hcut a (eB b) h with rfl | rfl
      · exact ⟨Or.inl h,Or.inl ⟨rfl,h⟩⟩
      · exact ⟨Or.inr h,Or.inr ⟨rfl,fun hh => hNoCommon (eB b) ⟨hh,h⟩⟩⟩
    · rintro ⟨hc,⟨rfl,he⟩ | ⟨rfl,he⟩⟩
      · exact he
      · exact hc.resolve_left he

private theorem contradiction_of_factors {V : Type} [Fintype V] {G : SimpleGraph V}
    (density : Classical.choose densitySpec) (minimum : Classical.choose minimalSpec G)
    {R : Set V} {x y : R} (hR : R ≠ univ) (hRcard : 3 ≤ R.ncard) (hxy : x ≠ y)
    (hna : ¬ G.Adj x y)
    (hcut : ∀ (a : R) (b : ↥(Rᶜ : Set V)), G.Adj a b → a = x ∨ a = y)
    (hA : ¬ (addEdge (G.induce R) x y).Colorable 4)
    (hB : ¬ (merged G R x y).Colorable 4) : False := by
  classical
  let A := addEdge (G.induce R) x y
  let B := merged G R x y
  letI : Fintype R := Fintype.ofFinite _
  letI : Fintype ↥(Rᶜ : Set V) := Fintype.ofFinite _
  have hn := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at hn
  have hx := boundary_hits hn.1.1 hR hxy hcut
  have hy := boundary_hits hn.1.1 hR hxy.symm (fun a b h => (hcut a b h).symm)
  obtain ⟨ha,hb⟩ := factors_critical hn.1.1 hR hxy hna hcut hx hA hB
  have hEdge := merged_edge_bound (G := G) x y
  change B.edgeSet.ncard + (G.induce R).edgeSet.ncard ≤ G.edgeSet.ncard at hEdge
  have hAedge : A.edgeSet.ncard = (G.induce R).edgeSet.ncard + 1 := add_card (G.induce R) hxy hna
  have hSum := Set.ncard_add_ncard_compl R
  rw [Nat.card_eq_fintype_card] at hSum
  have hAc : Fintype.card R = R.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hBc : Fintype.card (Option ↥(Rᶜ : Set V)) = Rᶜ.ncard + 1 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hAs : Fintype.card R < Fintype.card V := by
    rw [hAc,← Nat.card_eq_fintype_card]
    exact Set.ncard_lt_card hR
  have hBs : Fintype.card (Option ↥(Rᶜ : Set V)) < Fintype.card V := by omega
  rw [Classical.choose_spec densitySpec] at density
  have haD := density R A (Or.inl ha)
  have hbD := density (Option ↥(Rᶜ : Set V)) B (Or.inl hb)
  have oreA : Ore A := by
    by_contra h
    apply hn.2 R A (by
      simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec]
      exact Prod.Lex.left _ _ hAs)
    exact ⟨ha,h,by omega⟩
  have oreB : Ore B := by
    by_contra h
    apply hn.2 (Option ↥(Rᶜ : Set V)) B (by
      simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec]
      exact Prod.Lex.left _ _ hBs)
    exact ⟨hb,h,by omega⟩
  have hNoCommon (b : ↥(Rᶜ : Set V)) : ¬ (G.Adj x b ∧ G.Adj y b) := by
    intro hcommon
    -- A common neighbor gives a second edge lost under the identification.
    let E := G.edgeSet \ inducedEdges G R
    let q := mergeMap R
    have hremove : B.edgeSet ⊆ Sym2.map q '' (E \ {s(x.val,b.val)}) := by
      intro e he
      obtain ⟨d,hd,hde⟩ := merged_edge_image (G := G) x y he
      by_cases h : d = s(x.val,b.val)
      · refine ⟨s(y.val,b.val), ⟨⟨hcommon.2,fun h => b.2 (mem_inducedEdges.mp h).2.2⟩,?_⟩,?_⟩
        · intro he
          rcases Sym2.eq_iff.mp he with ⟨h₁,_⟩ | ⟨h₁,_⟩
          · exact hxy (Subtype.ext h₁.symm)
          · exact b.2 (h₁ ▸ y.2)
        · rw [← hde,h,Sym2.map_mk,Sym2.map_mk]
          simp [q,mergeMap,x.2,y.2]
      · exact ⟨d,⟨hd,h⟩,hde⟩
    have hh := (Set.ncard_le_ncard hremove).trans Set.ncard_image_le
    have hE : s(x.val,b.val) ∈ E :=
      ⟨hcommon.1,fun he => b.2 (mem_inducedEdges.mp he).2.2⟩
    have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hE)
    rw [Set.ncard_singleton] at hc
    have hEcard := Set.ncard_sdiff_add_ncard_of_subset
      (show inducedEdges G R ⊆ G.edgeSet from fun _ h => h.1)
    change E.ncard + (inducedEdges G R).ncard = _ at hEcard
    rw [inducedEdges_card] at hEcard
    omega
  exact hn.1.2.1 (compose_back hxy hna hcut hx hy hNoCommon oreA oreB)

private theorem choose_pair {V : Type} [Fintype V] {R B : Set V}
    (hR : 3 ≤ R.ncard) (hB : B.ncard ≤ 2) (hSub : B ⊆ R) :
    ∃ x y : R, x ≠ y ∧ ∀ b ∈ B, b = x.val ∨ b = y.val := by
  classical
  interval_cases h : B.ncard
  · skip
    rw [Set.ncard_eq_zero] at h
    have h' : 2 < R.ncard := hR
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).mp h'
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun he => hxy (congrArg Subtype.val he),
      fun b hb => (h ▸ hb : b ∈ (∅ : Set V)).elim⟩
  · skip
    obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp h
    have hxR : x ∈ R := hSub (hx.symm ▸ Set.mem_singleton x)
    have hh := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxR)
    rw [Set.ncard_singleton] at hh
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (R \ {x}).ncard)
    refine ⟨⟨x,hxR⟩,⟨y,hy.1⟩,fun h => hy.2 ((congrArg Subtype.val h).symm),?_⟩
    intro b hb
    rw [hx] at hb
    exact Or.inl hb
  · skip
    obtain ⟨x,y,hxy,he⟩ := Set.ncard_eq_two.mp h
    have hx : x ∈ B := he.symm ▸ Set.mem_insert _ _
    have hy : y ∈ B := he.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    refine ⟨⟨x,hSub hx⟩,⟨y,hSub hy⟩,fun h => hxy (congrArg Subtype.val h),?_⟩
    intro b hb
    rw [he,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    exact hb

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro density _ V _ G minimum R hR hRc
  let B := Classical.choose borderSpec G R
  have hSub : B ⊆ R := by
    dsimp only [B]
    rw [Classical.choose_spec borderSpec]
    exact fun _ h => h.1
  by_contra! hn
  change B.ncard < 3 at hn
  obtain ⟨x,y,hxy,hcover⟩ := choose_pair hRc (by omega : B.ncard ≤ 2) hSub
  have hcut (a : R) (b : ↥(Rᶜ : Set V)) (h : G.Adj a b) : a = x ∨ a = y := by
    have ha : a.val ∈ B := by
      dsimp only [B]
      rw [Classical.choose_spec borderSpec]
      exact ⟨a.2,b,b.2,h⟩
    exact (hcover a ha).imp Subtype.ext Subtype.ext
  let S := sideB R x y
  let x' : S := ⟨x,Or.inr (Or.inl rfl)⟩
  let y' : S := ⟨y,Or.inr (Or.inr rfl)⟩
  have hS : S ≠ univ := by
    intro h
    have hh : R ⊆ {x.val,y.val} := by
      intro a ha
      have hs : a ∈ S := h.symm ▸ trivial
      exact hs.resolve_left (fun hn => hn ha)
    have hc := Set.ncard_le_ncard hh
    rw [Set.ncard_pair (fun he => hxy (Subtype.ext he))] at hc
    omega
  have hbad := minimum
  rw [Classical.choose_spec minimalSpec,Classical.choose_spec badSpec] at hbad
  have hcrit := hbad.1.1
  rcases factors_no_color hcrit hR hS hxy hcut with ⟨hna,⟨ha,hb⟩ | ⟨ha,_⟩⟩
  · exact contradiction_of_factors density minimum hR hRc hxy hna hcut ha hb
  · have hsxy : x' ≠ y' := fun h => hxy (Subtype.ext (congrArg (Subtype.val : S → V) h))
    have hsCut (a : S) (b : ↥(Sᶜ : Set V)) (h : G.Adj a b) : a = x' ∨ a = y' := by
      have hb : b.val ∈ R := by
        by_contra hn
        exact b.2 (Or.inl hn)
      rcases a.2 with hna | hae | hae
      · rcases hcut ⟨b.val,hb⟩ ⟨a.val,hna⟩ h.symm with hh | hh
        · exact (b.2 (Or.inr (Or.inl (congrArg (Subtype.val : R → V) hh)))).elim
        · exact (b.2 (Or.inr (Or.inr (congrArg (Subtype.val : R → V) hh)))).elim
      · exact Or.inl (Subtype.ext hae)
      · exact Or.inr (Subtype.ext hae)
    have he : sideB S x' y' = R := by
      ext a
      constructor
      · rintro (hs | hs | hs)
        · by_contra hn
          exact hs (Or.inl hn)
        · exact hs.symm ▸ x.2
        · exact hs.symm ▸ y.2
      · intro hr
        by_cases hs : a ∈ S
        · exact Or.inr (hs.resolve_left (fun hn => hn hr))
        · exact Or.inl hs
    have hScard : 3 ≤ S.ncard := by
      have hcomp : (Rᶜ : Set V).Nonempty := by
        by_contra hn
        apply hR
        exact Set.eq_univ_of_forall (fun a => Classical.byContradiction (fun ha => hn ⟨a,ha⟩))
      obtain ⟨b,hb⟩ := hcomp
      have hPair : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have h0 : ({x.val,y.val} : Set V).ncard = 2 := Set.ncard_pair hPair
      have h1 : b ∉ ({x.val,y.val} : Set V) := by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact hb x.2
        · exact hb y.2
      have hsub : insert b ({x.val,y.val} : Set V) ⊆ S := by
        intro a ha
        rw [Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · exact Or.inl hb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hl := Set.ncard_le_ncard hsub
      rw [Set.ncard_insert_of_notMem h1,h0] at hl
      exact hl
    have hSS : sideB S x' y' ≠ univ := he.symm ▸ hR
    rcases factors_no_color hcrit hS hSS hsxy hsCut with ⟨hna',⟨ha',hb'⟩ | ⟨_,hall⟩⟩
    · exact contradiction_of_factors density minimum hS hScard hsxy hna' hsCut ha' hb'
    · rw [Classical.choose_spec criticalSpec] at hcrit
      obtain ⟨f⟩ := proper_induce_colorable G hcrit.2 S hS
      exact ha (mode_left hsxy f (hall f))
