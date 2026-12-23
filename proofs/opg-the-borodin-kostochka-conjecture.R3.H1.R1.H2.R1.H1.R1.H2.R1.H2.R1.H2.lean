import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem induced_edge_ncard {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).edgeSet.ncard = (G.induce S).edgeSet.ncard := by
  classical
  let J := (⊤ : G.Subgraph).induce S
  have h : J.edgeSet.ncard = J.coe.edgeSet.ncard := by
    rw [← J.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
  exact h.trans (congrArg (fun K : SimpleGraph S => K.edgeSet.ncard) (G.induce_eq_coe_induce_top S).symm)

open Classical in
/-- Replacement accounting, allowing edges whose image misses the chosen set
to be removed from the covering set. -/
private theorem replacement_account
    {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V)
    (φ : (G.induce R).Coloring (Fin 4)) (Y : SimpleGraph ({a : V // a ∉ R} ⊕ Fin 4))
    (hOutside : ∀ a b, Y.Adj (.inl a) (.inl b) ↔ G.Adj a b)
    (hCross : ∀ a i, Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i)
    (hClique : ∀ i j, Y.Adj (.inr i) (.inr j) ↔ i ≠ j)
    (T : Set ({a : V // a ∉ R} ⊕ Fin 4)) (D : Set (Sym2 V)) :
    let U := R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ T}
    let C := {i : Fin 4 | Sum.inr i ∈ T}
    let chooseColor (x : V) : {a : V // a ∉ R} ⊕ Fin 4 :=
      if hx : x ∈ R then .inr (φ ⟨x, hx⟩) else .inl ⟨x, hx⟩
    D ⊆ ((⊤ : G.Subgraph).induce U).edgeSet \ ((⊤ : G.Subgraph).induce R).edgeSet →
    (∀ e ∈ D, ∃ x ∈ e, chooseColor x ∉ T) →
    U.ncard + C.ncard = R.ncard + T.ncard ∧
    (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard + D.ncard ≤
      (G.induce U).edgeSet.ncard + C.ncard.choose 2 := by
  classical
  intro _ _ _ hD hMiss
  let A := {a : V // a ∉ R}
  let P : Set A := {a | Sum.inl a ∈ T}
  let C : Set (Fin 4) := {i | Sum.inr i ∈ T}
  let U : Set V := R ∪ {x : V | ∃ hx : x ∉ R, Sum.inl ⟨x, hx⟩ ∈ T}
  change U.ncard + C.ncard = R.ncard + T.ncard ∧ _
  have hU : U = R ∪ Subtype.val '' P := by
    ext x
    refine or_congr Iff.rfl ?_
    exact ⟨fun ⟨hx, ht⟩ => ⟨⟨x, hx⟩, ht, rfl⟩, fun ⟨a, ha, hx⟩ => by
      subst x
      exact ⟨a.2, ha⟩⟩
  have hUDisj : Disjoint R (Subtype.val '' P) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨a, _, rfl⟩
    exact a.2 hx
  have hT : T = Sum.inl '' P ∪ Sum.inr '' C := by
    ext t
    cases t <;> simp [P, C]
  have hTDisj : Disjoint (Sum.inl '' P : Set (A ⊕ Fin 4)) (Sum.inr '' C) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, _, rfl⟩ ⟨i, _, h⟩
    cases h
  refine ⟨?_, ?_⟩
  · rw [hU, hT, Set.ncard_union_eq hUDisj, Set.ncard_union_eq hTDisj,
      Set.ncard_image_of_injective _ Subtype.coe_injective,
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    omega
  let G₀ := ((⊤ : G.Subgraph).induce R).edgeSet
  let G₁ := ((⊤ : G.Subgraph).induce U).edgeSet
  let Y₁ := ((⊤ : Y.Subgraph).induce T).edgeSet
  let chooseColor (x : V) : A ⊕ Fin 4 :=
    if hx : x ∈ R then .inr (φ ⟨x, hx⟩) else .inl ⟨x, hx⟩
  let Cₑ : Set (Sym2 (A ⊕ Fin 4)) :=
    Sym2.map (fun i : C => Sum.inr i.val) '' (⊤ : SimpleGraph C).edgeSet
  let B := G₁ \ G₀
  have hGsub : G₀ ⊆ G₁ := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hab⟩ := (show a ∈ R ∧ b ∈ R ∧ G.Adj a b from he)
      exact ⟨Or.inl ha, Or.inl hb, hab⟩
  have hGB : B.ncard + G₀.ncard = G₁.ncard := Set.ncard_sdiff_add_ncard_of_subset hGsub G₁.toFinite
  have hCₑ : Cₑ.ncard ≤ C.ncard.choose 2 := by
    have hCount : (⊤ : SimpleGraph C).edgeSet.ncard = C.ncard.choose 2 := by
      simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, Set.fintypeCard_eq_ncard]
        using (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := C))
    exact (Set.ncard_image_le (f := Sym2.map (fun i : C => Sum.inr i.val))
      (s := (⊤ : SimpleGraph C).edgeSet)).trans_eq hCount
  have hYcover : Y₁ ⊆ Sym2.map chooseColor '' B ∪ Cₑ := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ha, hb, hab⟩ := (show a ∈ T ∧ b ∈ T ∧ Y.Adj a b from he)
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hAdj := (hOutside a b).mp hab
          refine Or.inl ⟨s((a : V), (b : V)), ⟨⟨Or.inr ⟨a.2, ha⟩,
            Or.inr ⟨b.2, hb⟩, hAdj⟩, fun h => a.2 h.1⟩, ?_⟩
          simp [chooseColor, a.2, b.2]
        | inr j =>
          obtain ⟨v, hv, hvj⟩ := (hCross a j).mp hab
          refine Or.inl ⟨s((a : V), (v : V)), ⟨⟨Or.inr ⟨a.2, ha⟩,
            Or.inl v.2, hv⟩, fun h => a.2 h.1⟩, ?_⟩
          simp [chooseColor, a.2, v.2, hvj]
      | inr i =>
        cases b with
        | inl b =>
          obtain ⟨v, hv, hvi⟩ := (hCross b i).mp hab.symm
          refine Or.inl ⟨s((v : V), (b : V)), ⟨⟨Or.inl v.2,
            Or.inr ⟨b.2, hb⟩, hv.symm⟩, fun h => b.2 h.2.1⟩, ?_⟩
          simp [chooseColor, b.2, v.2, hvi]
        | inr j =>
          have hij : (⟨i, ha⟩ : C) ≠ ⟨j, hb⟩ :=
            fun h => (hClique i j).mp hab (congrArg Subtype.val h)
          exact Or.inr ⟨s((⟨i, ha⟩ : C), (⟨j, hb⟩ : C)),
            show (⊤ : SimpleGraph C).Adj ⟨i, ha⟩ ⟨j, hb⟩ from hij, rfl⟩
  have hCover : Y₁ ⊆ Sym2.map chooseColor '' (B \ D) ∪ Cₑ := by
    intro e he
    rcases hYcover he with ⟨d, hd, rfl⟩ | hc
    · refine Or.inl ⟨d, ⟨hd, fun hdD => ?_⟩, rfl⟩
      obtain ⟨x, hx, hxT⟩ := hMiss d hdD
      apply hxT
      have hx' : chooseColor x ∈ Sym2.map chooseColor d := Sym2.mem_map.mpr ⟨x, hx, rfl⟩
      have hEnds : ∀ e ∈ Y₁, ∀ z ∈ e, z ∈ T := by
        intro e he z hz
        induction e using Sym2.ind with
        | h a b =>
          obtain ⟨ha, hb, _⟩ := (show a ∈ T ∧ b ∈ T ∧ Y.Adj a b from he)
          rcases Sym2.mem_iff.mp hz with h | h
          · exact h.symm ▸ ha
          · exact h.symm ▸ hb
      exact hEnds _ he _ hx'
    · exact Or.inr hc
  have hYCard : Y₁.ncard ≤ (B \ D).ncard + Cₑ.ncard :=
    (Set.ncard_le_ncard hCover).trans
      (Set.ncard_union_le _ _ |>.trans (Nat.add_le_add_right Set.ncard_image_le _))
  have hDiff : (B \ D).ncard + D.ncard = B.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hD B.toFinite
  change (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard + D.ncard ≤
    (G.induce U).edgeSet.ncard + C.ncard.choose 2
  rw [← induced_edge_ncard G R, ← induced_edge_ncard Y T, ← induced_edge_ncard G U]
  change G₀.ncard + Y₁.ncard + D.ncard ≤ G₁.ncard + C.ncard.choose 2
  omega

private theorem density_witness :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.edgeSet.ncard < G.edgeSet.ncard →
      ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
      18 * Fintype.card W ≤ 8 * J.edgeSet.ncard + 10) →
    ∀ (W : Type) [Fintype W] (Y : SimpleGraph W), Y.edgeSet.ncard < G.edgeSet.ncard →
      ¬ Y.Colorable 4 → ∃ T : Set W, ¬ (Y.induce T).Colorable 4 ∧
        18 * T.ncard ≤ 8 * (Y.induce T).edgeSet.ncard + 10 := by
  classical
  intro V _ G hMinimal W _ Y hEdges hNo
  let noncolorable : Set Y.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hTop : (⊤ : Y.Subgraph) ∈ noncolorable := by
    intro h
    apply hNo
    exact h.of_hom ⟨fun v => ⟨v, Set.mem_univ v⟩, fun ha => ha⟩
  obtain ⟨S, hS, hMin⟩ := noncolorable.toFinite.exists_minimal ⟨⊤, hTop⟩
  have hCrit : ∀ T : S.coe.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
    intro T hT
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
        U ≤ (⊤ : S.coe.Subgraph).map S.hom := SimpleGraph.Subgraph.map_mono le_top
        _ = S := S.map_hom_top
    have hEq : U = S := le_antisymm hLe (hMin hU hLe)
    apply hT
    apply le_antisymm le_top
    constructor
    · intro v _
      have hvU : (v : W) ∈ U.verts := hEq.symm ▸ v.2
      obtain ⟨w, hw, hwv⟩ := hvU
      have he : w = v := Subtype.ext hwv
      exact he ▸ hw
    · intro a b hab
      have habU : U.Adj a b := hEq.symm ▸ (show S.Adj a b from hab)
      obtain ⟨a', b', hAdj, ha, hb⟩ := habU
      have ha' : a' = a := Subtype.ext ha
      have hb' : b' = b := Subtype.ext hb
      simpa only [ha', hb'] using hAdj
  have hSEdges : S.coe.edgeSet.ncard = S.edgeSet.ncard := by
    rw [← S.image_coe_edgeSet_coe]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)).symm
  have hSY : S.edgeSet.ncard ≤ Y.edgeSet.ncard := Set.ncard_le_ncard S.edgeSet_subset
  have hSmall : S.coe.edgeSet.ncard < G.edgeSet.ncard := by omega
  let : Fintype S.verts := Fintype.ofFinite _
  have hBound := hMinimal S.verts S.coe hSmall hS hCrit
  have hLe : S.coe ≤ Y.induce S.verts := fun _ _ h => S.adj_sub h
  have hCard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hLe)
  refine ⟨S.verts, fun h => hS (h.mono_left hLe), ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  omega

private theorem univ_edges {V : Type} [Fintype V] (G : SimpleGraph V) :
    (G.induce (Set.univ : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using
    G.induceUnivIso.card_edgeFinset_eq

private theorem noncolorable_ncard {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set V) (h : ¬ (G.induce S).Colorable 4) : 5 ≤ S.ncard := by
  classical
  let : Fintype S := Fintype.ofFinite S
  by_contra! hs
  exact h (SimpleGraph.Colorable.mono (by rw [Set.fintypeCard_eq_ncard]; omega)
    (G.induce S).colorable_of_fintype)

private theorem auxiliary_induced_edges {V : Type} [Finite V] (G : SimpleGraph V)
    (R : Set V) (a b : R) (S : Set R) :
    (((G.induce R) ⊔ SimpleGraph.edge a b).induce S).edgeSet.ncard ≤
      (G.induce (Subtype.val '' S)).edgeSet.ncard + 1 := by
  classical
  let H := ((G.induce R) ⊔ SimpleGraph.edge a b).induce S
  let U := Subtype.val '' S
  let f : S → V := fun x => x.val.val
  have hf : Function.Injective f := Subtype.coe_injective.comp Subtype.coe_injective
  have hSub : Sym2.map f '' H.edgeSet ⊆ insert s(a.val, b.val)
      ((⊤ : G.Subgraph).induce U).edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y =>
      rcases (show G.Adj (f x) (f y) ∨ (SimpleGraph.edge a b).Adj x.val y.val from he)
        with hxy | hxy
      · exact Or.inr ⟨⟨x.val, x.2, rfl⟩, ⟨y.val, y.2, rfl⟩, hxy⟩
      · have heq := ((SimpleGraph.adj_edge a b).mp hxy).1
        exact Or.inl (by simpa [f] using congrArg (Sym2.map (Subtype.val : R → V)) heq.symm)
  have hBound := (Set.ncard_le_ncard hSub).trans
    (Set.ncard_insert_le s(a.val, b.val) ((⊤ : G.Subgraph).induce U).edgeSet)
  rwa [Set.ncard_image_of_injective _ (Sym2.map.injective hf), induced_edge_ncard] at hBound

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hReplace V _ G hG
  dsimp only
  intro R hR hR5 hMin hLow hHigh ⟨a, ha, b, hb, hab, hAux⟩
  let p (U : Set V) : ℤ := 18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
  change 18 < p R at hLow
  change p R ≤ 24 at hHigh
  have hCrit : ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := hG.1.1
  have hProper (S : Set V) (hS : S ≠ Set.univ) : (G.induce S).Colorable 4 := by
    rw [G.induce_eq_coe_induce_top]
    apply hCrit.2
    intro h
    exact hS (by simpa using (congrArg SimpleGraph.Subgraph.verts h))
  have hDensity (W : Type) [Fintype W] (J : SimpleGraph W)
      (hE : J.edgeSet.ncard < G.edgeSet.ncard) (hn : ¬ J.Colorable 4)
      (hp : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) :
      18 * Fintype.card W ≤ 8 * J.edgeSet.ncard + 10 := by
    have h := hG.2 W J (Or.inl hE)
    by_contra! hBad
    exact h ⟨⟨hn, hp⟩, hBad⟩
  have hWhole : 10 < p Set.univ := by
    have hSparse : 8 * G.edgeSet.ncard + 10 < 18 * Fintype.card V := hG.1.2
    simp only [p, Set.ncard_univ, Nat.card_eq_fintype_card, univ_edges]
    omega
  let : Fintype R := Fintype.ofFinite R
  let a' : R := ⟨a, ha⟩
  let b' : R := ⟨b, hb⟩
  let H := (G.induce R) ⊔ SimpleGraph.edge a' b'
  have hHsmall : H.edgeSet.ncard < G.edgeSet.ncard := by
    let f (x : V) : Fin 4 := if x = a then 1 else 0
    have hfa : f a ≠ f b := by simp [f, hab.symm]
    obtain ⟨x, hx, y, hy, hxy, hfx⟩ := hAux f hfa 0
    obtain ⟨z, hz, w, hw, hzw, hfz⟩ := hAux f hfa 1
    have hxEq : x = a := by simpa [f] using hfx
    have hzNe : z ≠ a := by intro h; exact hfz (by simp [f, h])
    let B := ((⊤ : G.Subgraph).induce R).edgeSet
    have hxyB : s(x, y) ∉ B := fun h => hy (show y ∈ R ∧ x ∈ R ∧ G.Adj y x from
      (Sym2.eq_swap ▸ h : s(y, x) ∈ B)).1
    have hzwB : s(z, w) ∉ B := fun h => hw (show z ∈ R ∧ w ∈ R ∧ G.Adj z w from h).2.1
    have hNe : s(x, y) ≠ s(z, w) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
      · exact hzNe (h.symm.trans hxEq)
      · exact hw (h ▸ hx)
    have hSub : insert s(x, y) (insert s(z, w) B) ⊆ G.edgeSet := by
      intro e he
      rcases he with he | he | he
      · subst e; exact hxy
      · subst e; exact hzw
      · exact (((⊤ : G.Subgraph).induce R).edgeSet_subset he)
    have hCount := Set.ncard_le_ncard hSub
    rw [Set.ncard_insert_of_notMem (by
      intro h
      rcases h with h | h
      · exact hNe h
      · exact hxyB h),
      Set.ncard_insert_of_notMem hzwB] at hCount
    change B.ncard + 1 + 1 ≤ G.edgeSet.ncard at hCount
    rw [show B.ncard = (G.induce R).edgeSet.ncard from induced_edge_ncard G R] at hCount
    have hUpper : H.edgeSet.ncard ≤ (G.induce R).edgeSet.ncard + 1 := by
      have h := auxiliary_induced_edges G R a' b' Set.univ
      rw [univ_edges] at h
      have hImg : Subtype.val '' (Set.univ : Set R) = R := by ext x; simp
      rwa [hImg] at h
    omega
  have hHcol : H.Colorable 4 := by
    by_contra hNo
    obtain ⟨S, hSn, hPot⟩ := density_witness V G hDensity R H hHsmall hNo
    let U := Subtype.val '' S
    have hUsub : U ⊆ R := by rintro _ ⟨v, _, rfl⟩; exact v.2
    have hUniv : U ≠ Set.univ := fun h => hR (Set.eq_univ_of_univ_subset (h ▸ hUsub))
    have hCard : U.ncard = S.ncard := Set.ncard_image_of_injective _ Subtype.coe_injective
    have hS5 := noncolorable_ncard H S hSn
    have hLe : p R ≤ p U := hMin U hUniv (by omega)
    have hEdges := auxiliary_induced_edges G R a' b' S
    change (H.induce S).edgeSet.ncard ≤ (G.induce U).edgeSet.ncard + 1 at hEdges
    dsimp only [p] at hLe hLow
    omega
  obtain ⟨ψ⟩ := hHcol
  let φ : (G.induce R).Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk ψ (fun {_ _} h => ψ.valid (Or.inl h))
  let f (x : V) : Fin 4 := if hx : x ∈ R then φ ⟨x, hx⟩ else 0
  have hfab : f a ≠ f b := by
    have hAdj : H.Adj a' b' := Or.inr ((SimpleGraph.edge_adj ..).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, fun h => hab (congrArg Subtype.val h)⟩)
    simpa [f, ha, hb] using (show φ a' ≠ φ b' from ψ.valid hAdj)
  let A := {a : V // a ∉ R}
  let hits (a : A) (i : Fin 4) := ∃ v : R, G.Adj a v ∧ φ v = i
  let Y : SimpleGraph (A ⊕ Fin 4) :=
    { Adj := fun u v => match u, v with
        | .inl a, .inl b => G.Adj a b
        | .inl a, .inr i => hits a i
        | .inr i, .inl a => hits a i
        | .inr i, .inr j => i ≠ j
      symm.symm := by
        rintro (a | i) (b | j) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm
      loopless.irrefl := by
        rintro (a | i)
        · exact G.irrefl
        · exact fun h => h rfl }
  have hyOutside (a b : A) : Y.Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
  have hyCross (a : A) (i : Fin 4) :
      Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i := Iff.rfl
  have hyClique (i j : Fin 4) : Y.Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl
  have hYno := mt (hReplace V G R φ Y hyOutside hyCross hyClique) hCrit.1
  have hAccount (T : Set (A ⊕ Fin 4)) :=
    replacement_account G R φ Y hyOutside hyCross hyClique T ∅
      (Set.empty_subset _) (by simp)
  have hYSmall : Y.edgeSet.ncard < G.edgeSet.ncard := by
    have hu : R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ (Set.univ : Set (A ⊕ Fin 4))}
        = Set.univ := by ext a; simp; exact em _
    have hc : {i : Fin 4 | Sum.inr i ∈ (Set.univ : Set (A ⊕ Fin 4))} = Set.univ := rfl
    have hE := (hAccount Set.univ).2
    change (G.induce R).edgeSet.ncard + (Y.induce Set.univ).edgeSet.ncard + (∅ : Set (Sym2 V)).ncard ≤
      (G.induce (R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ (Set.univ : Set (A ⊕ Fin 4))})).edgeSet.ncard
        + ({i : Fin 4 | Sum.inr i ∈ (Set.univ : Set (A ⊕ Fin 4))} : Set (Fin 4)).ncard.choose 2 at hE
    rw [hu, hc, univ_edges Y, univ_edges G,
      show (Set.univ : Set (Fin 4)).ncard.choose 2 = 6 by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; decide] at hE
    simp only [Set.ncard_empty, add_zero] at hE
    dsimp only [p] at hHigh
    omega
  obtain ⟨T, hTno, hT⟩ := density_witness V G hDensity _ Y hYSmall hYno
  let U := R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ T}
  let C := {i : Fin 4 | Sum.inr i ∈ T}
  have hC : C.Nonempty := by
    by_contra hn
    obtain ⟨ψ⟩ := hProper {a : V | a ∉ R} (by
      obtain ⟨a, ha⟩ := (Set.ncard_pos (s := R)).mp (by omega)
      intro h
      have hc : a ∈ ({a : V | a ∉ R} : Set V) := h.symm ▸ Set.mem_univ a
      exact hc ha)
    let f : T → Fin 4 := fun t => match t.val with
      | .inl a => ψ a
      | .inr i => 0
    apply hTno
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ hab
    · exact ψ.valid (show (G.induce {a : V | a ∉ R}).Adj a b from hyOutside a b |>.mp hab)
    · exact (hn ⟨j, hb⟩).elim
    · exact (hn ⟨i, ha⟩).elim
    · exact (hn ⟨i, ha⟩).elim
  have hCpos : 0 < C.ncard := hC.ncard_pos
  have hC4 : C.ncard ≤ 4 := by
    simpa [Nat.card_eq_fintype_card] using C.ncard_le_card
  let q : ℤ := 18 * (C.ncard : ℤ) - 8 * (C.ncard.choose 2 : ℤ)
  have hK : (C.ncard = 1 ∧ q = 18) ∨ 24 ≤ q := by
    have h : C.ncard = 1 ∨ C.ncard = 2 ∨ C.ncard = 3 ∨ C.ncard = 4 := by omega
    rcases h with h | h | h | h
    · left
      exact ⟨h, by simp only [q, h]; decide⟩
    · right; simp only [q, h]; decide
    · right; simp only [q, h]; decide
    · right; simp only [q, h]; decide
  obtain ⟨hCard, hEdge⟩ := hAccount T
  change U.ncard + C.ncard = R.ncard + T.ncard at hCard
  change (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard + (∅ : Set (Sym2 V)).ncard ≤
    (G.induce U).edgeSet.ncard + C.ncard.choose 2 at hEdge
  simp only [Set.ncard_empty, add_zero] at hEdge
  have hLift : p U ≤ p R + 10 - q := by
    dsimp only [p, q]
    omega
  have hRU : R ⊆ U := Set.subset_union_left
  have hUc := Set.ncard_le_ncard hRU
  rcases hK with ⟨hOne, hq⟩ | hq
  · by_cases hFull : U = Set.univ
    · obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hOne
      obtain ⟨x, hx, y, hy, hxy, hfx⟩ := hAux f hfab i
      have hColor : Sum.inr (φ ⟨x, hx⟩) ∉ T := by
        intro hmem
        have hCmem : φ ⟨x, hx⟩ ∈ C := hmem
        rw [hi] at hCmem
        exact hfx (by simpa [f, hx] using hCmem)
      have hSub : ({s(x, y)} : Set (Sym2 V)) ⊆
          ((⊤ : G.Subgraph).induce U).edgeSet \ ((⊤ : G.Subgraph).induce R).edgeSet := by
        intro e he
        have heq : e = s(x, y) := he
        subst e
        refine ⟨⟨hRU hx, hFull.symm ▸ Set.mem_univ y, hxy⟩, fun h => hy ?_⟩
        exact (show x ∈ R ∧ y ∈ R ∧ G.Adj x y from h).2.1
      have hMiss (e : Sym2 V) (he : e ∈ ({s(x, y)} : Set (Sym2 V))) :
          ∃ z ∈ e, (if hz : z ∈ R then Sum.inr (φ ⟨z, hz⟩) else
            (Sum.inl ⟨z, hz⟩ : A ⊕ Fin 4)) ∉ T := by
        have heq : e = s(x, y) := he
        subst e
        exact ⟨x, Sym2.mem_mk_left _ _, by simpa [hx] using hColor⟩
      have hExtra := (replacement_account G R φ Y hyOutside hyCross hyClique T
        {s(x, y)} hSub hMiss).2
      change (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard +
        ({s(x, y)} : Set (Sym2 V)).ncard ≤ (G.induce U).edgeSet.ncard + C.ncard.choose 2 at hExtra
      rw [Set.ncard_singleton] at hExtra
      have hStrong : p U ≤ p R + 10 - q - 8 := by
        dsimp only [p, q]
        omega
      rw [hFull] at hStrong
      omega
    · exact ⟨U, Or.inr ⟨hRU, hFull, by omega⟩⟩
  · refine ⟨U, Or.inl ⟨?_, le_trans (show 2 ≤ R.ncard by omega) hUc⟩⟩
    change p U ≤ 10
    omega
