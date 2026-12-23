import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

private theorem induced_edge_ncard {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).edgeSet.ncard = (G.induce S).edgeSet.ncard := by
  classical
  let J := (⊤ : G.Subgraph).induce S
  have h : J.edgeSet.ncard = J.coe.edgeSet.ncard := by
    rw [← J.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
  exact h.trans (congrArg (fun K : SimpleGraph S => K.edgeSet.ncard) (G.induce_eq_coe_induce_top S).symm)

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ G R φ Y hOutside hCross hClique T
  dsimp only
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
  have hYCard : Y₁.ncard ≤ B.ncard + Cₑ.ncard :=
    (Set.ncard_le_ncard hYcover).trans
      (Set.ncard_union_le _ _ |>.trans (Nat.add_le_add_right Set.ncard_image_le _))
  change (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard ≤
    (G.induce U).edgeSet.ncard + C.ncard.choose 2
  rw [← induced_edge_ncard G R, ← induced_edge_ncard Y T, ← induced_edge_ncard G U]
  change G₀.ncard + Y₁.ncard ≤ G₁.ncard + C.ncard.choose 2
  omega
