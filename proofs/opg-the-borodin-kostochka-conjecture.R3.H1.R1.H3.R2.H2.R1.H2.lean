import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1

open Set SimpleGraph
noncomputable section
open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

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


private abbrev C {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) := ↥(Classical.choose colorsSpec f)

private abbrev YVert {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) := ↥(Rᶜ : Set V) ⊕ C f

private abbrev outside {V : Type} {G : SimpleGraph V} {R : Set V}
    {f : (G.induce R).Coloring (Fin 4)} (W : Set (YVert f)) : Set V :=
  {x | ∃ u : ↥(Rᶜ : Set V), ↑u = x ∧ Sum.inl u ∈ W}

private abbrev omitted {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) : Set V :=
  {x | ∃ v : R, ↑v = x ∧ ∀ c : C f, Sum.inr c ∈ W → f v ≠ c}

private abbrev X {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) : Set (YVert f) := range Sum.inr

private theorem active_color {V : Type} {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (v : R) (u : ↥(Rᶜ : Set V))
    (h : G.Adj v u) : f v ∈ Classical.choose colorsSpec f := by
  rw [Classical.choose_spec colorsSpec]
  refine ⟨v, ?_, rfl⟩
  rw [Classical.choose_spec borderSpec]
  exact ⟨v.2, u, u.2, h⟩

set_option maxHeartbeats 1200000 in
private theorem replacement_comparison {V : Type} [Finite V] {G : SimpleGraph V}
    {R : Set V} (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) :
    rho G (outside W ∪ R) ≤ rho (Classical.choose replaceSpec f) W -
      rho (Classical.choose replaceSpec f) (W ∩ X f) + rho G R -
      8 * (Classical.choose cutSpec G (outside W) (omitted f W) : ℤ) := by
  classical
  let Y := Classical.choose replaceSpec f
  let O := outside W
  let U := O ∪ R
  let M := omitted f W
  let K : Set (V × V) := {p | p.1 ∈ O ∧ p.2 ∈ M ∧ G.Adj p.1 p.2}
  let g : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hO : O ⊆ Rᶜ := by
    rintro x ⟨u, rfl, _⟩
    exact u.2
  have hM : M ⊆ R := by
    rintro x ⟨v, rfl, _⟩
    exact v.2
  have hMap : InjOn g K := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    change s(a,b) = s(c,d) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨h₁,h₂⟩
    · rfl
    · exact (hO ha.1 (h₁.symm ▸ hM hc.2.1)).elim
  let D := inducedEdges G R ∪ g '' K
  have hD : D ⊆ inducedEdges G U := by
    rintro e (he | ⟨⟨a,b⟩, hk, rfl⟩)
    · exact ⟨he.1, fun x hx => Or.inr (he.2 x hx)⟩
    · exact mem_inducedEdges.mpr ⟨hk.2.2, Or.inl hk.1, Or.inr (hM hk.2.1)⟩
  have hDcard : D.ncard = (inducedEdges G R).ncard + K.ncard := by
    rw [Set.ncard_union_eq, hMap.ncard_image]
    refine Set.disjoint_left.mpr ?_
    rintro e he ⟨⟨a,b⟩, hk, rfl⟩
    exact hO hk.1 (mem_inducedEdges.mp he).2.1
  let q : V → Option (YVert f) := fun v =>
    if hv : v ∈ R then
      if hc : f ⟨v,hv⟩ ∈ Classical.choose colorsSpec f then
        some (.inr ⟨f ⟨v,hv⟩, hc⟩)
      else none
    else some (.inl ⟨v,hv⟩)
  have qO (u : ↥(Rᶜ : Set V)) : q u = some (.inl u) := by
    simp [q, dif_neg (show (u : V) ∉ R from u.2)]
  have qR (v : R) (c : C f) (hc : f v = c) : q v = some (.inr c) := by
    have h : f v ∈ Classical.choose colorsSpec f := hc.symm ▸ c.2
    simp only [q, dif_pos v.2, dif_pos h]
    congr
  let E := inducedEdges Y W \ inducedEdges Y (W ∩ X f)
  have hout (u : ↥(Rᶜ : Set V)) (hu : Sum.inl u ∈ W) : (u : V) ∈ O :=
    ⟨u, rfl, hu⟩
  have outside_outside (u v : ↥(Rᶜ : Set V)) (hu : Sum.inl u ∈ W)
      (hv : Sum.inl v ∈ W) (h : G.Adj u v) : s((u : V),(v : V)) ∈ inducedEdges G U \ D := by
    refine ⟨mem_inducedEdges.mpr ⟨h, Or.inl (hout u hu), Or.inl (hout v hv)⟩, ?_⟩
    rintro (he | ⟨⟨a,b⟩, hk, he⟩)
    · exact u.2 (mem_inducedEdges.mp he).2.1
    · change s(a,b) = s((u : V),(v : V)) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact v.2 (hM hk.2.1)
      · exact u.2 (hM hk.2.1)
  have outside_color (u : ↥(Rᶜ : Set V)) (v : R) (c : C f) (hu : Sum.inl u ∈ W)
      (hc : Sum.inr c ∈ W) (h : G.Adj v u) (hf : f v = c) :
      s((u : V),(v : V)) ∈ inducedEdges G U \ D := by
    refine ⟨mem_inducedEdges.mpr ⟨h.symm, Or.inl (hout u hu), Or.inr v.2⟩, ?_⟩
    rintro (he | ⟨⟨a,b⟩, hk, he⟩)
    · exact u.2 (mem_inducedEdges.mp he).2.1
    · change s(a,b) = s((u : V),(v : V)) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨w, hw, hh⟩ := hk.2.1
        have heq : w = v := Subtype.ext hw
        exact hh c hc (heq.symm ▸ hf)
      · exact hO hk.1 v.2
  have hedges : Sym2.map some '' E ⊆ Sym2.map q '' (inducedEdges G U \ D) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp he.1
      have hab' := hab
      dsimp only [Y] at hab'
      rw [Classical.choose_spec replaceSpec] at hab'
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          exact ⟨s(u.val,v.val), outside_outside u v ha hb hab', by rw [Sym2.map_mk, Sym2.map_mk, qO, qO]⟩
        | inr c =>
          obtain ⟨v, hv, hf⟩ := hab'
          exact ⟨s(u.val,v.val), outside_color u v c ha hb hv hf, by rw [Sym2.map_mk, Sym2.map_mk, qO, qR v c hf]⟩
      | inr c =>
        cases b with
        | inl u =>
          obtain ⟨v, hv, hf⟩ := hab'
          exact ⟨s(u.val,v.val), outside_color u v c hb ha hv hf,
            by rw [Sym2.map_mk, Sym2.map_mk, qO, qR v c hf, Sym2.eq_swap]⟩
        | inr d =>
          exact (he.2 (mem_inducedEdges.mpr ⟨hab, ⟨ha, ⟨c,rfl⟩⟩, ⟨hb, ⟨d,rfl⟩⟩⟩)).elim
  have hEdge := Set.ncard_le_ncard hedges
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective _))] at hEdge
  have hEdge' := hEdge.trans Set.ncard_image_le
  have hEcard : E.ncard + (inducedEdges Y (W ∩ X f)).ncard = (inducedEdges Y W).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset fun e he => ⟨he.1,fun v hv => (he.2 v hv).1⟩
  have hUcard := Set.ncard_sdiff_add_ncard_of_subset hD
  rw [hDcard] at hUcard
  have hVcard : W.ncard = O.ncard + (W ∩ X f).ncard := by
    let L : Set ↥(Rᶜ : Set V) := Sum.inl ⁻¹' W
    have hL : W \ X f = Sum.inl '' L := by
      ext a
      cases a <;> simp [L, X]
    have hO' : O = Subtype.val '' L := by
      ext a
      exact ⟨fun ⟨u, hu, hw⟩ => ⟨u, hw, hu⟩, fun ⟨u, hw, hu⟩ => ⟨u, hu, hw⟩⟩
    have hcard : (W \ X f).ncard = O.ncard := by
      rw [hL,hO', Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hEW : W \ X f = W \ (W ∩ X f) := by
      ext a
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    rw [hEW] at hcard
    rw [← hcard]
    exact (Set.ncard_sdiff_add_ncard_of_subset inter_subset_left).symm
  have hUVert : U.ncard = O.ncard + R.ncard :=
    Set.ncard_union_eq (Set.disjoint_left.mpr (fun x hx hr => hO hx hr))
  change rho G U ≤ rho Y W - rho Y (W ∩ X f) + rho G R - _
  rw [Classical.choose_spec cutSpec]
  change rho G U ≤ rho Y W - rho Y (W ∩ X f) + rho G R - 8 * (K.ncard : ℤ)
  dsimp only [rho]
  rw [← inducedEdges_card, ← inducedEdges_card, ← inducedEdges_card, ← inducedEdges_card]
  omega

private theorem critical_witness {V : Type} [Fintype V] {G : SimpleGraph V}
    (density : Classical.choose densitySpec) (minimum : Classical.choose minimalSpec G)
    {R : Set V} (f : (G.induce R).Coloring (Fin 4))
    (hn : ¬ (Classical.choose replaceSpec f).Colorable 4) (hNonempty : R.Nonempty) :
    ∃ T : (Classical.choose replaceSpec f).Subgraph, Classical.choose criticalSpec T.coe ∧
      rho (Classical.choose replaceSpec f) T.verts ≤ 10 ∧ (T.verts ∩ X f).Nonempty ∧
      (5 ≤ R.ncard → (T.IsInduced ∧ Classical.choose oreSpec T.coe) ∨
        rho (Classical.choose replaceSpec f) T.verts ≤ 4) := by
  classical
  let Y := Classical.choose replaceSpec f
  obtain ⟨T, hT⟩ := critical_subgraph Y hn
  have hCrit : Classical.choose criticalSpec T.coe := by
    rw [Classical.choose_spec criticalSpec]
    exact hT
  letI : Fintype (YVert f) := Fintype.ofFinite _
  letI : Fintype T.verts := Fintype.ofFinite _
  have hv : Fintype.card T.verts = T.verts.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hle : T.coe ≤ Y.induce T.verts := fun _ _ ha => T.adj_sub ha
  have he : T.coe.edgeSet.ncard ≤ (Y.induce T.verts).edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle)
  rw [Classical.choose_spec densitySpec] at density
  have hd := density T.verts T.coe (Or.inl hCrit)
  have hColor : (T.verts ∩ X f).Nonempty := by
    by_contra! hnone
    have hall (v : T.verts) : ∃ u : ↥(Rᶜ : Set V), Sum.inl u = v.val := by
      rcases v with ⟨u | c, hu⟩
      · exact ⟨u, rfl⟩
      · have hm : Sum.inr c ∈ T.verts ∩ X f := ⟨hu,⟨c,rfl⟩⟩
        rw [hnone] at hm
        exact hm.elim
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice hall
    have hR : (Rᶜ : Set V) ≠ univ := by
      intro hr
      have hEmpty : R = ∅ := by simpa using hr
      exact hNonempty.ne_empty hEmpty
    have hm := minimum
    rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
      Classical.choose_spec criticalSpec] at hm
    have col := proper_induce_colorable G hm.1.1.2 _ hR
    apply hT.1
    apply col.of_hom
    refine ⟨p, fun {a b} hab => ?_⟩
    have h := T.adj_sub hab
    change Y.Adj a.val b.val at h
    rw [← hp a, ← hp b] at h
    dsimp only [Y] at h
    rw [Classical.choose_spec replaceSpec] at h
    exact h
  refine ⟨T,hCrit, by change rho Y T.verts ≤ 10; dsimp only [rho]; omega,hColor,?_⟩
  intro hRcard
  by_cases hind : T.IsInduced
  · by_cases hore : Classical.choose oreSpec T.coe
    · exact Or.inl ⟨hind,hore⟩
    · right
      have hsize : Fintype.card T.verts < Fintype.card V := by
        have hs : Nat.card (YVert f) = (Rᶜ : Set V).ncard + (Classical.choose colorsSpec f).ncard := by
          rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        have hc := Set.ncard_le_card (Classical.choose colorsSpec f)
        rw [Nat.card_fin] at hc
        have ha := Set.ncard_add_ncard_compl R
        rw [Nat.card_eq_fintype_card] at ha
        have ht := Set.ncard_le_card T.verts
        rw [hs] at ht
        rw [hv]
        omega
      rw [Classical.choose_spec minimalSpec] at minimum
      have hNotBad := minimum.2 T.verts T.coe (by
        simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec]
        exact Prod.Lex.left _ _ hsize)
      rw [Classical.choose_spec badSpec] at hNotBad
      have bound : 18 * Fintype.card T.verts ≤ 8 * T.coe.edgeSet.ncard + 4 := by
        by_contra! h
        exact hNotBad ⟨hCrit,hore,h⟩
      change rho Y T.verts ≤ 4
      dsimp only [rho]
      omega
  · right
    have hlt : T.coe.edgeSet.ncard < (Y.induce T.verts).edgeSet.ncard := by
      apply Set.ncard_lt_ncard (ht := Set.toFinite _)
      apply lt_of_le_of_ne (SimpleGraph.edgeSet_mono hle)
      intro hh
      have eq := SimpleGraph.edgeSet_inj.mp hh
      apply hind
      intro a ha b hb hab
      exact (show T.coe.Adj ⟨a,ha⟩ ⟨b,hb⟩ from eq.symm ▸ hab)
    change rho Y T.verts ≤ 4
    dsimp only [rho]
    omega

private theorem color_part_potential {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V}
    (f : (G.induce R).Coloring (Fin 4)) (W : Set (YVert f)) (h : (W ∩ X f).Nonempty) :
    18 ≤ rho (Classical.choose replaceSpec f) (W ∩ X f) := by
  classical
  let Z := W ∩ X f
  letI : Fintype Z := Fintype.ofFinite _
  let Y := Classical.choose replaceSpec f
  have hX : (X f).ncard = (Classical.choose colorsSpec f).ncard := by
    dsimp only [X]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_coe_set_eq]
  have hZ : Z.ncard ≤ 4 := by
    have h₁ : Z.ncard ≤ (X f).ncard := Set.ncard_le_ncard inter_subset_right
    have h₂ := Set.ncard_le_card (Classical.choose colorsSpec f)
    rw [Nat.card_fin] at h₂
    omega
  have hp : 1 ≤ Z.ncard := h.ncard_pos
  have hv : Fintype.card Z = Z.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have he : (Y.induce Z).edgeSet.ncard ≤ Z.ncard.choose 2 := by
    letI : DecidableRel (Y.induce Z).Adj := Classical.decRel _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hv]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  change 18 ≤ rho Y Z
  dsimp only [rho]
  have h₁ : Nat.choose 1 2 = 0 := by decide
  have h₂ : Nat.choose 2 2 = 1 := by decide
  have h₃ : Nat.choose 3 2 = 3 := by decide
  have h₄ : Nat.choose 4 2 = 6 := by decide
  interval_cases Z.ncard <;> (try simp only [h₁,h₂,h₃,h₄] at he) <;> omega

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1.H2 := by
  classical
  intro density _ V _ G minimum hNo
  have hProper := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
    Classical.choose_spec criticalSpec] at hProper
  constructor
  · intro R hn hR
    let S : Set (Set V) := {A | A.Nonempty ∧ A ≠ univ}
    obtain ⟨A, hA, hmin⟩ := S.exists_min_image (rho G) (toFinite S) ⟨R,hn,hR⟩
    obtain ⟨f⟩ := proper_induce_colorable G hProper.1.1.2 A hA.2
    obtain ⟨T, _, hd, hX, _⟩ := critical_witness density minimum f (hNo A f) hA.1
    have hp := color_part_potential f T.verts hX
    have hc := replacement_comparison f T.verts
    let U := outside (f := f) T.verts ∪ A
    have hCut : 0 ≤ (Classical.choose cutSpec G (outside (f := f) T.verts) (omitted f T.verts) : ℤ) :=
      Int.natCast_nonneg _
    change rho G U ≤ _ at hc
    have hU : U = univ := by
      by_contra hu
      have h := hmin U ⟨hA.1.mono subset_union_right,hu⟩
      omega
    rw [hU] at hc
    have hh := hmin R ⟨hn,hR⟩
    change Classical.choose rhoSpec G univ + 8 ≤ Classical.choose rhoSpec G R
    simp only [Classical.choose_spec rhoSpec]
    change rho G univ + 8 ≤ rho G R
    omega
  · intro R f hn boundedRigidity
    rw [Classical.choose_spec replacementFactsSpec]
    refine ⟨hNo R f, ?_, ?_, boundedRigidity⟩
    · intro W
      simpa only [Classical.choose_spec rhoSpec] using replacement_comparison f W
    · simpa only [Classical.choose_spec rhoSpec] using critical_witness density minimum f (hNo R f) hn
