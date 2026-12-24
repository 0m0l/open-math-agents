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
    18 ≤ rho (Classical.choose replaceSpec f) (W ∩ X f) ∧
      (2 ≤ (W ∩ X f).ncard → 24 ≤ rho (Classical.choose replaceSpec f) (W ∩ X f)) := by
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
  change 18 ≤ rho Y Z ∧ (2 ≤ Z.ncard → 24 ≤ rho Y Z)
  dsimp only [rho]
  have h₁ : Nat.choose 1 2 = 0 := by decide
  have h₂ : Nat.choose 2 2 = 1 := by decide
  have h₃ : Nat.choose 3 2 = 3 := by decide
  have h₄ : Nat.choose 4 2 = 6 := by decide
  interval_cases Z.ncard <;> (try simp only [h₁,h₂,h₃,h₄] at he) <;> constructor <;> omega

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1
  (replacement_not_colorable min_degree_of_critical)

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
private theorem add_minimal_ore {V : Type} [Fintype V] {G : SimpleGraph V}
    (density : Classical.choose densitySpec) (minimum : Classical.choose minimalSpec G)
    (bounds : Classical.choose oreBoundsSpec)
    (hLower : ∀ R : Set V, R.Nonempty → R ≠ univ → rho G univ + 8 ≤ rho G R)
    {R : Set V} (hR : R ≠ univ) (x y : R) (hNo : ¬ (addEdge (G.induce R) x y).Colorable 4)
    (hMin : ∀ A : Set V, A ≠ univ → A.ncard < R.ncard →
      ∀ a b : A, (addEdge (G.induce A) a b).Colorable 4) :
    x ≠ y ∧ ¬ (G.induce R).Adj x y ∧ Ore (addEdge (G.induce R) x y) ∧ rho G R = 18 := by
  classical
  let J := G.induce R
  let H := addEdge J x y
  have hbad := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
    Classical.choose_spec criticalSpec] at hbad
  have hbase : 4 < rho G univ := by
    rw [rho_univ]
    omega
  have hCol := proper_induce_colorable G hbad.1.1.2 R hR
  have hNe : x ≠ y := by
    rintro rfl
    apply hNo
    apply hCol.of_hom
    refine ⟨id, fun {a b} hab => ?_⟩
    rcases (add_adj J a b x x).mp hab with ha | ⟨he, hn⟩
    · exact ha
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact (hn rfl).elim
  have hNotAdj : ¬ J.Adj x y := by
    intro ha
    apply hNo
    apply hCol.of_hom
    refine ⟨id,fun {a b} hab => ?_⟩
    rcases (add_adj J a b x y).mp hab with hab | ⟨he, _⟩
    · exact hab
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm
  letI : Fintype R := Fintype.ofFinite _
  obtain ⟨T,hT⟩ := critical_subgraph H hNo
  have hxy : x ∈ T.verts ∧ y ∈ T.verts := by
    by_contra hn
    apply hT.1
    apply hCol.of_hom
    refine ⟨Subtype.val, fun {a b} hab => ?_⟩
    rcases (add_adj J a b x y).mp (T.adj_sub hab) with ha | ⟨he,_⟩
    · exact ha
    · have ha := a.2
      have hb := b.2
      rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hy,hx⟩
      · exact (hn ⟨hx ▸ ha,hy ▸ hb⟩).elim
      · exact (hn ⟨hx ▸ hb,hy ▸ ha⟩).elim
  have hfull : T.verts = univ := by
    by_contra hn
    let A := (Subtype.val : R → V) '' T.verts
    have hAR : A ⊆ R := by
      rintro _ ⟨a,_,rfl⟩
      exact a.2
    have hA : A ≠ univ := fun hh => hR (eq_univ_of_forall (fun v => hAR (hh.symm ▸ trivial)))
    have hlt : A.ncard < R.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_lt_card hn).trans_eq (Nat.card_coe_set_eq R)
    let a : A := ⟨x,⟨x,hxy.1,rfl⟩⟩
    let b : A := ⟨y,⟨y,hxy.2,rfl⟩⟩
    apply hT.1
    apply (hMin A hA hlt a b).of_hom
    let p (u : T.verts) : A := ⟨u.val.val, ⟨u.val,u.2,rfl⟩⟩
    refine ⟨p, fun {u v} huv => ?_⟩
    apply (add_adj (G.induce A) (p u) (p v) a b).mpr
    rcases (add_adj J u v x y).mp (T.adj_sub huv) with ha | ⟨he,_⟩
    · exact Or.inl ha
    · right
      refine ⟨?_, ?_⟩
      · rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hu,hv⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (congrArg (Subtype.val : R → V) hu),
            Subtype.ext (congrArg (Subtype.val : R → V) hv)⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (congrArg (Subtype.val : R → V) hu),
            Subtype.ext (congrArg (Subtype.val : R → V) hv)⟩)
      · intro h
        have h' : u = v := Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → V) h))
        exact (T.coe.ne_of_adj huv) h'
  letI : Fintype T.verts := Fintype.ofFinite _
  have hv : Fintype.card T.verts = R.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hfull, Set.ncard_univ, Nat.card_coe_set_eq]
  have hsub : Sym2.map (Subtype.val : T.verts → R) '' T.coe.edgeSet ⊆ H.edgeSet := by
    rintro _ ⟨e,he,rfl⟩
    induction e using Sym2.ind with
    | h a b => exact T.adj_sub he
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hle
  have hedge : H.edgeSet.ncard = J.edgeSet.ncard + 1 := add_card J hNe hNotAdj
  have hrho := hLower R ⟨x,x.2⟩ hR
  change rho G univ + 8 ≤ 18 * (R.ncard : ℤ) - 8 * (J.edgeSet.ncard : ℤ) at hrho
  have hsize : Fintype.card T.verts < Fintype.card V := by
    rw [hv, ← Nat.card_eq_fintype_card]
    exact Set.ncard_lt_card hR
  rw [Classical.choose_spec minimalSpec] at minimum
  have hNotBad := minimum.2 T.verts T.coe (by
    simp only [Classical.choose_spec lexSpec, Classical.choose_spec keySpec]
    exact Prod.Lex.left _ _ hsize)
  rw [Classical.choose_spec badSpec] at hNotBad
  have hCrit : Classical.choose criticalSpec T.coe := by
    rw [Classical.choose_spec criticalSpec]
    exact hT
  have hOre : Ore T.coe := by
    by_contra hn
    apply hNotBad
    exact ⟨hCrit, hn, by omega⟩
  rw [Classical.choose_spec oreBoundsSpec] at bounds
  have hExact := (bounds T.verts T.coe univ hOre).1
  have heq : Sym2.map (Subtype.val : T.verts → R) '' T.coe.edgeSet = H.edgeSet := by
    by_contra hn
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hsub hn)
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hlt
    omega
  let e : T.verts ≃ R := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
    fun v => ⟨⟨v, hfull.symm ▸ trivial⟩,rfl⟩⟩
  have iso : T.coe ≃g H := by
    refine ⟨e, ?_⟩
    intro a b
    constructor
    · intro hab
      have hh : s(a.val,b.val) ∈ H.edgeSet := hab
      rw [← heq] at hh
      obtain ⟨d,hd,hd'⟩ := hh
      have hdd : d = s(a,b) := Sym2.map.injective Subtype.val_injective hd'
      change s(a,b) ∈ T.coe.edgeSet
      exact hdd ▸ hd
    · exact fun hab => T.adj_sub hab
  have hCard := Nat.card_congr (SimpleGraph.Iso.mapEdgeSet iso)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hCard
  exact ⟨hNe,hNotAdj,ore_of_iso iso hOre, by change 18 * (R.ncard : ℤ) - 8 * (J.edgeSet.ncard : ℤ) = 18; omega⟩

private theorem del_add {V : Type} {J : SimpleGraph V} {x y : V} (hn : ¬ J.Adj x y) :
    Del (addEdge J x y) x y = J := by
  ext a b
  simp only [sdiff_adj, add_adj, SimpleGraph.fromEdgeSet_adj, mem_singleton_iff]
  have hh : J.Adj a b → s(a,b) ≠ s(x,y) := by
    intro hab h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn hab
    · exact hn hab.symm
  tauto

private theorem colorable_small {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 4) : G.Colorable 4 :=
  ⟨Coloring.mk (fun v => Fin.castLE h (Fintype.equivFin V v))
    (fun {_ _} ha he => ha.ne ((Fintype.equivFin V).injective (Fin.ext (congrArg (fun i : Fin 4 => i.val) he))))⟩

set_option maxHeartbeats 1200000 in
private theorem adding_colorable {V : Type} [Fintype V] {G : SimpleGraph V}
    (density : Classical.choose densitySpec) (bounds : Classical.choose oreBoundsSpec)
    (tight : Classical.choose tightSubsetsSpec) (edgeColor : Classical.choose edgeColoringSpec)
    (minimum : Classical.choose minimalSpec G)
    (border : ∀ R : Set V, R ≠ univ → 3 ≤ R.ncard →
      3 ≤ (Classical.choose borderSpec G R).ncard)
    (lower : ∀ R : Set V, R.Nonempty → R ≠ univ → rho G univ + 8 ≤ rho G R) :
    ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4 := by
  classical
  by_contra! h
  let S : Set (Set V) := {R | R ≠ univ ∧ ∃ x y : R, ¬ (addEdge (G.induce R) x y).Colorable 4}
  obtain ⟨R, ⟨hR, x, y, hNo⟩, hmin⟩ := S.exists_min_image Set.ncard (toFinite S) h
  have hs (A : Set V) (hA : A ≠ univ) (hlt : A.ncard < R.ncard) (a b : A) :
      (addEdge (G.induce A) a b).Colorable 4 := by
    by_contra hn
    exact (not_le_of_gt hlt) (hmin A ⟨hA,a,b,hn⟩)
  obtain ⟨_,_,_,hRpot⟩ := add_minimal_ore density minimum bounds lower hR x y hNo hs
  letI : Fintype R := Fintype.ofFinite _
  have hRcard : 5 ≤ R.ncard := by
    by_contra! hn
    apply hNo
    apply colorable_small
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Nat.lt_succ_iff]
  let B := Classical.choose borderSpec G R
  have hB := border R hR (by omega)
  change 3 ≤ B.ncard at hB
  have subB : B ⊆ R := by
    intro b hb
    dsimp only [B] at hb
    rw [Classical.choose_spec borderSpec] at hb
    exact hb.1
  obtain ⟨p,hp⟩ : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hPair : B \ {p} ≠ ∅ := by
    have hh : (B \ {p}).ncard + ({p} : Set V).ncard = B.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hp)
    simpa only [Set.ncard_empty, Set.ncard_singleton] using
      (show (B \ {p}) = ∅ → False from fun h => by rw [h] at hh; simp at hh; omega)
  obtain ⟨q,hq,hqp⟩ := Set.nonempty_iff_ne_empty.mpr hPair
  have hThird : (B \ {p,q}).Nonempty := by
    by_contra! hn
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show ({p,q} : Set V) ⊆ B from by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hp
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact hq)
    rw [hn, Set.ncard_empty, Set.ncard_pair (Ne.symm hqp), zero_add] at hh
    omega
  obtain ⟨r,hr,hrpq⟩ := hThird
  let u : R := ⟨p, subB hp⟩
  let v : R := ⟨q, subB hq⟩
  let w : R := ⟨r, subB hr⟩
  have huv : u ≠ v := fun hh => hqp (congrArg Subtype.val hh).symm
  have hwu : w ≠ u := fun hh => hrpq (Or.inl (congrArg (Subtype.val : R → V) hh))
  have hwv : w ≠ v := fun hh => hrpq (Or.inr (congrArg (Subtype.val : R → V) hh))
  let J := G.induce R
  have hDistinct : ∃ (f : J.Coloring (Fin 4)) (a b : R), (a : V) ∈ B ∧ (b : V) ∈ B ∧ f a ≠ f b := by
    by_cases hC : (addEdge J u v).Colorable 4
    · obtain ⟨f⟩ := hC
      let i : J →g addEdge J u v := ⟨id, fun ha => Or.inl ha⟩
      exact ⟨f.comp i,u,v,hp,hq,f.valid (Or.inr ⟨rfl,huv⟩)⟩
    · obtain ⟨_,hnu,hOre,_⟩ := add_minimal_ore density minimum bounds lower hR u v hC hs
      let H := addEdge J u v
      rw [Classical.choose_spec edgeColoringSpec] at edgeColor
      have heDel : Classical.choose deleteSpec H u v = J := by
        rw [Classical.choose_spec deleteSpec]
        exact del_add hnu
      have hh : ∀ W : Set R, W ≠ univ → 2 ≤ W.ncard → 18 < Classical.choose rhoSpec J W := by
        intro W hW hWcard
        by_contra! hn
        by_cases hb : u ∈ W ∧ v ∈ W
        · -- The minimality of R excludes a standard set in W.
          have hsmall : (addEdge J u v).induce W |>.Colorable 4 := by
            let A : Set V := Subtype.val '' W
            have hA : A ≠ univ := by
              intro hh
              apply hR
              apply eq_univ_of_forall
              intro a
              obtain ⟨b,_,rfl⟩ : a ∈ A := hh.symm ▸ trivial
              exact b.2
            have hlt : A.ncard < R.ncard := by
              rw [Set.ncard_image_of_injective _ Subtype.val_injective]
              exact (Set.ncard_lt_card hW).trans_eq (Nat.card_coe_set_eq R)
            let a : A := ⟨u, u, hb.1, rfl⟩
            let b : A := ⟨v, v, hb.2, rfl⟩
            apply (hs A hA hlt a b).of_hom
            let i (t : W) : A := ⟨t.val.val, t.val, t.2, rfl⟩
            refine ⟨i, fun {s t} hst => ?_⟩
            rcases (add_adj J s t u v).mp hst with hst | ⟨he,hne⟩
            · exact Or.inl hst
            · right
              refine ⟨?_,fun hh => hne (Subtype.ext (congrArg (Subtype.val : A → V) hh))⟩
              rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (congrArg (Subtype.val : R → V) h₁),
                    Subtype.ext (congrArg (Subtype.val : R → V) h₂)⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (congrArg (Subtype.val : R → V) h₁),
                    Subtype.ext (congrArg (Subtype.val : R → V) h₂)⟩)
          -- The actual paper only requires the potential condition on sets missing
          -- one of the two endpoints. Discard this branch below using Ore bounds.
          have hminPot := (Classical.choose_spec oreBoundsSpec ▸ bounds) R H W hOre
          rw [Classical.choose_spec rhoSpec] at hn
          change 18 * (W.ncard : ℤ) - 8 * ((J.induce W).edgeSet.ncard : ℤ) ≤ 18 at hn
          have hEdge := add_card (J.induce W)
            (fun h : (⟨u,hb.1⟩ : W) = ⟨v,hb.2⟩ => huv (congrArg (Subtype.val : W → R) h))
            (show ¬ (J.induce W).Adj ⟨u,hb.1⟩ ⟨v,hb.2⟩ from hnu)
          have hEq : H.induce W = addEdge (J.induce W) ⟨u,hb.1⟩ ⟨v,hb.2⟩ := by
            ext a b
            simp only [H, add_adj, SimpleGraph.induce_adj]
            rw [← (Sym2.map_mk (Subtype.val : W → R) a b), ← (Sym2.map_mk (Subtype.val : W → R) ⟨u,hb.1⟩ ⟨v,hb.2⟩),
              (Sym2.map.injective Subtype.val_injective).eq_iff, Subtype.val_injective.ne_iff]
          rw [← hEq] at hEdge
          have hbound := hminPot.2 ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hW
          change 18 * W.ncard ≥ 8 * (H.induce W).edgeSet.ncard + 18 at hbound
          omega
        · have hEq : H.induce W = J.induce W := by
            ext a b
            change H.Adj a.val b.val ↔ J.Adj a.val b.val
            rw [add_adj]
            refine ⟨?_, Or.inl⟩
            rintro (ha | ⟨he,_⟩)
            · exact ha
            · rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hy,hx⟩
              · exact (hb ⟨hx ▸ a.2,hy ▸ b.2⟩).elim
              · exact (hb ⟨hx ▸ b.2,hy ▸ a.2⟩).elim
          rw [Classical.choose_spec tightSubsetsSpec] at tight
          have hpot : Classical.choose rhoSpec H W ≤ 18 := by
            rw [Classical.choose_spec rhoSpec] at hn ⊢
            change rho H W ≤ 18
            change rho J W ≤ 18 at hn
            simpa only [rho, hEq] using hn
          obtain ⟨_, U, hUW, hStd⟩ := tight R H hOre W hW hWcard hpot
          rw [Classical.choose_spec standardSpec] at hStd
          obtain ⟨_,a,b,_,_,_, hnc⟩ := hStd
          rw [Classical.choose_spec addSpec] at hnc
          let A : Set V := Subtype.val '' U
          have hA : A ≠ univ := by
            intro hh
            apply hR
            apply eq_univ_of_forall
            intro a
            obtain ⟨t,_,rfl⟩ : a ∈ A := hh.symm ▸ trivial
            exact t.2
          have hlt : A.ncard < R.ncard := by
            rw [Set.ncard_image_of_injective _ Subtype.val_injective]
            exact (Set.ncard_le_ncard hUW).trans_lt ((Set.ncard_lt_card hW).trans_eq (Nat.card_coe_set_eq R))
          let i (t : U) : A := ⟨t.val.val, t.val, t.2, rfl⟩
          apply hnc
          apply (hs A hA hlt (i a) (i b)).of_hom
          refine ⟨i, fun {s t} hst => ?_⟩
          rcases (add_adj (H.induce U) s t a b).mp hst with hst | ⟨he,hne⟩
          · have hst' : (H.induce W).Adj ⟨s.val, hUW s.2⟩ ⟨t.val,hUW t.2⟩ := hst
            rw [hEq] at hst'
            exact Or.inl hst'
          · right
            refine ⟨?_,fun hh => hne (Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → V) hh)))⟩
            rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · rfl
            · exact Sym2.eq_swap
      have hh' : ∀ W : Set R, W ≠ univ → 2 ≤ W.ncard →
          18 < Classical.choose rhoSpec (Classical.choose deleteSpec H u v) W := by
        rw [heDel]
        exact hh
      obtain ⟨f,hf,_⟩ := edgeColor R H hOre u v (Or.inr ⟨rfl,huv⟩) hh' w hwu hwv
      revert f
      rw [heDel]
      intro f hf _
      exact ⟨f,w,u,hr,hp,hf⟩
  obtain ⟨f,a,b,ha,hb,hab⟩ := hDistinct
  have hbad := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
    Classical.choose_spec criticalSpec] at hbad
  obtain ⟨T,_,hT,hX,_⟩ := critical_witness density minimum f
    (replacement_not_colorable hbad.1.1.1 f) ⟨u,u.2⟩
  have hcomp := replacement_comparison f T.verts
  obtain ⟨hPart,hPart₂⟩ := color_part_potential f T.verts hX
  have hbase : 4 < rho G univ := by
    rw [rho_univ]
    omega
  let U := outside (f := f) T.verts ∪ R
  let cut := Classical.choose cutSpec G (outside (f := f) T.verts) (omitted f T.verts)
  have hc0 : 0 ≤ (cut : ℤ) := Int.natCast_nonneg _
  change rho G U ≤ _ - 8 * (cut : ℤ) at hcomp
  have hU : U = univ := by
    by_contra hn
    have hh := lower U ⟨u,Or.inr u.2⟩ hn
    omega
  rw [hU] at hcomp
  have hOne : (T.verts ∩ X f).ncard = 1 := by
    have hp := hX.ncard_pos
    by_contra hn
    have hh := hPart₂ (by omega)
    omega
  obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp hOne
  have missed : ∃ z : R, (z : V) ∈ B ∧ (z : V) ∈ omitted f T.verts := by
    obtain ⟨c,hc⟩ := hX
    obtain ⟨d,rfl⟩ := hc.2
    have hs : t = Sum.inr d := by
      have hmem := ht ▸ hc
      exact (Set.mem_singleton_iff.mp hmem).symm
    have aux (z : R) (hn : f z ≠ d) : (z : V) ∈ omitted f T.verts := by
      refine ⟨z,rfl,fun e he => ?_⟩
      have hm : Sum.inr e ∈ T.verts ∩ X f := ⟨he,⟨e,rfl⟩⟩
      rw [ht, hs, Set.mem_singleton_iff, Sum.inr.injEq] at hm
      exact hm.symm ▸ hn
    by_cases hh : f a = d
    · exact ⟨b,hb,aux b (fun h => hab (hh.trans h.symm))⟩
    · exact ⟨a,ha,aux a hh⟩
  obtain ⟨z,hz,hm⟩ := missed
  dsimp only [B] at hz
  rw [Classical.choose_spec borderSpec] at hz
  obtain ⟨j,hj,hzj⟩ := hz.2
  have ho : j ∈ outside (f := f) T.verts := by
    have hmem : j ∈ U := hU.symm ▸ trivial
    exact hmem.resolve_right hj
  have hCut : 1 ≤ cut := by
    dsimp only [cut]
    rw [Classical.choose_spec cutSpec]
    exact (show ({p : V × V | p.1 ∈ outside (f := f) T.verts ∧
      p.2 ∈ omitted f T.verts ∧ G.Adj p.1 p.2} : Set (V × V)).Nonempty from
      ⟨(j,z.val),ho,hm,hzj.symm⟩).ncard_pos
  omega

private theorem top_not_colorable {V : Type} [Fintype V] (h : 5 ≤ Fintype.card V) :
    ¬ (⊤ : SimpleGraph V).Colorable 4 := by
  rintro ⟨f⟩
  have hi : Function.Injective f := by
    intro a b hab
    by_contra hn
    exact f.valid (show (⊤ : SimpleGraph V).Adj a b from hn) hab
  have hh := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin] at hh
  omega

private theorem top_edges {V : Type} [Fintype V] (h : Fintype.card V = 5) :
    (⊤ : SimpleGraph V).edgeSet.ncard = 10 := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, h]
  decide

private theorem color_merge {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : Fintype.card V ≤ 5) (x y : V) (hne : x ≠ y) (hna : ¬ G.Adj x y) :
    G.Colorable 4 := by
  classical
  let Z : Set V := {v | v ≠ x}
  letI : Fintype Z := Fintype.ofFinite _
  have hZ : Fintype.card Z ≤ 4 := by
    have hh : Z.ncard + ({x} : Set V).ncard = (univ : Set V).ncard :=
      by
        have he : Z = (univ : Set V) \ {x} := by ext v; simp [Z]
        rw [he]
        exact Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ _)
    rw [Set.ncard_singleton,Set.ncard_univ,Nat.card_eq_fintype_card] at hh
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  let p (v : V) : Z := if hv : v ≠ x then ⟨v,hv⟩ else ⟨y,hne.symm⟩
  apply (colorable_small (⊤ : SimpleGraph Z) hZ).of_hom
  refine ⟨p, fun {a b} hab => ?_⟩
  change p a ≠ p b
  intro he
  have hv := congrArg (Subtype.val : Z → V) he
  by_cases ha : a = x <;> by_cases hb : b = x
  · exact hab.ne (ha.trans hb.symm)
  · have he' : y = b := by simpa [p,ha,hb] using hv
    exact hna (ha ▸ he'.symm ▸ hab)
  · have he' : a = y := by simpa [p,ha,hb] using hv
    exact hna (hb ▸ he' ▸ hab.symm)
  · exact hab.ne (by simpa [p,ha,hb] using hv)

private theorem no_five_clique {V : Type} [Fintype V] {G : SimpleGraph V}
    (minimum : Classical.choose minimalSpec G) {R : Set V} (hc : R.ncard = 5)
    (hQ : G.IsClique R) : False := by
  classical
  letI : Fintype R := Fintype.ofFinite _
  have hcard : Fintype.card R = 5 := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hc]
  have hEq : G.induce R = ⊤ := by
    apply le_antisymm le_top
    rintro a b hab
    exact hQ a.2 b.2 (fun h => hab (Subtype.ext h))
  have hbad := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
    Classical.choose_spec criticalSpec] at hbad
  by_cases hR : R = univ
  · have iso : G ≃g (⊤ : SimpleGraph (Fin 5)) := by
      let e := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin 5).symm)
      have isoR : G.induce R ≃g (⊤ : SimpleGraph (Fin 5)) := by
        refine ⟨e,fun {a b} => ?_⟩
        rw [hEq]
        exact e.injective.ne_iff
      subst R
      exact G.induceUnivIso.symm.trans isoR
    apply hbad.1.2.1
    rw [Classical.choose_spec oreSpec]
    intro P hbase _
    apply hbase
    rw [Classical.choose_spec completeSpec]
    exact ⟨iso⟩
  · apply top_not_colorable (by omega : 5 ≤ Fintype.card R)
    rw [← hEq]
    exact proper_induce_colorable G hbad.1.1.2 R hR

private theorem no_almost_five {V : Type} [Fintype V] {G : SimpleGraph V}
    (minimum : Classical.choose minimalSpec G)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (R : Set V) (hc : R.ncard = 5) : (G.induce R).edgeSet.ncard ≤ 8 := by
  classical
  letI : Fintype R := Fintype.ofFinite _
  let J := G.induce R
  have hcard : Fintype.card R = 5 := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hc]
  have hJ : J ≠ ⊤ := by
    intro he
    apply no_five_clique minimum hc
    intro x hx y hy hxy
    have hh : (⊤ : SimpleGraph R).Adj ⟨x,hx⟩ ⟨y,hy⟩ := fun h => hxy (congrArg Subtype.val h)
    change J.Adj ⟨x,hx⟩ ⟨y,hy⟩
    rwa [he]
  obtain ⟨x,y,hxy,hna⟩ : ∃ x y : R, x ≠ y ∧ ¬ J.Adj x y := by
    by_contra! hn
    exact hJ (le_antisymm le_top (fun a b h => hn a b h))
  by_cases hR : R = univ
  · have hbad := minimum
    rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
      Classical.choose_spec criticalSpec] at hbad
    have hf : J.Colorable 4 := color_merge (by omega) x y hxy hna
    subst R
    exact (hbad.1.1.1 (hf.of_hom G.induceUnivIso.symm.toHom)).elim
  · by_contra! hn
    have htop : addEdge J x y = ⊤ := by
      by_contra hne
      have hlt : (addEdge J x y).edgeSet.ncard < (⊤ : SimpleGraph R).edgeSet.ncard := by
        apply Set.ncard_lt_ncard (ht := toFinite _)
        exact lt_of_le_of_ne (SimpleGraph.edgeSet_mono le_top)
          (fun h => hne (SimpleGraph.edgeSet_inj.mp h))
      rw [top_edges hcard, add_card J hxy hna] at hlt
      change 8 < J.edgeSet.ncard at hn
      omega
    exact top_not_colorable (by omega : 5 ≤ Fintype.card R)
      (htop ▸ hAdd R hR x y)

private theorem closed_card {V : Type} [Finite V] (G : SimpleGraph V) (v : V) :
    (insert v (G.neighborSet v)).ncard = (G.neighborSet v).ncard + 1 := by
  rw [Set.ncard_insert_of_notMem (by exact G.loopless.irrefl v)]

private theorem cluster_small {V : Type} [Fintype V] {G : SimpleGraph V}
    (hK : ∀ R : Set V, R.ncard = 5 → (G.induce R).edgeSet.ncard ≤ 8)
    (x : V) (hd : Classical.choose degreeSpec G x = 4) :
    (Classical.choose clusterSpec G x).ncard ≤ 2 := by
  classical
  let R := insert x (G.neighborSet x)
  let C := Classical.choose clusterSpec G x
  have hR : R.ncard = 5 := by
    rw [Classical.choose_spec degreeSpec] at hd
    change (G.neighborSet x).ncard = 4 at hd
    exact (closed_card G x).trans (by omega)
  have hC : C ⊆ R := by
    intro y hy
    dsimp only [C] at hy
    rw [Classical.choose_spec clusterSpec] at hy
    have e := hy.2
    rw [Classical.choose_spec twinsSpec] at e
    change y ∈ insert x (G.neighborSet x)
    rw [e]
    exact Set.mem_insert _ _
  have adjC (a b : R) (ha : a.val ∈ C) (hne : a ≠ b) : (G.induce R).Adj a b := by
    dsimp only [C] at ha
    rw [Classical.choose_spec clusterSpec] at ha
    have e := ha.2
    rw [Classical.choose_spec twinsSpec] at e
    have hh := b.2
    change b.val ∈ insert x (G.neighborSet x) at hh
    rw [e] at hh
    exact (Set.mem_insert_iff.mp hh).resolve_left
      (fun he => hne (Subtype.ext he.symm))
  by_contra! hlarge
  change 2 < C.ncard at hlarge
  let J := G.induce R
  let M := (⊤ : SimpleGraph R).edgeSet \ J.edgeSet
  have hcap : M.ncard ≤ 1 := by
    let A := (Subtype.val : R → V) ⁻¹' (R \ C)
    have hA : A.ncard = (R \ C).ncard := by
      have eq : (Subtype.val : R → V) '' A = R \ C := by
        ext v
        exact ⟨fun ⟨a,ha,he⟩ => (show a.val = v from he) ▸ ha, fun ha => ⟨(⟨v,ha.1⟩ : R),(show (⟨v,ha.1⟩ : R) ∈ A from ha),rfl⟩⟩
      rw [← eq, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hl := Set.ncard_sdiff_add_ncard_of_subset hC
    have hsize : A.ncard ≤ 2 := by omega
    have hm : M ⊆ inducedEdges (⊤ : SimpleGraph R) A := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hne : a ≠ b := he.1
        apply mem_inducedEdges.mpr
        refine ⟨hne, ⟨a.2, fun hc => he.2 (adjC a b hc hne)⟩,
          ⟨b.2, fun hc => he.2 (adjC b a hc hne.symm).symm⟩⟩
    have hs := Set.ncard_le_ncard hm
    rw [inducedEdges_card] at hs
    letI : Fintype A := Fintype.ofFinite _
    letI : DecidableRel ((⊤ : SimpleGraph R).induce A).Adj := Classical.decRel _
    have he : ((⊤ : SimpleGraph R).induce A).edgeSet.ncard ≤ A.ncard.choose 2 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← Nat.card_coe_set_eq A, Nat.card_eq_fintype_card]
      exact SimpleGraph.card_edgeFinset_le_card_choose_two
    have hnum : A.ncard.choose 2 ≤ 1 := by
      interval_cases A.ncard <;> decide
    omega
  letI : Fintype R := Fintype.ofFinite _
  have hc : Fintype.card R = 5 := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hR]
  have h := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono (le_top : J ≤ ⊤))
  change M.ncard + J.edgeSet.ncard = _ at h
  rw [top_edges hc] at h
  have he := hK R hR
  change J.edgeSet.ncard ≤ 8 at he
  omega

private theorem clique_four_closed {V : Type} [Finite V] {G : SimpleGraph V}
    {Q : Finset V} (hQ : G.IsClique Q) (hc : Q.card = 4)
    {x : V} (hx : x ∈ Q) (hd : Classical.choose degreeSpec G x = 4) :
    ∃ a ∉ Q, insert x (G.neighborSet x) = insert a (Q : Set V) := by
  classical
  let N := insert x (G.neighborSet x)
  have hsub : (Q : Set V) ⊆ N := by
    intro y hy
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr (hQ hx hy (Ne.symm h))
  have hN : N.ncard = 5 := by
    rw [Classical.choose_spec degreeSpec] at hd
    change (G.neighborSet x).ncard = 4 at hd
    exact (closed_card G x).trans (by omega)
  have hD := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [Set.ncard_coe_finset,hN,hc] at hD
  obtain ⟨a,ha⟩ := (Set.ncard_eq_one (s := N \ (Q : Set V))).mp (by omega)
  have he : a ∈ N \ (Q : Set V) := ha.symm ▸ Set.mem_singleton a
  refine ⟨a,he.2,?_⟩
  calc
    N = (N \ (Q : Set V)) ∪ ↑Q := (sdiff_union_of_subset hsub).symm
    _ = insert a (Q : Set V) := by rw [ha,Set.singleton_union]

set_option maxHeartbeats 1200000 in
private theorem extension_colors :
    ∀ a b c d : Fin 4, a ≠ b →
      ∃ i j : Fin 4, i ≠ j ∧ i ≠ a ∧ i ≠ c ∧ i ≠ d ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d := by
  decide

set_option maxHeartbeats 1200000 in
private theorem same_extra {V : Type} [Fintype V] {G : SimpleGraph V}
    (hn : ¬ G.Colorable 4)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    {Q : Finset V} (hQ : G.IsClique Q) (hc : Q.card = 4)
    {x y a b : V} (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y)
    (ha : a ∉ Q) (hb : b ∉ Q)
    (hxa : insert x (G.neighborSet x) = insert a (Q : Set V))
    (hyb : insert y (G.neighborSet y) = insert b (Q : Set V)) : a = b := by
  classical
  by_contra hab
  let A : Set V := {v | v ≠ x ∧ v ≠ y}
  have hA : A ≠ univ := by
    intro h
    have hmem : x ∈ A := h.symm ▸ trivial
    exact hmem.1 rfl
  let a' : A := ⟨a,fun h => ha (h.symm ▸ hx),fun h => ha (h.symm ▸ hy)⟩
  let b' : A := ⟨b,fun h => hb (h.symm ▸ hx),fun h => hb (h.symm ▸ hy)⟩
  obtain ⟨f⟩ := hAdd A hA a' b'
  have hf : f a' ≠ f b' := f.valid (Or.inr ⟨rfl,fun h => hab (congrArg Subtype.val h)⟩)
  let K := (Q.erase x).erase y
  have hy' : y ∈ Q.erase x := Finset.mem_erase.mpr ⟨hne.symm,hy⟩
  have hK : K.card = 2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx,hc]
  have hK' : (↑K : Set V).ncard = 2 := by rwa [Set.ncard_coe_finset]
  obtain ⟨c,d,_,he⟩ := Set.ncard_eq_two.mp hK'
  have hm (v : V) (hv : v ∈ K) : v ∈ A := by
    have h := Finset.mem_erase.mp hv
    exact ⟨(Finset.mem_erase.mp h.2).1,h.1⟩
  let c' : A := ⟨c,hm c (show c ∈ (↑K : Set V) from he.symm ▸ Set.mem_insert _ _)⟩
  let d' : A := ⟨d,hm d (show d ∈ (↑K : Set V) from he.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  obtain ⟨i,j,hij,hia,hic,hid,hjb,hjc,hjd⟩ := extension_colors _ _ _ _ hf
  let g (v : V) := if h : v ∈ A then f ⟨v,h⟩ else if v = x then i else j
  have gx : g x = i := by simp [g,A]
  have gy : g y = j := by simp [g,A,hne.symm]
  have gx_rest (v : A) (hv : G.Adj x v) : i ≠ f v := by
    have hh : v.val ∈ insert x (G.neighborSet x) := Or.inr hv
    rw [hxa] at hh
    rcases Set.mem_insert_iff.mp hh with h | h
    · have hv' : v = a' := Subtype.ext h
      exact hv'.symm ▸ hia
    · have hk : v.val ∈ (↑K : Set V) := Finset.mem_erase.mpr
        ⟨v.2.2,Finset.mem_erase.mpr ⟨v.2.1,h⟩⟩
      rw [he] at hk
      rcases Set.mem_insert_iff.mp hk with h | h
      · have hv' : v = c' := Subtype.ext h
        exact hv'.symm ▸ hic
      · have hv' : v = d' := Subtype.ext (Set.mem_singleton_iff.mp h)
        exact hv'.symm ▸ hid
  have gy_rest (v : A) (hv : G.Adj y v) : j ≠ f v := by
    have hh : v.val ∈ insert y (G.neighborSet y) := Or.inr hv
    rw [hyb] at hh
    rcases Set.mem_insert_iff.mp hh with h | h
    · have hv' : v = b' := Subtype.ext h
      exact hv'.symm ▸ hjb
    · have hk : v.val ∈ (↑K : Set V) := Finset.mem_erase.mpr
        ⟨v.2.2,Finset.mem_erase.mpr ⟨v.2.1,h⟩⟩
      rw [he] at hk
      rcases Set.mem_insert_iff.mp hk with h | h
      · have hv' : v = c' := Subtype.ext h
        exact hv'.symm ▸ hjc
      · have hv' : v = d' := Subtype.ext (Set.mem_singleton_iff.mp h)
        exact hv'.symm ▸ hjd
  have all (s : V) : s ∈ A ∨ s = x ∨ s = y := by
    dsimp [A]
    tauto
  apply hn
  refine ⟨Coloring.mk g ?_⟩
  intro s t hst
  rcases all s with hs | rfl | rfl <;> rcases all t with ht | rfl | rfl
  · dsimp only [g]
    rw [dif_pos hs,dif_pos ht]
    exact f.valid (Or.inl hst)
  · rw [gx]
    simpa only [g,dif_pos hs] using (gx_rest ⟨s,hs⟩ hst.symm).symm
  · rw [gy]
    simpa only [g,dif_pos hs] using (gy_rest ⟨s,hs⟩ hst.symm).symm
  · rw [gx]
    simpa only [g,dif_pos ht] using gx_rest ⟨t,ht⟩ hst
  · exact (hst.ne rfl).elim
  · rwa [gx,gy]
  · rw [gy]
    simpa only [g,dif_pos ht] using gy_rest ⟨t,ht⟩ hst
  · rw [gx,gy]
    exact hij.symm
  · exact (hst.ne rfl).elim

private theorem clique_four_cluster {V : Type} [Fintype V] {G : SimpleGraph V}
    (minimum : Classical.choose minimalSpec G)
    (hAdd : ∀ R : Set V, R ≠ univ → ∀ x y : R, (addEdge (G.induce R) x y).Colorable 4)
    (Q : Finset V) (hQ : G.IsClique Q) (hc : Q.card = 4)
    (x : V) (hx : x ∈ Q) (hd : Classical.choose degreeSpec G x = 4) :
    Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Classical.choose degreeSpec G y = 4} := by
  classical
  have hbad := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec,
    Classical.choose_spec criticalSpec] at hbad
  rw [Classical.choose_spec clusterSpec, Classical.choose_spec twinsSpec]
  ext y
  constructor
  · intro hy
    refine ⟨?_,hy.1⟩
    by_contra hn
    apply no_five_clique minimum (R := insert y (Q : Set V))
    · rw [Set.ncard_insert_of_notMem hn,Set.ncard_coe_finset,hc]
    · have hN : (Q : Set V) ⊆ insert y (G.neighborSet y) := by
        intro z hz
        rw [← hy.2]
        by_cases he : z = x
        · exact Or.inl he
        · exact Or.inr (hQ hx hz (Ne.symm he))
      have hAdj (z : V) (hz : z ∈ Q) : G.Adj y z :=
        (Set.mem_insert_iff.mp (hN hz)).resolve_left (fun h => hn (h ▸ hz))
      intro a ha b hb hne
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · rcases Set.mem_insert_iff.mp hb with h | hb
        · exact (hne h.symm).elim
        · exact hAdj _ hb
      · rcases Set.mem_insert_iff.mp hb with h | hb
        · exact h.symm ▸ (hAdj _ ha).symm
        · exact hQ ha hb hne
  · rintro ⟨hy,hyD⟩
    refine ⟨hyD,?_⟩
    by_cases h : x = y
    · rw [h]
    · obtain ⟨a,ha,hxa⟩ := clique_four_closed hQ hc hx hd
      obtain ⟨b,hb,hyb⟩ := clique_four_closed hQ hc hy hyD
      rw [hxa,hyb,same_extra hbad.1.1.1 hAdd hQ hc hx hy h ha hb hxa hyb]

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1.H3 := by
  classical
  intro density bounds tight edgeColor V _ G minimum border lower
  have h : ∀ R : Set V, R.Nonempty → R ≠ univ → rho G univ + 8 ≤ rho G R := by
    simpa only [Classical.choose_spec rhoSpec] using lower
  have adding := adding_colorable density bounds tight edgeColor minimum border h
  have hK := no_almost_five minimum adding
  dsimp only
  refine ⟨?_,hK,cluster_small hK,clique_four_cluster minimum adding⟩
  simpa only [Classical.choose_spec addSpec] using adding
