import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1

open SimpleGraph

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

private theorem add_vertex_edges {V : Type} [Finite V] (G : SimpleGraph V)
    {S N : Set V} {v : V} (hv : v ∉ S) (hN : N ⊆ S)
    (hAdj : ∀ u ∈ N, G.Adj v u) :
    (inducedEdges G S).ncard + N.ncard ≤ (inducedEdges G (insert v S)).ncard := by
  classical
  let star := (fun u => s(v, u)) '' N
  have hInj : Function.Injective (fun u : V => s(v, u)) := by
    intro u w h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, e⟩ | ⟨e, e'⟩
    · exact e
    · exact e'.trans e
  have hDisj : Disjoint (inducedEdges G S) star := by
    refine Set.disjoint_left.mpr ?_
    rintro e he ⟨u, _, rfl⟩
    exact hv ((mem_inducedEdges.mp he).2.1)
  have hSub : inducedEdges G S ∪ star ⊆ inducedEdges G (insert v S) := by
    intro e he
    rcases he with he | ⟨u, hu, rfl⟩
    · exact ⟨he.1, fun w hw => Set.mem_insert_of_mem _ (he.2 w hw)⟩
    · exact mem_inducedEdges.mpr ⟨hAdj u hu, Set.mem_insert _ _, Set.mem_insert_of_mem _ (hN hu)⟩
  have h := Set.ncard_le_ncard hSub
  rwa [Set.ncard_union_eq hDisj, Set.ncard_image_of_injective _ hInj] at h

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

private theorem edge_lift_bound {V U : Type} [Finite V] [Finite U] (G : SimpleGraph V)
    (J : SimpleGraph U) (ι : U ↪ V) (f : V → V) (R : Set V)
    (hLift : ∀ p q, J.Adj p q → ∃ u ∈ R, ∃ v ∈ R, G.Adj u v ∧ f u = ι p ∧ f v = ι q) :
    J.edgeSet.ncard ≤ (inducedEdges G R).ncard := by
  have hSub : Sym2.map ι '' J.edgeSet ⊆ Sym2.map f '' inducedEdges G R := by
    rintro z ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h p q =>
      obtain ⟨u, hu, v, hv, huv, hp, hq⟩ := hLift p q he
      exact ⟨s(u, v), mem_inducedEdges.mpr ⟨huv, hu, hv⟩,
        by rw [Sym2.map_mk, Sym2.map_mk, hp, hq]⟩
  have h := Set.ncard_le_ncard hSub
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective ι.injective)] at h
  exact h.trans Set.ncard_image_le

private theorem two_unused_colors :
    ∀ a b : Fin 4, ∃ i j : Fin 4, i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
  decide

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro V _ G hG
  dsimp only
  intro hBound x y hxy hxDegree _ hClosed
  obtain ⟨⟨hNo, hProper⟩, hSparse⟩ := hG.1
  have hAll : (inducedEdges G Set.univ).ncard = G.edgeSet.ncard := by
    simp [inducedEdges]
  let N := G.neighborSet x \ ({y} : Set V)
  have hN : N.ncard = 3 := by
    have hSub : ({y} : Set V) ⊆ G.neighborSet x := Set.singleton_subset_iff.mpr hxy
    have hc := Set.ncard_sdiff_add_ncard_of_subset hSub
    change (G.neighborSet x).ncard = 4 at hxDegree
    rw [Set.ncard_singleton, hxDegree] at hc
    exact Nat.add_right_cancel (show N.ncard + 1 = 3 + 1 from hc)
  have hNx (z : V) (hz : z ∈ N) : z ≠ x := (show G.Adj x z from hz.1).ne.symm
  have hNy (z : V) (hz : z ∈ N) : z ≠ y := fun e => hz.2 e
  have hY (z : V) (hz : z ≠ x) (hz' : z ≠ y) : G.Adj x z ↔ G.Adj y z := by
    have h := Set.ext_iff.mp hClosed z
    simpa [Set.mem_insert_iff, hz, hz'] using h
  have hAdjY (z : V) (hz : z ∈ N) : G.Adj y z :=
    (hY z (hNx z hz) (hNy z hz)).mp hz.1
  have hNotClique : ¬ G.IsClique N := by
    intro hC
    let S := insert x (insert y N)
    have hyN : y ∉ N := fun hy => hNy y hy rfl
    have hxN : x ∉ insert y N := by
      rintro (h | h)
      · exact hxy.ne h
      · exact hNx x h rfl
    have hS : S.ncard = 5 := by
      change (insert x (insert y N)).ncard = 5
      rw [Set.ncard_insert_of_notMem hxN, Set.ncard_insert_of_notMem hyN, hN]
    have hClique : G.IsClique S := by
      apply (isClique_insert_of_notMem hxN).mpr
      refine ⟨(isClique_insert_of_notMem hyN).mpr ⟨hC, hAdjY⟩, ?_⟩
      intro z hz
      exact hz.elim (fun e => e.symm ▸ hxy) (fun h => h.1)
    have hEdge : (G.induce S).edgeSet.ncard = 10 := by
      let : Fintype S := Fintype.ofFinite S
      have hCard : Fintype.card S = 5 := (Set.fintypeCard_eq_ncard _).trans hS
      rw [G.induce_eq_top.mpr hClique]
      rw [Set.ncard_eq_toFinset_card']
      change (⊤ : SimpleGraph S).edgeFinset.card = 10
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hCard]
      decide
    by_cases hSU : S = Set.univ
    · have hn : (Set.univ : Set V).ncard = Fintype.card V := by simp [Nat.card_eq_fintype_card]
      rw [hSU, hn] at hS
      have he := inducedEdges_card G S
      rw [hEdge, hSU, hAll] at he
      omega
    · have h := (hBound S hSU (by omega)).1
      omega
  obtain ⟨a, haN, b, hbN, hab, habNon⟩ :
      ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! h
    exact hNotClique (fun a ha b hb hne => h a ha b hb hne)
  let P : Set V := {a, b}
  have hP : P.ncard = 2 := by simp [P, Set.ncard_pair hab]
  have hPN : P ⊆ N := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.symm ▸ haN
    · exact (show z = b from hz).symm ▸ hbN
  obtain ⟨c, hcN, hcP⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show P.ncard < N.ncard by omega)
  have hCover : N = insert c P :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset hcN hPN) (by
      rw [Set.ncard_insert_of_notMem hcP, hP, hN])).symm
  -- Delete the twins and identify the nonadjacent common neighbors a and b.
  let D : Set V := {z | z ≠ x ∧ z ≠ y}
  let U : Set V := {z | z ≠ x ∧ z ≠ y ∧ z ≠ b}
  let A : U := ⟨a, hNx a haN, hNy a haN, hab⟩
  let f (z : V) := if z = b then a else z
  let q (z : D) : U := ⟨f z, by
    by_cases hz : z.val = b
    · rw [show f z.val = a by simp [f, hz]]
      exact A.2
    · exact ⟨by simpa [f, hz] using z.2.1, by simpa [f, hz] using z.2.2,
        by simp [f, hz]⟩⟩
  have hFpre {u v : V} (h : f u = v) : u = v ∨ u = b ∧ v = a := by
    by_cases hu : u = b
    · exact Or.inr ⟨hu, by simpa [f, hu] using h.symm⟩
    · exact Or.inl (by simpa [f, hu] using h)
  have hqAdj (u v : D) (h : G.Adj u.val v.val) : q u ≠ q v := by
    intro he
    have heq : f u.val = f v.val := congrArg Subtype.val he
    by_cases hu : u.val = b <;> by_cases hv : v.val = b
    · exact h.ne (hu.trans hv.symm)
    · have hva : v.val = a := by simpa [f, hu, hv] using heq.symm
      exact habNon (by simpa only [hu, hva] using h.symm)
    · have hua : u.val = a := by simpa [f, hu, hv] using heq
      exact habNon (by simpa only [hua, hv] using h)
    · exact h.ne (by simpa [f, hu, hv] using heq)
  let J := (G.induce D).map q
  have hJNo : ¬ J.Colorable 4 := by
    rintro ⟨φ⟩
    let color (z : V) : Fin 4 := if hz : z ∈ D then φ (q ⟨z, hz⟩) else 0
    have hAB : color a = color b := by
      have hqAB : q ⟨a, hNx a haN, hNy a haN⟩ = q ⟨b, hNx b hbN, hNy b hbN⟩ :=
        Subtype.ext (by simp [q, f])
      simpa only [color, dif_pos (show a ∈ D from ⟨hNx a haN, hNy a haN⟩),
        dif_pos (show b ∈ D from ⟨hNx b hbN, hNy b hbN⟩)] using congrArg φ hqAB
    obtain ⟨i, j, hij, hia, hic, hja, hjc⟩ := two_unused_colors (color a) (color c)
    have hFresh (z : V) (hz : z ∈ N) : i ≠ color z ∧ j ≠ color z := by
      rw [hCover] at hz
      rcases hz with h | (h | h)
      · subst z; exact ⟨hic, hjc⟩
      · subst z; exact ⟨hia, hja⟩
      · have hz' : z = b := h
        subst z
        rw [← hAB]
        exact ⟨hia, hja⟩
    let extColor (z : V) := if z = x then i else if z = y then j else color z
    have hOutside (z : V) (hz : z ∈ D) : extColor z = color z := by
      simp [extColor, hz.1, hz.2]
    have hX (z : V) (hz : G.Adj x z) : extColor x ≠ extColor z := by
      by_cases he : z = y
      · subst z
        simpa [extColor, hxy.ne.symm] using hij
      · have hn : z ∈ N := ⟨hz, he⟩
        rw [show extColor x = i by simp [extColor], hOutside z ⟨hz.ne.symm, he⟩]
        exact (hFresh z hn).1
    have hY' (z : V) (hz : G.Adj y z) : extColor y ≠ extColor z := by
      by_cases he : z = x
      · subst z
        exact (hX y hxy).symm
      · have hn : z ∈ N := ⟨(hY z he hz.ne.symm).mpr hz, hz.ne.symm⟩
        rw [show extColor y = j by simp [extColor, hxy.ne.symm],
          hOutside z ⟨he, hz.ne.symm⟩]
        exact (hFresh z hn).2
    apply hNo
    refine ⟨Coloring.mk extColor ?_⟩
    intro u v huv
    by_cases hux : u = x
    · subst u; exact hX v huv
    by_cases huy : u = y
    · subst u; exact hY' v huv
    by_cases hvx : v = x
    · subst v; exact (hX u huv.symm).symm
    by_cases hvy : v = y
    · subst v; exact (hY' u huv.symm).symm
    let hu : u ∈ D := ⟨hux, huy⟩
    let hv : v ∈ D := ⟨hvx, hvy⟩
    rw [hOutside u hu, hOutside v hv]
    simpa only [color, dif_pos hu, dif_pos hv] using
      φ.valid (show J.Adj (q ⟨u, hu⟩) (q ⟨v, hv⟩) from
        ⟨hqAdj ⟨u, hu⟩ ⟨v, hv⟩ huv, ⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩)
  have lift_J (p r : U) (h : J.Adj p r) :
      ∃ u ∈ D, ∃ v ∈ D, G.Adj u v ∧ f u = p.val ∧ f v = r.val := by
    obtain ⟨_, u, v, huv, hu, hv⟩ := h
    exact ⟨u, u.2, v, v.2, huv, congrArg Subtype.val hu, congrArg Subtype.val hv⟩
  have hJEdges : J.edgeSet.ncard ≤ (inducedEdges G D).ncard :=
    edge_lift_bound G J ⟨Subtype.val, Subtype.val_injective⟩ f D lift_J
  have hJSmall : J.edgeSet.ncard < G.edgeSet.ncard := by
    have hAdd := add_vertex_edges G (S := D) (N := {a}) (v := x)
      (fun hx => hx.1 rfl) (Set.singleton_subset_iff.mpr ⟨hNx a haN, hNy a haN⟩)
      (by intro u hu; obtain rfl := Set.mem_singleton_iff.mp hu; exact haN.1)
    rw [Set.ncard_singleton] at hAdd
    have hLe : (inducedEdges G (insert x D)).ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard fun _ he => he.1
    omega
  obtain ⟨T, hTNo, hTCrit⟩ := critical_subgraph J hJNo
  let : Fintype T.verts := Fintype.ofFinite _
  have hTEdges : T.coe.edgeSet.ncard = T.edgeSet.ncard := by
    rw [← T.image_coe_edgeSet_coe]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)).symm
  have hTJ : T.edgeSet.ncard ≤ J.edgeSet.ncard := Set.ncard_le_ncard T.edgeSet_subset
  have hTBound : 18 * T.verts.ncard ≤ 8 * T.coe.edgeSet.ncard + 10 := by
    have h := hG.2 T.verts T.coe (Or.inl (by omega))
    change ¬ ((¬ T.coe.Colorable 4 ∧ ∀ S : T.coe.Subgraph, S ≠ ⊤ → S.coe.Colorable 4) ∧
      8 * T.coe.edgeSet.ncard + 10 < 18 * Fintype.card T.verts) at h
    rw [← Set.fintypeCard_eq_ncard]
    exact Nat.le_of_not_gt fun hs => h ⟨⟨hTNo, hTCrit⟩, hs⟩
  have hAT : A ∈ T.verts := by
    by_contra hA
    have hD : D ≠ Set.univ := by
      intro h
      have hx : x ∈ D := h.symm ▸ Set.mem_univ x
      exact hx.1 rfl
    apply hTNo
    have hColor := proper_induce_colorable G hProper D hD
    let intoD (p : T.verts) : D := ⟨p.val.val, p.val.2.1, p.val.2.2.1⟩
    have hAdj (p r : T.verts) (h : T.coe.Adj p r) :
        (G.induce D).Adj (intoD p) (intoD r) := by
      obtain ⟨u, _, v, _, huv, hu, hv⟩ := lift_J p.val r.val (T.adj_sub h)
      have hVal (w : V) (z : T.verts) (hw : f w = z.val.val) : w = z.val.val := by
        rcases hFpre hw with h | ⟨_, h⟩
        · exact h
        · exact (hA ((show z.val = A from Subtype.ext h) ▸ z.2)).elim
      change G.Adj p.val.val r.val.val
      rwa [hVal u p hu, hVal v r hv] at huv
    exact hColor.of_hom ⟨intoD, hAdj _ _⟩
  -- Lift the critical subgraph through the identification, then restore the twins.
  let R : Set V := insert b (Subtype.val '' T.verts)
  let S := insert y (insert x R)
  have hRcard : R.ncard = T.verts.ncard + 1 := by
    have hbR : b ∉ Subtype.val '' T.verts := by
      rintro ⟨u, _, hu⟩
      exact u.2.2.2 hu
    change (insert b (Subtype.val '' T.verts)).ncard = T.verts.ncard + 1
    rw [Set.ncard_insert_of_notMem hbR, Set.ncard_image_of_injective _ Subtype.val_injective]
  have haR : a ∈ R := Or.inr ⟨A, hAT, rfl⟩
  have hbR : b ∈ R := Set.mem_insert _ _
  have hRD : R ⊆ D := by
    rintro z (hz | ⟨u, _, rfl⟩)
    · exact hz.symm ▸ (show b ∈ D from ⟨hNx b hbN, hNy b hbN⟩)
    · exact ⟨u.2.1, u.2.2.1⟩
  have hxR : x ∉ R := fun h => (hRD h).1 rfl
  have hyR : y ∉ R := fun h => (hRD h).2 rfl
  have hyxR : y ∉ insert x R := by
    rintro (h | h)
    · exact hxy.ne.symm h
    · exact hyR h
  have hScard : S.ncard = T.verts.ncard + 3 := by
    change (insert y (insert x R)).ncard = T.verts.ncard + 3
    rw [Set.ncard_insert_of_notMem hyxR, Set.ncard_insert_of_notMem hxR, hRcard]
  have hTE : T.coe.edgeSet.ncard ≤ (inducedEdges G R).ncard := by
    let ι : T.verts ↪ V := ⟨fun p => p.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
    apply edge_lift_bound G T.coe ι f R
    intro p r h
    obtain ⟨u, _, v, _, huv, hu, hv⟩ := lift_J p.val r.val (T.adj_sub h)
    have hMem (w : V) (z : T.verts) (hw : f w = z.val.val) : w ∈ R := by
      rcases hFpre hw with h | ⟨h, _⟩
      · exact Or.inr ⟨z.val, z.2, h.symm⟩
      · exact Or.inl h
    exact ⟨u, hMem u p hu, v, hMem v r hv, huv, hu, hv⟩
  have hAdd (B : Set V) (hBN : B ⊆ N) (hBR : B ⊆ R) :
      T.coe.edgeSet.ncard + 2 * B.ncard + 1 ≤ (inducedEdges G S).ncard := by
    have hEx := add_vertex_edges G hxR hBR (fun u hu => (hBN hu).1)
    have hxB : x ∉ B := fun h => hxR (hBR h)
    have hEy := add_vertex_edges G hyxR
      (Set.insert_subset (Set.mem_insert x R) (hBR.trans (Set.subset_insert _ _)))
      (N := insert x B) (by
        intro u hu
        exact hu.elim (fun h => h.symm ▸ hxy.symm) (fun h => hAdjY u (hBN h)))
    rw [Set.ncard_insert_of_notMem hxB] at hEy
    change _ ≤ (inducedEdges G (insert y (insert x R))).ncard
    omega
  have hPS : P ⊆ R := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.symm ▸ haR
    · exact (show z = b from hz).symm ▸ hbR
  have hES := hAdd P hPN hPS
  rw [hP, inducedEdges_card] at hES
  have hSU : S = Set.univ := by
    by_contra h
    obtain ⟨hLo, hEq⟩ := hBound S h (by omega)
    have hPot : 18 * (S.ncard : ℤ) - 8 * ((G.induce S).edgeSet.ncard : ℤ) = 24 := by
      omega
    have hClique := (hEq hPot).1
    exact habNon (hClique (Or.inr (Or.inr haR)) (Or.inr (Or.inr hbR)) hab)
  -- When the lift spans G, both twins have all three common neighbors in R.
  have hNR : N ⊆ R := by
    intro z hz
    have hzS : z ∈ S := hSU.symm ▸ Set.mem_univ z
    rcases hzS with hy | hx | hR
    · exact (hNy z hz hy).elim
    · exact (hNx z hz hx).elim
    · exact hR
  have hBig := hAdd N (fun _ h => h) hNR
  rw [hN, hSU, hAll] at hBig
  have hn : (Set.univ : Set V).ncard = Fintype.card V := by simp [Nat.card_eq_fintype_card]
  rw [hSU, hn] at hScard
  omega
