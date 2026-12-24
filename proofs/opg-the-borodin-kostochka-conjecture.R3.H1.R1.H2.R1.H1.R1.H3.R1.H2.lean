import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1

private theorem sparse_witness {W : Type} [Fintype W] (Y : SimpleGraph W) (m : ℕ)
    (hMinimal : ∀ (X : Type) [Fintype X] (J : SimpleGraph X), J.edgeSet.ncard < m →
      ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
      18 * Fintype.card X ≤ 8 * J.edgeSet.ncard + 10)
    (hEdges : Y.edgeSet.ncard < m) (hNo : ¬ Y.Colorable 4) :
    ∃ T : Set W, ¬ (Y.induce T).Colorable 4 ∧
      18 * T.ncard ≤ 8 * (Y.induce T).edgeSet.ncard + 10 := by
  classical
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
  have hSmall : S.coe.edgeSet.ncard < m := by omega
  let _ : Fintype S.verts := Fintype.ofFinite _
  have hBound := hMinimal S.verts S.coe hSmall hS hCrit
  have hLe : S.coe ≤ Y.induce S.verts := fun _ _ h => S.adj_sub h
  have hCard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hLe)
  refine ⟨S.verts, fun h => hS (h.mono_left hLe), ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  omega

private theorem closed_eq_insert {V : Type} [Finite V] (G : SimpleGraph V)
    (Q : Finset V) (hQ : G.IsClique Q) (hCard : Q.card = 4) {v : V}
    (hv : v ∈ Q) (hDeg : (G.neighborSet v).ncard = 4) :
    ∃ x ∉ Q, insert v (G.neighborSet v) = insert x (Q : Set V) := by
  classical
  let N := insert v (G.neighborSet v)
  have hSub : (Q : Set V) ⊆ N := by
    intro w hw
    by_cases he : w = v
    · exact Or.inl he
    · exact Or.inr (hQ hv hw (Ne.symm he))
  have hN : N.ncard = 5 := by
    rw [Set.ncard_insert_of_notMem (show v ∉ G.neighborSet v from G.irrefl), hDeg]
  have hQn : (Q : Set V).ncard = 4 := by simpa using hCard
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp
    (show (N \ (Q : Set V)).ncard = 1 by
      have := Set.ncard_sdiff_add_ncard_of_subset hSub
      omega)
  have hxN : x ∈ N \ (Q : Set V) := by rw [hx]; simp
  refine ⟨x, hxN.2, ?_⟩
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ N.toFinite
  · exact Set.insert_subset hxN.1 hSub
  · rw [Set.ncard_insert_of_notMem hxN.2, hN, hQn]

private theorem induced_edge_ncard {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).edgeSet.ncard = (G.induce S).edgeSet.ncard := by
  classical
  let J := (⊤ : G.Subgraph).induce S
  have h : J.edgeSet.ncard = J.coe.edgeSet.ncard := by
    rw [← J.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
  exact h.trans
    (congrArg (fun K : SimpleGraph S => K.edgeSet.ncard) (G.induce_eq_coe_induce_top S).symm)

private theorem edge_bound {V W : Type} [Finite V] [Finite W]
    (Y : SimpleGraph W) (f : W → V) (hf : Function.Injective f) (E : Set (Sym2 V))
    (h : ∀ ⦃u v⦄, Y.Adj u v → s(f u, f v) ∈ E) :
    Y.edgeSet.ncard ≤ E.ncard := by
  rw [← Set.ncard_image_of_injective Y.edgeSet (Sym2.map.injective hf)]
  refine Set.ncard_le_ncard ?_ E.toFinite
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | h u v => exact h he

private theorem choose_colors :
    ∀ (r s x y : Fin 4), r ≠ s → x ≠ y →
      ∃ p q : Fin 4, p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ x ∧
        q ≠ r ∧ q ≠ s ∧ q ≠ y := by decide

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro V _ G hG
  dsimp only
  intro hPotential Q hQ hCard a ha b hb hab hDa hDb
  obtain ⟨x, hx, hAx⟩ := closed_eq_insert G Q hQ hCard ha hDa
  obtain ⟨y, hy, hBy⟩ := closed_eq_insert G Q hQ hCard hb hDb
  by_contra hClosed
  have hxy : x ≠ y := by
    intro h
    apply hClosed
    rw [hAx, hBy, h]
  let S : Set V := {v | v ≠ a ∧ v ≠ b}
  have hxS : x ∈ S := ⟨fun h => hx (h.symm ▸ ha), fun h => hx (h.symm ▸ hb)⟩
  have hyS : y ∈ S := ⟨fun h => hy (h.symm ▸ ha), fun h => hy (h.symm ▸ hb)⟩
  let X : S := ⟨x, hxS⟩
  let Y : S := ⟨y, hyS⟩
  let _ : Fintype S := Fintype.ofFinite _
  let extra := SimpleGraph.fromEdgeSet ({s(X, Y)} : Set (Sym2 S))
  let J := G.induce S ⊔ extra
  have hExtra : J.Adj X Y :=
    Or.inr ⟨Set.mem_singleton _, fun h => hxy (congrArg Subtype.val h)⟩
  have hMap {u v : S} (h : J.Adj u v) : G.Adj u.val v.val ∨ s(u.val, v.val) = s(x, y) := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg (Sym2.map Subtype.val) h.1)
  have hSmall : J.edgeSet.ncard < G.edgeSet.ncard := by
    let E := ((⊤ : G.Subgraph).induce S).edgeSet
    have hJ : J.edgeSet.ncard ≤ E.ncard + 1 := by
      refine (edge_bound J Subtype.val Subtype.coe_injective (insert s(x, y) E) ?_).trans
        (Set.ncard_insert_le _ _)
      intro u v h
      rcases hMap h with hg | he
      · exact Or.inr ⟨u.2, v.2, hg⟩
      · exact Or.inl he
    have hAxAdj : G.Adj a x := by
      have hm : x ∈ insert a (G.neighborSet a) := hAx.symm ▸ Set.mem_insert x (Q : Set V)
      exact hm.resolve_left hxS.1
    have hAbEdge : s(a, b) ∈ G.edgeSet := hQ ha hb hab
    have hAxEdge : s(a, x) ∈ G.edgeSet := hAxAdj
    have hAbE : s(a, b) ∉ E := fun h => h.1.1 rfl
    have hAxE : s(a, x) ∉ E := fun h => h.1.1 rfl
    have hAbAx : s(a, b) ≠ s(a, x) := by
      simp [hxS.2.symm, hxS.1.symm]
    have hMore : (insert s(a, b) (insert s(a, x) E)).ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (Set.insert_subset hAbEdge (Set.insert_subset hAxEdge
        ((⊤ : G.Subgraph).induce S).edgeSet_subset))
    rw [Set.ncard_insert_of_notMem (fun h => h.elim hAbAx hAbE),
      Set.ncard_insert_of_notMem hAxE] at hMore
    omega
  have hMinimal (W : Type) [Fintype W] (K : SimpleGraph W)
      (hE : K.edgeSet.ncard < G.edgeSet.ncard) (hn : ¬ K.Colorable 4)
      (hp : ∀ T : K.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) :
      18 * Fintype.card W ≤ 8 * K.edgeSet.ncard + 10 := by
    by_contra! hBad
    exact hG.2 W K (Or.inl hE) ⟨⟨hn, hp⟩, hBad⟩
  have hJColor : J.Colorable 4 := by
    by_contra hJNo
    obtain ⟨T, hTNo, hTBound⟩ := sparse_witness J _ hMinimal hSmall hJNo
    let R : Set V := Subtype.val '' T
    have hRCard : R.ncard = T.ncard := Set.ncard_image_of_injective _ Subtype.coe_injective
    have hRProper : R ≠ Set.univ := by
      intro he
      obtain ⟨v, _, hv⟩ := (show a ∈ R from he.symm ▸ Set.mem_univ a)
      exact v.2.1 hv
    have hRSize : 2 ≤ R.ncard := by
      by_contra! h
      let _ : Fintype T := Fintype.ofFinite _
      have hCardT := Set.fintypeCard_eq_ncard (s := T)
      exact hTNo ((J.induce T).colorable_of_fintype.mono (by omega))
    have hREdges : (J.induce T).edgeSet.ncard ≤ (G.induce R).edgeSet.ncard + 1 := by
      let E := ((⊤ : G.Subgraph).induce R).edgeSet
      rw [← induced_edge_ncard G R]
      change (J.induce T).edgeSet.ncard ≤ E.ncard + 1
      let f (u : T) : V := u.val.val
      refine (edge_bound (J.induce T) f
        (Subtype.coe_injective.comp Subtype.coe_injective) (insert s(x, y) E) ?_).trans
          (Set.ncard_insert_le _ _)
      intro u v h
      rcases hMap h with hg | he
      · exact Or.inr ⟨⟨u.val, u.2, rfl⟩, ⟨v.val, v.2, rfl⟩, hg⟩
      · exact Or.inl he
    have h := (hPotential R hRProper hRSize).1
    omega
  obtain ⟨ψ⟩ := hJColor
  let D := (Q : Set V) \ ({a, b} : Set V)
  have hDCard : D.ncard = 2 := by
    have hPair : ({a, b} : Set V) ⊆ Q := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    have h := Set.ncard_sdiff_add_ncard_of_subset hPair
    rw [Set.ncard_pair hab, show (Q : Set V).ncard = 4 by simpa using hCard] at h
    exact Nat.add_right_cancel h
  obtain ⟨r, s, hrs, hD⟩ := Set.ncard_eq_two.mp hDCard
  have hr : r ∈ D := by simp [hD]
  have hs : s ∈ D := by simp [hD]
  have hDS {z : V} (hz : z ∈ D) : z ∈ S := by
    simpa [S, Set.mem_insert_iff] using hz.2
  have hRS : J.Adj ⟨r, hDS hr⟩ ⟨s, hDS hs⟩ := Or.inl (hQ hr.1 hs.1 hrs)
  obtain ⟨p, q, hpq, hpr, hps, hpx, hqr, hqs, hqy⟩ :=
    choose_colors _ _ _ _ (ψ.valid hRS) (ψ.valid hExtra)
  have avoids {z w : V} {c : Fin 4} (hN : insert z (G.neighborSet z) = insert w (Q : Set V))
      (hW : w ∈ S) (hcR : c ≠ ψ ⟨r, hDS hr⟩) (hcS : c ≠ ψ ⟨s, hDS hs⟩)
      (hcW : c ≠ ψ ⟨w, hW⟩) {v : V} (hv : v ∈ S) (hAdj : G.Adj z v) :
      c ≠ ψ ⟨v, hv⟩ := by
    have hm : v ∈ insert w (Q : Set V) := hN ▸ Or.inr hAdj
    rcases hm with h | h
    · subst v
      exact hcW
    · have hvD : v ∈ D := ⟨h, by simp [Set.mem_insert_iff, hv.1, hv.2]⟩
      rw [hD] at hvD
      rcases hvD with h | h
      · subst v
        exact hcR
      · have hvS : v = s := h
        subst v
        exact hcS
  let f (v : V) : Fin 4 :=
    if hv : v ∈ S then ψ ⟨v, hv⟩ else if v = a then p else q
  have hFa : f a = p := by simp [f, S]
  have hFb : f b = q := by simp [f, S, hab.symm]
  have hF {v : V} (hv : v ∈ S) : f v = ψ ⟨v, hv⟩ := dif_pos hv
  have hNotS {v : V} (hv : v ∉ S) : v = a ∨ v = b := by
    by_cases ha : v = a
    · exact Or.inl ha
    · exact Or.inr (by_contra fun hb => hv ⟨ha, hb⟩)
  have hMixed {u v : V} (hu : u ∉ S) (hv : v ∈ S) (h : G.Adj u v) : f u ≠ f v := by
    rw [hF hv]
    rcases hNotS hu with rfl | rfl
    · rw [hFa]
      exact avoids hAx hxS hpr hps hpx hv h
    · rw [hFb]
      exact avoids hBy hyS hqr hqs hqy hv h
  apply hG.1.1.1
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v huv
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [hF hu, hF hv]
    exact ψ.valid (show J.Adj ⟨u, hu⟩ ⟨v, hv⟩ from Or.inl huv)
  · exact (hMixed hv hu huv.symm).symm
  · exact hMixed hu hv huv
  · rcases hNotS hu with rfl | rfl <;> rcases hNotS hv with rfl | rfl
    · exact (G.irrefl huv).elim
    · simpa only [hFa, hFb] using hpq
    · simpa only [hFa, hFb] using hpq.symm
    · exact (G.irrefl huv).elim
