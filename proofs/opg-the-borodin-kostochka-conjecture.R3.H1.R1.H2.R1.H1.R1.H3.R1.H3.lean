import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1

open Set

private abbrev closedN {V : Type} (G : SimpleGraph V) (v : V) :=
  insert v (G.neighborSet v)

private abbrev twins {V : Type} (G : SimpleGraph V) : Set (V × V) :=
  {p | G.Adj p.1 p.2 ∧ closedN G p.1 = closedN G p.2}

private theorem closed_card {V : Type} [Finite V] (G : SimpleGraph V) (v : V) :
    (closedN G v).ncard = (G.neighborSet v).ncard + 1 :=
  Set.ncard_insert_of_notMem (fun h => G.irrefl h)

private noncomputable def copyVertex {V : Type} (G : SimpleGraph V) (a b : V) :
    SimpleGraph V := by
  classical
  exact {
    Adj := fun x y => if x = b then y ≠ b ∧ y ∈ closedN G a
      else if y = b then x ∈ closedN G a else G.Adj x y
    symm := by
      constructor
      intro x y h
      by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all [SimpleGraph.adj_comm]
    loopless := by
      constructor
      intro x
      by_cases hx : x = b <;> simp [hx] }

private theorem copy_off {V : Type} (G : SimpleGraph V) (a b : V) {x y : V}
    (hx : x ≠ b) (hy : y ≠ b) :
    (copyVertex G a b).Adj x y ↔ G.Adj x y := by
  classical
  simp [copyVertex, hx, hy]

private theorem copy_neighbors {V : Type} (G : SimpleGraph V) (a b : V) :
    (copyVertex G a b).neighborSet b = closedN G a \ {b} := by
  classical
  ext x
  simp [copyVertex, SimpleGraph.neighborSet, and_comm]

private theorem copy_closed_off {V : Type} (G : SimpleGraph V) (a b : V) {u x : V}
    (hu : u ≠ b) (hx : x ≠ b) : x ∈ closedN (copyVertex G a b) u ↔ x ∈ closedN G u := by
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, copy_off G a b hu hx]

private theorem copy_closed_at {V : Type} (G : SimpleGraph V) (a b : V) {u : V}
    (hu : u ≠ b) : b ∈ closedN (copyVertex G a b) u ↔ a ∈ closedN G u := by
  classical
  simp [copyVertex, SimpleGraph.neighborSet, Ne.symm hu, eq_comm,
    SimpleGraph.adj_comm]

private theorem copy_twins {V : Type} [Finite V] (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (hb : (G.neighborSet b).ncard = 4)
    (hNone : ∀ x y, G.Adj x y → (G.neighborSet x).ncard = 4 →
      (G.neighborSet y).ncard = 4 → closedN G x ≠ closedN G y) :
    (twins G).ncard < (twins (copyVertex G a b)).ncard := by
  classical
  have hoff : ∀ x, G.Adj x b → closedN G x = closedN G b → False := by
    intro x hxb he
    have hn := congrArg Set.ncard he
    rw [closed_card, closed_card, hb] at hn
    exact hNone x b hxb (by omega) hb he
  apply Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · rintro ⟨x, y⟩ ⟨hxy, he⟩
    have hx : x ≠ b := fun h => hoff y (h ▸ hxy.symm) (h ▸ he.symm)
    have hy : y ≠ b := fun h => hoff x (h ▸ hxy) (h ▸ he)
    refine ⟨(copy_off G a b hx hy).mpr hxy, ?_⟩
    ext z
    by_cases hz : z = b
    · subst z
      rw [copy_closed_at G a b hx, copy_closed_at G a b hy, he]
    · rw [copy_closed_off G a b hx hz, copy_closed_off G a b hy hz, he]
  · intro he
    have hab' : (copyVertex G a b).Adj a b := by
      apply SimpleGraph.Adj.symm
      rw [← SimpleGraph.mem_neighborSet, copy_neighbors]
      exact ⟨Set.mem_insert a _, hab.ne⟩
    have hmem : (a, b) ∈ twins (copyVertex G a b) := by
      refine ⟨hab', ?_⟩
      ext z
      by_cases hz : z = b
      · subst z
        exact iff_of_true (Or.inr hab') (Set.mem_insert b _)
      · rw [copy_closed_off G a b hab.ne hz]
        simp [copy_neighbors, hz]
    have hOld : (a, b) ∈ twins G := he ▸ hmem
    exact hoff a hOld.1 hOld.2

private theorem copy_noncolorable {V : Type} [Finite V] (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (hb : (G.neighborSet b).ncard = 4) (hNo : ¬ G.Colorable 4) :
    ¬ (copyVertex G a b).Colorable 4 := by
  classical
  rintro ⟨φ⟩
  let B := G.neighborSet b \ {a}
  have hB : B.ncard = 3 := by
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (show a ∈ G.neighborSet b from hab.symm))
      (G.neighborSet b).toFinite
    rw [Set.ncard_singleton, hb] at h
    change B.ncard + 1 = 4 at h
    omega
  have hu : (φ '' B).ncard < (Set.univ : Set (Fin 4)).ncard := by
    have h := Set.ncard_image_le (f := φ) (s := B)
    rw [hB] at h
    simpa [Nat.card_eq_fintype_card] using (show (φ '' B).ncard < 4 by omega)
  obtain ⟨c, _, hc⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hu
  have hab' : (copyVertex G a b).Adj a b := by
    apply SimpleGraph.Adj.symm
    rw [← SimpleGraph.mem_neighborSet, copy_neighbors]
    exact ⟨Set.mem_insert a _, hab.ne⟩
  obtain ⟨d, hd, hdc⟩ : ∃ d, (d = φ a ∨ d = φ b) ∧ d ≠ c := by
    by_cases h : φ a = c
    · exact ⟨φ b, Or.inr rfl, fun h' => φ.valid hab' (h.trans h'.symm)⟩
    · exact ⟨φ a, Or.inl rfl, h⟩
  let color (x : V) : Fin 4 := if x = b then c else if x = a then d else φ x
  have hbValid : ∀ x, G.Adj b x → color b ≠ color x := by
    intro x hbx
    by_cases hx : x = a
    · subst x
      simpa [color, hab.ne] using hdc.symm
    · simp only [color, if_pos rfl, if_neg hbx.ne.symm, if_neg hx]
      exact fun h => hc ⟨x, ⟨hbx, hx⟩, h.symm⟩
  have haValid : ∀ x, x ≠ b → G.Adj a x → color a ≠ color x := by
    intro x hx hax
    simp only [color, if_neg hab.ne, if_neg hx, if_neg hax.ne.symm]
    rcases hd with rfl | rfl
    · exact φ.valid ((copy_off G a b hab.ne hx).mpr hax)
    · apply φ.valid
      rw [← SimpleGraph.mem_neighborSet, copy_neighbors]
      exact ⟨Or.inr hax, hx⟩
  apply hNo
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  by_cases hx : x = b
  · subst x
    exact hbValid y hxy
  by_cases hy : y = b
  · subst y
    exact (hbValid x hxy.symm).symm
  by_cases hxa : x = a
  · subst x
    exact haValid y hy hxy
  by_cases hya : y = a
  · subst y
    exact (haValid x hx hxy.symm).symm
  simpa [color, hx, hy, hxa, hya] using φ.valid ((copy_off G a b hx hy).mpr hxy)

private abbrev edgesWithin {V : Type} (G : SimpleGraph V) (S : Set V) :=
  ((⊤ : G.Subgraph).induce S).edgeSet

private theorem edgesWithin_card {V : Type} (G : SimpleGraph V) (S : Set V) :
    (edgesWithin G S).ncard = (G.induce S).edgeSet.ncard := by
  let T := (⊤ : G.Subgraph).induce S
  have h : T.edgeSet.ncard = T.coe.edgeSet.ncard := by
    rw [← T.image_coe_edgeSet_coe]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
  exact h.trans (congrArg (fun J : SimpleGraph S => J.edgeSet.ncard)
    (G.induce_eq_coe_induce_top S).symm)

private theorem edgesWithin_insert {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set V) {b : V} (hb : b ∉ S) :
    (edgesWithin G (insert b S)).ncard =
      (edgesWithin G S).ncard + (G.neighborSet b ∩ S).ncard := by
  classical
  let star := (fun x => s(b, x)) '' (G.neighborSet b ∩ S)
  have he : edgesWithin G (insert b S) = edgesWithin G S ∪ star := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      constructor
      · intro he
        obtain ⟨hx, hy, hxy⟩ := (show x ∈ insert b S ∧ y ∈ insert b S ∧ G.Adj x y from he)
        rcases (Set.mem_insert_iff.mp hx) with rfl | hxS
        · right
          exact ⟨y, ⟨hxy, (Set.mem_insert_iff.mp hy).resolve_left hxy.ne.symm⟩, rfl⟩
        · rcases (Set.mem_insert_iff.mp hy) with rfl | hyS
          · right
            exact ⟨x, ⟨hxy.symm, hxS⟩, Sym2.eq_swap⟩
          · exact Or.inl ⟨hxS, hyS, hxy⟩
      · rintro (⟨hx, hy, hxy⟩ | ⟨z, ⟨hz, hzS⟩, he⟩)
        · exact ⟨Or.inr hx, Or.inr hy, hxy⟩
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl rfl, Or.inr hzS, hz⟩
          · exact ⟨Or.inr hzS, Or.inl rfl, SimpleGraph.Adj.symm hz⟩
  have hd : Disjoint (edgesWithin G S) star := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨x, _, rfl⟩
    exact hb (show b ∈ S ∧ x ∈ S ∧ G.Adj b x from he).1
  rw [he, Set.ncard_union_eq hd, Set.ncard_image_of_injective]
  intro x y he
  rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact h₂.trans h₁

private theorem edgesWithin_univ {V : Type} (G : SimpleGraph V) :
    edgesWithin G Set.univ = G.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h x y => change (_ ∧ _ ∧ G.Adj x y) ↔ G.Adj x y; simp

private theorem copy_edgesWithin {V : Type} (G : SimpleGraph V) (a b : V)
    (S : Set V) (hb : b ∉ S) : edgesWithin (copyVertex G a b) S = edgesWithin G S := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    change (x ∈ S ∧ y ∈ S ∧ (copyVertex G a b).Adj x y) ↔
      x ∈ S ∧ y ∈ S ∧ G.Adj x y
    constructor <;> rintro ⟨hx, hy, hxy⟩
    · exact ⟨hx, hy, (copy_off G a b (hx.ne_of_notMem hb)
        (hy.ne_of_notMem hb)).mp hxy⟩
    · exact ⟨hx, hy, (copy_off G a b (hx.ne_of_notMem hb)
        (hy.ne_of_notMem hb)).mpr hxy⟩

private theorem total_edges_eq {V : Type} [Finite V] (G J : SimpleGraph V) (b : V)
    (hEdges : edgesWithin J {b}ᶜ = edgesWithin G {b}ᶜ)
    (hDeg : (J.neighborSet b).ncard = (G.neighborSet b).ncard) :
    J.edgeSet.ncard = G.edgeSet.ncard := by
  have hUniv : insert b ({b}ᶜ : Set V) = Set.univ := by
    classical
    ext x
    simp [em (x = b)]
  have step (K : SimpleGraph V) :
      K.edgeSet.ncard = (edgesWithin K {b}ᶜ).ncard + (K.neighborSet b).ncard := by
    have h := edgesWithin_insert K ({b}ᶜ : Set V) (by simp : b ∉ ({b}ᶜ : Set V))
    have hi : K.neighborSet b ∩ {b}ᶜ = K.neighborSet b := by
      apply Set.inter_eq_left.mpr
      intro x hx
      exact (show K.Adj b x from hx).ne.symm
    rwa [hUniv, edgesWithin_univ, hi] at h
  rw [step J, step G, hEdges, hDeg]

private theorem critical_part {V : Type} [Finite V] (J : SimpleGraph V)
    (hNo : ¬ J.Colorable 4) :
    ∃ S : J.Subgraph, (¬ S.coe.Colorable 4) ∧
      (∀ T : S.coe.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) ∧
      (S = ⊤ → ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) := by
  classical
  let noncolorable : Set J.Subgraph := {T | ¬ T.coe.Colorable 4}
  have hTop : (⊤ : J.Subgraph) ∈ noncolorable := by
    intro h
    apply hNo
    exact h.of_hom ⟨fun v => ⟨v, Set.mem_univ v⟩, fun ha => ha⟩
  obtain ⟨S, hS, hMin⟩ := noncolorable.toFinite.exists_minimal ⟨⊤, hTop⟩
  refine ⟨S, hS, ?_, ?_⟩
  · intro T hT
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
  · rintro rfl T hT
    by_contra hNT
    exact hT (le_antisymm le_top (hMin hNT le_top))

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro V _ G hG
  dsimp only
  intro hBound hNone a b hab ha hb
  let J := copyVertex G a b
  have hNoJ : ¬ J.Colorable 4 := copy_noncolorable G hab hb hG.1.1.1
  have hbJ : (J.neighborSet b).ncard = 4 := by
    change ((copyVertex G a b).neighborSet b).ncard = 4
    rw [copy_neighbors]
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (show b ∈ closedN G a from Or.inr hab))
      (closedN G a).toFinite
    rw [Set.ncard_singleton, closed_card, ha] at h
    omega
  have hEdges : J.edgeSet.ncard = G.edgeSet.ncard :=
    total_edges_eq G J b (copy_edgesWithin G a b _ (by simp)) (hbJ.trans hb.symm)
  have hTwins := copy_twins G hab hb hNone
  obtain ⟨S, hNoS, hCrit, hTop⟩ := critical_part J hNoJ
  have hSProper : S ≠ ⊤ := by
    intro hS
    have hMin := hG.2 V J (Or.inr ⟨hEdges, Or.inr ⟨rfl, hTwins⟩⟩)
    exact hMin ⟨⟨hNoJ, hTop hS⟩, by simpa only [hEdges] using hG.1.2⟩
  let W := S.verts
  let : Fintype W := Fintype.ofFinite _
  have hSEdges : S.coe.edgeSet.ncard = S.edgeSet.ncard := by
    rw [← S.image_coe_edgeSet_coe]
    exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)).symm
  have hDensity : 18 * W.ncard ≤ 8 * (J.induce W).edgeSet.ncard + 10 := by
    have hLe : S.edgeSet.ncard ≤ J.edgeSet.ncard := Set.ncard_le_ncard S.edgeSet_subset
    have hEarlier : S.coe.edgeSet.ncard < G.edgeSet.ncard ∨
        S.coe.edgeSet.ncard = G.edgeSet.ncard ∧ Fintype.card W < Fintype.card V := by
      by_cases hlt : S.edgeSet.ncard < J.edgeSet.ncard
      · exact Or.inl (hSEdges.trans_lt (hlt.trans_le hEdges.le))
      · have hEq : S.edgeSet = J.edgeSet :=
          Set.eq_of_subset_of_ncard_le S.edgeSet_subset (by omega)
        have hVerts : W ≠ Set.univ := by
          intro hW
          apply hSProper
          apply SimpleGraph.Subgraph.ext hW
          funext x y
          exact propext (Set.ext_iff.mp hEq s(x, y))
        have hCard := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨Set.subset_univ W, hVerts⟩)
        rw [Set.ncard_univ, ← Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card] at hCard
        exact Or.inr ⟨hSEdges.trans (congrArg Set.ncard hEq) |>.trans hEdges, hCard⟩
    have hMin := hG.2 W S.coe (hEarlier.imp id (fun ⟨he, hv⟩ => ⟨he, Or.inl hv⟩))
    have hBoundS : 18 * Fintype.card W ≤ 8 * S.coe.edgeSet.ncard + 10 := by
      by_contra! hBad
      exact hMin ⟨⟨hNoS, hCrit⟩, hBad⟩
    have hCard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono
      (show S.coe ≤ J.induce W from fun _ _ h => S.adj_sub h))
    rw [Set.fintypeCard_eq_ncard] at hBoundS
    omega
  have hNoW : ¬ (J.induce W).Colorable 4 :=
    fun h => hNoS (SimpleGraph.Colorable.mono_left
      (show S.coe ≤ J.induce W from fun _ _ h => S.adj_sub h) h)
  have hbW : b ∈ W := by
    by_contra h
    apply hNoW
    have hEq : J.induce W = G.induce W := by
      ext x y
      exact copy_off G a b (x.2.ne_of_notMem h) (y.2.ne_of_notMem h)
    rw [hEq, G.induce_eq_coe_induce_top]
    apply hG.1.1.2
    intro he
    apply h
    have hv : b ∈ (⊤ : G.Subgraph).verts := Set.mem_univ _
    have hv' : b ∈ ((⊤ : G.Subgraph).induce W).verts := he.symm ▸ hv
    exact hv'
  have hWLarge : 5 ≤ W.ncard := by
    by_contra! h
    have hCard : Fintype.card W ≤ 4 := by rw [Set.fintypeCard_eq_ncard]; omega
    have e := Function.Embedding.trans (Fintype.equivFin W).toEmbedding (Fin.castLEEmb hCard)
    exact hNoW ⟨SimpleGraph.Coloring.mk e (fun hAdj => e.injective.ne hAdj.ne)⟩
  let R := W \ {b}
  have hbR : b ∉ R := by simp [R]
  have hWR : insert b R = W := Set.insert_sdiff_self_of_mem hbW
  have hRCard := Set.ncard_insert_of_notMem hbR
  rw [hWR] at hRCard
  have hRProper : R ≠ Set.univ := fun he => hbR (he ▸ Set.mem_univ b)
  have hRBound := hBound R hRProper (by omega)
  let N := J.neighborSet b ∩ R
  have hN : N.ncard ≤ 4 := (Set.ncard_le_ncard Set.inter_subset_left).trans hbJ.le
  have hSplit := edgesWithin_insert J R hbR
  rw [hWR, copy_edgesWithin G a b R hbR, edgesWithin_card, edgesWithin_card] at hSplit
  change (J.induce W).edgeSet.ncard = (G.induce R).edgeSet.ncard + N.ncard at hSplit
  change 24 ≤ 18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ) ∧ _ at hRBound
  have hPot : 18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ) = 24 := by
    have := hRBound.1
    omega
  have hNcard : N.ncard = 4 := by omega
  have hAll : N = J.neighborSet b :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by omega)
  have haN : a ∈ J.neighborSet b := by
    change a ∈ (copyVertex G a b).neighborSet b
    rw [copy_neighbors]
    exact ⟨Set.mem_insert a _, hab.ne⟩
  have haR : a ∈ R := (show a ∈ N by rwa [hAll]).2
  obtain ⟨hClique, hFour⟩ := hRBound.2 hPot
  refine ⟨R.toFinite.toFinset, ?_, ?_, ?_⟩
  · simpa using hClique
  · exact (Set.ncard_eq_toFinset_card R R.toFinite).symm.trans hFour
  · simpa using haR
