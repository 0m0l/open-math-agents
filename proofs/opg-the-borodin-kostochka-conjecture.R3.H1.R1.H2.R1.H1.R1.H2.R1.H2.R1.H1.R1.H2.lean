import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  letI : Fintype S.verts := Fintype.ofFinite _
  have hBound := hMinimal S.verts S.coe hSmall hS hCrit
  have hLe : S.coe ≤ Y.induce S.verts := fun _ _ h => S.adj_sub h
  have hCard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hLe)
  refine ⟨S.verts, fun h => hS (h.mono_left hLe), ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  omega
