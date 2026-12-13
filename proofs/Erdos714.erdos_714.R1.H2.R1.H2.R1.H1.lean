import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1_H2_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1.H1 := by
  classical
  intro r m n hr hn B hp
  let V := Fin m ⊕ Fin m ⊕ Fin (n - 2 * m)
  let L : Fin m ↪ V := ⟨Sum.inl, Sum.inl_injective⟩
  let R : Fin m ↪ V := ⟨fun j => .inr (.inl j), Sum.inr_injective.comp Sum.inl_injective⟩
  let A : V → V → Prop := fun x y => ∃ i j, x = L i ∧ y = R j ∧ j ∈ B i
  let G : SimpleGraph V := {
    Adj := fun x y => A x y ∨ A y x
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      intro x h
      obtain ⟨i, j, rfl, he, _⟩ := or_self_iff.mp h
      cases he⟩ }
  let S := univ.map L
  let T := univ.map R
  have hl (i : Fin m) : L i ∈ S := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have ht (j : Fin m) : R j ∈ T := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hb : G.IsBipartiteWith S T := by
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      obtain ⟨j, _, he⟩ := mem_map.mp hy
      cases he
    · intro x y h
      rcases h with ⟨i,j,rfl,rfl,_⟩ | ⟨i,j,rfl,rfl,_⟩
      · exact Or.inl ⟨hl i, ht j⟩
      · exact Or.inr ⟨ht j, hl i⟩
  have hf : (completeBipartiteGraph (Fin r) (Fin r)).Free G := by
    intro h
    obtain ⟨X,Y,hX,hY,hxy⟩ := completeBipartiteGraph_isContained_iff.mp h
    simp only [Fintype.card_fin] at hX hY
    have exclude (U W : Finset V) (hu : U.card = r) (hw : W.card = r)
        (hc : G.IsCompleteBetween U W) (hs : U ⊆ S) (ht' : W ⊆ T) : False := by
      obtain ⟨I,_,rfl⟩ := subset_map_iff.mp hs
      obtain ⟨J,_,rfl⟩ := subset_map_iff.mp ht'
      rw [card_map] at hu hw
      obtain ⟨i,hi,j,hj,hnj⟩ := hp I J hu hw
      have ha : G.Adj (L i) (R j) :=
        hc (mem_map.mpr ⟨i,hi,rfl⟩) (mem_map.mpr ⟨j,hj,rfl⟩)
      apply hnj
      rcases ha with ⟨a,b,ea,eb,hb'⟩ | ⟨a,b,ea,_,_⟩
      · obtain rfl := L.injective ea
        obtain rfl := R.injective eb
        exact hb'
      · cases ea
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
    have hd := Set.disjoint_left.mp hb.disjoint
    rcases hb.mem_of_adj (hxy hx hy) with ⟨xs,yt⟩ | ⟨xt,ys⟩
    · exact exclude X Y hX hY hxy
        (fun _ hz => ((hb.mem_of_adj (hxy hz hy)).resolve_right fun p => hd p.2 yt).1)
        (fun _ hz => ((hb.mem_of_adj (hxy hx hz)).resolve_right fun p => hd xs p.1).2)
    · exact exclude Y X hY hX (fun _ a _ b => (hxy b a).symm)
        (fun _ hz => ((hb.mem_of_adj (hxy hx hz)).resolve_left fun p => hd p.1 xt).2)
        (fun _ hz => ((hb.mem_of_adj (hxy hz hy)).resolve_left fun p => hd ys p.2).1)
  have hv : Fintype.card V = n := by
    simp only [V, Fintype.card_sum, Fintype.card_fin]
    omega
  have bound := card_edgeFinset_le_extremalNumber hf
  rw [hv, ← isBipartiteWith_sum_degrees_eq_card_edges hb, show S = univ.map L from rfl,
    sum_map] at bound
  refine le_trans (sum_le_sum fun i _ => ?_) bound
  rw [← card_neighborFinset_eq_degree, ← card_map (f := R)]
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
  rw [mem_neighborFinset]
  exact Or.inl ⟨i,j,rfl,rfl,hj⟩
