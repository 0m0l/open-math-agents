import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

-- Reduction opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R2 of step opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R2


open SimpleGraph

/-- Partition into the union of an edge-disjoint packing of g-cycles and a
remainder with strictly greater girth. Both graphs keep all vertices. -/
lemma pack {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℕ) (hg : 0 < g)
    (hG : (g : ℕ∞) ≤ G.egirth) :
    ∃ F R : SimpleGraph V, F ≤ G ∧ R ≤ G ∧
      G.edgeSet.ncard ≤ F.edgeSet.ncard + R.edgeSet.ncard ∧
      (g : ℕ∞) ≤ F.egirth ∧ (g : ℕ∞) < R.egirth ∧
      ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧ ⋃₀ P = F.edgeSet ∧
        ∀ s ∈ P, ∃ a : V, ∃ w : F.Walk a a, w.IsCycle ∧ w.length = g ∧ w.edgeSet = s := by
  classical
  let C (s : Set (Sym2 V)) := ∃ a : V, ∃ w : G.Walk a a,
    w.IsCycle ∧ w.length = g ∧ w.edgeSet = s
  let good : Set (Set (Set (Sym2 V))) := {P | P.PairwiseDisjoint id ∧ ∀ s ∈ P, C s}
  obtain ⟨P, hp, hmax⟩ := good.toFinite.exists_maximal
    (show good.Nonempty from ⟨∅, by simp [good]⟩)
  change P.PairwiseDisjoint id ∧ ∀ s ∈ P, C s at hp
  have sub : ⋃₀ P ⊆ G.edgeSet := by
    intro e he
    obtain ⟨s,hs,he⟩ := Set.mem_sUnion.mp he
    obtain ⟨a,w,_,_,rfl⟩ := hp.2 s hs
    exact w.edges_subset_edgeSet he
  let R := G.deleteEdges (⋃₀ P)
  let F := G.deleteEdges R.edgeSet
  have er : R.edgeSet = G.edgeSet \ ⋃₀ P := edgeSet_deleteEdges _
  have ef : F.edgeSet = ⋃₀ P := by
    unfold F
    rw [edgeSet_deleteEdges, er]
    exact Set.sdiff_sdiff_cancel_left sub
  have leR : R ≤ G := deleteEdges_le _
  have leF : F ≤ G := deleteEdges_le _
  refine ⟨F,R,leF,leR,?_,hG.trans (egirth_anti leF),?_,P,hp.1,ef.symm,?_⟩
  · refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le F.edgeSet R.edgeSet)
    rw [er,ef]
    exact fun e he => or_iff_not_imp_left.mpr fun hn => ⟨he,hn⟩
  · by_contra! h
    have eq := le_antisymm h (hG.trans (egirth_anti leR))
    have cyc : ¬ R.IsAcyclic := by
      intro ha
      rw [ha.egirth_eq_top] at eq
      simp at eq
    obtain ⟨a,w,hw,ew⟩ := exists_egirth_eq_length.mpr cyc
    have len : w.length = g := ENat.natCast_inj.mp (ew.symm.trans eq)
    have dis : ∀ s ∈ P, Disjoint w.edgeSet s := by
      intro s hs
      apply Set.disjoint_left.mpr
      intro e he hes
      have mem : e ∈ R.edgeSet := w.edges_subset_edgeSet he
      rw [er] at mem
      exact mem.2 (Set.mem_sUnion.mpr ⟨s, hs, hes⟩)
    have incl : ∀ e ∈ w.edges, e ∈ G.edgeSet :=
      fun e he => (edgeSet_mono leR) (w.edges_subset_edgeSet he)
    have ins : insert w.edgeSet P ∈ good := by
      constructor
      · intro s hs t ht ne
        rcases Set.mem_insert_iff.mp hs with rfl|hs <;>
          rcases Set.mem_insert_iff.mp ht with rfl|ht
        · exact (ne rfl).elim
        · exact dis t ht
        · exact (dis s hs).symm
        · exact hp.1 hs ht ne
      · intro s hs
        rcases Set.mem_insert_iff.mp hs with rfl|hs
        · exact ⟨a,w.transfer G incl, hw.transfer incl,
            (w.length_transfer incl).trans len, w.edgeSet_transfer incl⟩
        · exact hp.2 s hs
    have mem : w.edgeSet ∈ P := hmax ins (Set.subset_insert _ _) (Set.mem_insert _ _)
    have nil : w.edges = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      exact Set.disjoint_left.mp (dis _ mem) he he
    have zero := w.length_edges
    rw [nil, List.length_nil, len] at zero
    omega
  · intro s hs
    obtain ⟨a,w,hw,len,rfl⟩ := hp.2 s hs
    have incl : ∀ e ∈ w.edges, e ∈ F.edgeSet := by
      rw [ef]
      exact fun e he => Set.mem_sUnion.mpr ⟨_,hs,he⟩
    exact ⟨a,w.transfer F incl, hw.transfer incl, (w.length_transfer incl).trans len,
      w.edgeSet_transfer incl⟩

lemma send_back {U V : Type} {A : SimpleGraph U} {G : SimpleGraph V}
    (f : A.Copy G) (H : A.Subgraph) :
    H.coe.IsBipartite → ∃ K : G.Subgraph, (H.verts.Nonempty → K.verts.Nonempty) ∧
      K.edgeSet.ncard = H.edgeSet.ncard ∧ K.verts.ncard = H.verts.ncard ∧
      K.coe.egirth = H.coe.egirth ∧ K.coe.IsBipartite := by
  intro hb
  refine ⟨H.map f.toHom, fun h => h.image _, ?_, ?_, (f.isoSubgraphMap H).egirth_eq.symm,
    Colorable.of_hom (f.isoSubgraphMap H).symm.toHom hb⟩
  · rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective f.injective)]
  · rw [Subgraph.map_verts, Set.ncard_image_of_injective _ f.injective]



/-- Initial bipartite girth-six case. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.IsBipartite ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (5 : ℕ∞) < H.coe.egirth

/-- Increase girth by a single step, only on bipartite graphs admitting an
edge partition into cycles of the prescribed even length, with no shorter cycles. -/
def H2 : Prop := ∀ g k : ℕ, 6 ≤ g → Even g → 0 < k → ∃ d : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsBipartite →
    (g : ℕ∞) ≤ G.egirth →
    (∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧ ⋃₀ P = G.edgeSet ∧
      ∀ s ∈ P, ∃ a : V, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = g ∧ w.edgeSet = s) →
    (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

lemma lift_once (step : H2) (g k : ℕ) (hg : 6 ≤ g) (hk : 0 < k) :
    ∃ d : ℕ, 0 < d ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsBipartite →
      (g : ℕ∞) ≤ G.egirth →
      (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
  classical
  obtain ⟨d,hd⟩ : ∃ d : ℕ, Even g → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsBipartite → (g : ℕ∞) ≤ G.egirth →
      (∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧ ⋃₀ P = G.edgeSet ∧
        ∀ s ∈ P, ∃ a : V, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = g ∧ w.edgeSet = s) →
      (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
    by_cases h : Even g
    · obtain ⟨d,hd⟩ := step g k hg h hk
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun e => (h e).elim⟩
  refine ⟨d+k, by omega, ?_⟩
  intro V inst G bip gir dense
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have dz : (0:ℝ) < ↑(d+k) := by exact_mod_cast (show 0 < d+k by omega)
    rw [show Fintype.card V = 0 by omega, Nat.cast_zero, div_zero] at dense
    exact (not_lt_of_ge dense) dz
  have pos : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  obtain ⟨F,R,lf,lr,sz,gf,gr,P,pd,un,cycles⟩ := pack G g (by omega) gir
  have alt : (k:ℝ) ≤ 2 * (R.edgeSet.ncard:ℝ) / (Fintype.card V:ℝ) ∨
      (d:ℝ) < 2 * (F.edgeSet.ncard:ℝ) / (Fintype.card V:ℝ) := by
    rw [le_div_iff₀ pos] at dense
    push_cast at dense
    rw [le_div_iff₀ pos, lt_div_iff₀ pos]
    have e : (G.edgeSet.ncard:ℝ) ≤ F.edgeSet.ncard + (R.edgeSet.ncard:ℝ) := by exact_mod_cast sz
    by_cases h : (k:ℝ) * Fintype.card V ≤ 2 * R.edgeSet.ncard
    · exact Or.inl h
    · right; linarith
  rcases alt with r|f
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
    have ne : (⊤ : R.Subgraph).verts.Nonempty := ⟨v, Set.mem_univ _⟩
    obtain ⟨K,ne',edges,verts,eg,_⟩ := send_back (Copy.ofLE R G lr) ⊤
      (IsBipartite.subgraph (Colorable.mono_left lr bip) ⊤)
    refine ⟨K, ne' ne, ?_, ?_⟩
    · rw [edges, verts]
      change (k:ℝ) ≤ 2 * (R.edgeSet.ncard:ℝ) / ((Set.univ : Set V).ncard:ℝ)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card]
    · rw [eg, Subgraph.topIso.egirth_eq]
      exact gr
  · have bF : F.IsBipartite := Colorable.mono_left lf bip
    have ev : Even g := by
      have ne : F.edgeSet.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.mp h] at f
        simp at f
        exact (not_lt_of_ge (Nat.cast_nonneg d)) f
      obtain ⟨e,he⟩ := ne
      rw [← un] at he
      obtain ⟨s,hs,_⟩ := Set.mem_sUnion.mp he
      obtain ⟨a,w,_,len,_⟩ := cycles s hs
      rw [← len]
      exact two_colorable_iff_forall_loop_even.mp bF a w
    obtain ⟨J,ne,deg,gir'⟩ := hd ev V F bF gf ⟨P,pd,un,cycles⟩ f.le
    obtain ⟨K,ne',edges,verts,eg,_⟩ := send_back (Copy.ofLE F G lf) J (bF.subgraph J)
    exact ⟨K, ne' ne, by rwa [edges, verts], by rwa [eg]⟩

theorem main : H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H2 := by
  intro base step
  classical
  have grow (g k : ℕ) (hk : 0 < k) :
      ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
        ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.coe.IsBipartite ∧
          (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧
          (g : ℕ∞) < H.coe.egirth := by
    induction g using Nat.strong_induction_on generalizing k with
    | h g ih =>
      by_cases low : g ≤ 5
      · obtain ⟨d,hd⟩ := base k hk
        refine ⟨d, ?_⟩
        intro V _ G h
        obtain ⟨H,ne,bip,deg,gir⟩ := hd V G h
        exact ⟨H,ne,bip,deg,lt_of_le_of_lt (by exact_mod_cast low : (g:ℕ∞) ≤ 5) gir⟩
      obtain ⟨m,hm,upgrade⟩ := lift_once step g k (by omega) hk
      obtain ⟨d,hd⟩ := ih (g-1) (by omega) m hm
      refine ⟨d, ?_⟩
      intro V _ G h
      obtain ⟨H,ne,bip,deg,gir⟩ := hd V G h
      have gg : (g:ℕ∞) ≤ H.coe.egirth := by
        have e := (ENat.add_one_le_iff (by simp : ((g-1:ℕ):ℕ∞) ≠ ⊤)).mpr gir
        rwa [← Nat.cast_succ, show (g-1).succ = g by omega] at e
      have deg' : (m:ℝ) ≤ 2 * (H.coe.edgeSet.ncard : ℝ) / (Fintype.card H.verts : ℝ) := by
        rw [← H.image_coe_edgeSet_coe,
          Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
          ← Nat.card_coe_set_eq H.verts, Nat.card_eq_fintype_card (α := H.verts)] at deg
        exact deg
      obtain ⟨J,nj,dj,gj⟩ := upgrade _ H.coe bip gg deg'
      let f : H.coe.Copy G := ⟨H.hom, Subtype.val_injective⟩
      obtain ⟨K,nk,edges,verts,eg,bk⟩ := send_back f J (bip.subgraph J)
      exact ⟨K, nk nj, bk, by rwa [edges,verts], by rwa [eg]⟩
  intro g k _ hk
  obtain ⟨d,hd⟩ := grow g k hk
  refine ⟨d, ?_⟩
  intro V _ G h
  obtain ⟨H,ne,_,deg,gir⟩ := hd V G h
  exact ⟨H,ne,deg,gir⟩

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R2
