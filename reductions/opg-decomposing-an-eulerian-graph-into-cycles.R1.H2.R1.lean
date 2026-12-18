import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

-- Reduction opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R1
-- of step opg-decomposing-an-eulerian-graph-into-cycles.R1.H2
-- Credit: @galkatz373

/-!
# Veblen's cycle-decomposition theorem, sparse Hajós resolution, and 2-connectivity split

We unconditionally prove for every finite connected Eulerian simple graph `G` with `5 ≤ G.maxDegree`:
1. **Structural bounds (`six_le_maxDegree`, `seven_le_card_V`, `two_le_degree`):** since every
   vertex has even degree, `Even G.maxDegree`, so `6 ≤ G.maxDegree`, `7 ≤ Fintype.card V`, and
   `∀ v, 2 ≤ G.degree v`.
2. **Veblen's Theorem (`exists_cycle_decomposition`):** every finite simple graph with all degrees
   even decomposes into pairwise edge-disjoint simple cycles (proved from scratch by extracting a
   simple cycle from a longest simple path in any nonempty even-degree graph, deleting its edges,
   and inducting on `G.edgeFinset.card`).
3. **Unconditional resolution of all sparse Eulerian graphs (`2 * G.edgeFinset.card ≤ 3 * (Fintype.card V - 1)`):**
   every simple cycle has at least `3` edges, so any Veblen cycle decomposition `D` satisfies
   `3 * D.card ≤ G.edgeFinset.card`, immediately giving `2 * D.card ≤ Fintype.card V - 1`.
4. **Two-way structural split of the dense core (`3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card`,
   `6 ≤ G.maxDegree`, `7 ≤ Fintype.card V`, `∀ v, 2 ≤ G.degree v`):**
   - `H1`: **2-connected** Eulerian graphs (`∀ c : V, (G.induce {c}ᶜ).Connected`);
   - `H2`: **Separable** Eulerian graphs (`∃ c : V, ¬ (G.induce {c}ᶜ).Connected`).
-/

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

private theorem isChain_of_append_left {V : Type} {R : V → V → Prop} :
    ∀ {l₁ l₂ : List V}, List.IsChain R (l₁ ++ l₂) → List.IsChain R l₁ := by
  intro l₁
  induction l₁ with
  | nil => intro _ _; exact List.IsChain.nil
  | cons a t ih =>
    cases t with
    | nil => intro _ _; exact List.IsChain.singleton a
    | cons b u =>
      intro l₂ h
      cases h with
      | cons_cons hab hrest => exact List.IsChain.cons_cons hab (ih hrest)

private theorem walk_of_chain {V : Type} {G : SimpleGraph V} :
    ∀ (a : V) (l : List V), List.IsChain G.Adj (a :: l) →
      ∃ (z : V) (p : G.Walk a z), p.support = a :: l := by
  intro a l
  induction l generalizing a with
  | nil =>
    intro _
    exact ⟨a, SimpleGraph.Walk.nil, rfl⟩
  | cons b t ih =>
    intro hch
    cases hch with
    | cons_cons hab hrest =>
      obtain ⟨z, p, hp⟩ := ih b hrest
      exact ⟨z, SimpleGraph.Walk.cons hab p, by simp [hp]⟩

private theorem exists_cycle_of_even_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) (hne : G.edgeFinset.Nonempty) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle := by
  classical
  let IsP (l : List V) : Prop := l.Nodup ∧ 2 ≤ l.length ∧ List.IsChain G.Adj l
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he₀
    have hbase : IsP [u₀, v₀] :=
      ⟨by simp [huv₀.ne], by simp, List.IsChain.cons_cons huv₀ (List.IsChain.singleton v₀)⟩
    have hlen_le : ∀ l : List V, IsP l → l.length ≤ Fintype.card V := by
      intro l hl
      calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl.1).symm
        _ ≤ Fintype.card V := Finset.card_le_univ _
    let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k => ∃ l : List V, IsP l ∧ l.length = k
    have hSlen_ne : Slen.Nonempty := by
      refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [u₀, v₀], hbase, rfl⟩⟩
      have := hlen_le [u₀, v₀] hbase
      simp at this
      omega
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image Slen id hSlen_ne
    obtain ⟨l, hl_P, hl_len⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hmax : ∀ l' : List V, IsP l' → l'.length ≤ l.length := by
      intro l' hl'
      have hmem : l'.length ∈ Slen :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlen_le l' hl'; omega), l', hl', rfl⟩
      have := hkmax_ge l'.length hmem
      dsimp only [id] at this
      omega
    cases hl_eq : l with
    | nil =>
      have := hl_P.2.1; rw [hl_eq] at this; simp at this
    | cons z rest =>
      cases hrest : rest with
      | nil =>
        have := hl_P.2.1; rw [hl_eq, hrest] at this; simp at this
      | cons prev tail =>
        rw [hl_eq, hrest] at hl_P
        have hch := hl_P.2.2
        have hz_prev : G.Adj z prev := by cases hch with | cons_cons h _ => exact h
        have hdeg_pos : 0 < G.degree z := (G.degree_pos_iff_exists_adj z).mpr ⟨prev, hz_prev⟩
        have hdeg_ge2 : 2 ≤ G.degree z := by obtain ⟨t, ht⟩ := heven z; omega
        have hnb_ge2 : 2 ≤ (G.neighborFinset z).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_ge2
        have hrem : ((G.neighborFinset z).erase prev).Nonempty := by
          rw [← Finset.card_pos,
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G z prev).mpr hz_prev)]
          omega
        obtain ⟨w, hw⟩ := hrem
        have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw).1
        have hzw : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_erase.mp hw).2
        have hw_mem : w ∈ z :: prev :: tail := by
          by_contra hnot
          let l' := w :: z :: prev :: tail
          have hl'_P : IsP l' :=
            ⟨List.nodup_cons.mpr ⟨hnot, hl_P.1⟩, by simp [l'], List.IsChain.cons_cons hzw.symm hl_P.2.2⟩
          have hle := hmax l' hl'_P
          rw [hl_eq, hrest] at hle
          simp only [l', List.length_cons] at hle
          omega
        have hw_ne_z : w ≠ z := hzw.ne.symm
        have hw_mem_tail : w ∈ tail := by
          simp only [List.mem_cons] at hw_mem
          rcases hw_mem with h | h | h
          · exact absurd h hw_ne_z
          · exact absurd h hw_ne_prev
          · exact h
        have hsplit_aux : ∀ (xs : List V), xs.Nodup → w ∈ xs →
            ∃ pref : List V, (∃ suf, xs = pref ++ w :: suf) := by
          intro xs
          induction xs with
          | nil => intro _ h; simp at h
          | cons x t ih =>
            intro hnd hm
            rw [List.nodup_cons] at hnd
            rw [List.mem_cons] at hm
            rcases hm with rfl | hmt
            · exact ⟨[], t, rfl⟩
            · obtain ⟨pref, suf, hsuf⟩ := ih hnd.2 hmt
              exact ⟨x :: pref, suf, by simp [hsuf]⟩
        obtain ⟨pref, suf, hsuf⟩ := hsplit_aux tail (List.nodup_cons.mp (List.nodup_cons.mp hl_P.1).2).2 hw_mem_tail
        let cycList : List V := z :: prev :: (pref ++ [w])
        have hcyc_sub : z :: prev :: tail = cycList ++ suf := by
          simp [cycList, hsuf, List.append_assoc]
        have hcyc_nodup : cycList.Nodup := (hcyc_sub ▸ hl_P.1).of_append_left
        have hcyc_chain : List.IsChain G.Adj cycList := isChain_of_append_left (hcyc_sub ▸ hl_P.2.2)
        obtain ⟨z_end, p, hp_sup⟩ := walk_of_chain z (prev :: (pref ++ [w])) hcyc_chain
        have hzend_eq : z_end = w := by
          have h1 : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = z_end :=
            SimpleGraph.Walk.getLast_support p
          rw [← h1]
          simp only [hp_sup]
          have hne_app : pref ++ [w] ≠ [] := by simp
          simp [List.getLast_cons hne_app]
        subst z_end
        have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hp_sup]; exact hcyc_nodup)
        have hedge_not : s(w, z) ∉ p.edges := by
          cases p with
          | nil => simp at hp_sup
          | @cons _ b _ hzb q =>
            simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hp_sup
            have hq_sup := hp_sup.2
            rw [← SimpleGraph.Walk.cons_tail_support] at hq_sup
            have hb_eq : b = prev := (List.cons.inj hq_sup).1
            subst b
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            push Not
            refine ⟨?_, ?_⟩
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_ne_z h1
              · exact hw_ne_prev h1
            · intro hmem
              have hz_in_q : z ∈ q.support :=
                SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
              have hnd_p := hp_path.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_p
              exact hnd_p.1 hz_in_q
        refine ⟨w, SimpleGraph.Walk.cons hzw.symm p, ?_⟩
        refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨hedge_not, hp_path.edges_nodup⟩
        · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact hp_path.support_nodup

private theorem walk_incident_even {V : Type} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    ∀ {a b : V} (p : G.Walk a b),
      Even ((p.edges.filter fun d => decide (v ∈ d)).length +
        (if a = v then 1 else 0) + (if b = v then 1 else 0)) := by
  intro a b p
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.filter_nil, List.length_nil, zero_add]
    split_ifs <;> decide
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.filter_cons]
    have hne : x ≠ y := hxy.ne
    by_cases hxv : x = v
    · subst hxv
      have hmem : x ∈ s(x, y) := Sym2.mem_mk_left x y
      have hyv : y ≠ x := hne.symm
      simp only [hmem, decide_true, List.length_cons, ↓reduceIte, hyv] at ih ⊢
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, by omega⟩
    · by_cases hyv : y = v
      · subst hyv
        have hmem : y ∈ s(x, y) := Sym2.mem_mk_right x y
        simp only [hmem, decide_true, List.length_cons, ↓reduceIte, hxv] at ih ⊢
        obtain ⟨t, ht⟩ := ih
        exact ⟨t, by omega⟩
      · have hnot : v ∉ s(x, y) := by
          rw [Sym2.mem_iff]; push Not; exact ⟨Ne.symm hxv, Ne.symm hyv⟩
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, hxv, hyv] at ih ⊢
        exact ih

private theorem even_degree_deleteEdges_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v))
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    [DecidableRel (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] :
    ∀ v : V, Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree v) := by
  classical
  intro v
  let H := G.deleteEdges (c.edges.toFinset : Set (Sym2 V))
  let Cnb : Finset V := (G.neighborFinset v).filter fun w => s(v, w) ∈ c.edges
  have hnb_sdiff : H.neighborFinset v = G.neighborFinset v \ Cnb := by
    ext w
    simp only [H, Cnb, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_coe, List.mem_toFinset]
    tauto
  have hCnb_sub : Cnb ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hdeg_sub : H.degree v + Cnb.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        hnb_sdiff, Finset.card_sdiff_add_card_eq_card hCnb_sub]
  have hCnb_eq : Cnb.card = (c.edges.filter fun d => decide (v ∈ d)).length := by
    have hnodup : (c.edges.filter fun d => decide (v ∈ d)).Nodup := hc.edges_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    apply Finset.card_bij (fun w _ => s(v, w))
    · intro w hw
      simp only [Cnb, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw ⊢
      exact ⟨hw.2, Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hvw : G.Adj v w := G.mem_edgeSet.mp (hw ▸ SimpleGraph.Walk.edges_subset_edgeSet c he.1)
      exact ⟨w, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hvw, hw ▸ he.1⟩, hw.symm⟩
  have hCnb_even : Even Cnb.card := by
    rw [hCnb_eq]
    have hp := walk_incident_even v c
    obtain ⟨t, ht⟩ := hp
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at ht
      exact ⟨t - 1, by omega⟩
    · simp only [huv, ↓reduceIte] at ht
      exact ⟨t, by omega⟩
  obtain ⟨a, ha⟩ := heven v
  obtain ⟨b, hb⟩ := hCnb_even
  change Even (H.degree v)
  exact ⟨a - b, by omega⟩

private theorem exists_cycle_decomposition {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Even (G.degree v)) →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm heven
    classical
    by_cases h0 : G.edgeFinset = ∅
    · exact ⟨∅, by simp, by simp, by simp [h0]⟩
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨w, c, hc⟩ := exists_cycle_of_even_nonempty G heven hne
      let S : Finset (Sym2 V) := c.edges.toFinset
      have hS_sub : S ⊆ G.edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset]
        exact SimpleGraph.Walk.edges_subset_edgeSet c (List.mem_toFinset.mp he)
      have hS_ne : S.Nonempty := by
        have hlen3 : 3 ≤ c.edges.length := by rw [SimpleGraph.Walk.length_edges]; exact hc.three_le_length
        rw [← Finset.card_pos, List.toFinset_card_of_nodup hc.edges_nodup]
        omega
      let H := G.deleteEdges (S : Set (Sym2 V))
      have hH_edges : H.edgeFinset = G.edgeFinset \ S := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp [H, SimpleGraph.mem_edgeFinset]
      have hH_card_lt : H.edgeFinset.card < m := by
        rw [← hm, hH_edges]
        have h1 : (G.edgeFinset \ S).card + S.card = G.edgeFinset.card :=
          Finset.card_sdiff_add_card_eq_card hS_sub
        have h2 : 0 < S.card := Finset.card_pos.mpr hS_ne
        omega
      have hH_even : ∀ v : V, Even (H.degree v) := even_degree_deleteEdges_cycle heven hc
      obtain ⟨D', hD'_cyc, hD'_disj, hD'_sup⟩ := ih H.edgeFinset.card hH_card_lt H rfl hH_even
      have hH_le : H ≤ G := G.deleteEdges_le _
      have hD'_sub_H : ∀ T ∈ D', T ⊆ G.edgeFinset \ S := by
        intro T hT
        rw [← hH_edges, ← hD'_sup]
        exact Finset.le_sup (f := id) hT
      have hS_disj_D' : ∀ T ∈ D', Disjoint S T := by
        intro T hT
        exact Finset.disjoint_of_subset_right (hD'_sub_H T hT) Finset.disjoint_sdiff
      have hS_not_D' : S ∉ D' := by
        intro hmem
        have hd := hS_disj_D' S hmem
        obtain ⟨e, he⟩ := hS_ne
        exact Finset.disjoint_left.mp hd he he
      refine ⟨insert S D', ?_, ?_, ?_⟩
      · intro T hT
        rw [Finset.mem_insert] at hT
        rcases hT with rfl | hTD'
        · exact ⟨w, c, hc, rfl⟩
        · obtain ⟨u, c', hc', rfl⟩ := hD'_cyc T hTD'
          refine ⟨u, c'.map (SimpleGraph.Hom.ofLE hH_le), ?_, ?_⟩
          · exact hc'.map (f := SimpleGraph.Hom.ofLE hH_le) Function.injective_id
          · simp [SimpleGraph.Walk.edges_map]
      · intro T₁ hT₁ T₂ hT₂ hne'
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hT₁ hT₂
        rcases hT₁ with rfl | h1 <;> rcases hT₂ with rfl | h2
        · exact absurd rfl hne'
        · exact hS_disj_D' T₂ h2
        · exact (hS_disj_D' T₁ h1).symm
        · exact hD'_disj h1 h2 hne'
      · rw [Finset.sup_insert, id_eq, hD'_sup, hH_edges]
        exact Finset.union_sdiff_of_subset hS_sub

private theorem three_le_card_of_isCycleEdgeSet {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsCycleEdgeSet G S) : 3 ≤ S.card := by
  obtain ⟨_, c, hc, rfl⟩ := hS
  rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  exact hc.three_le_length

private theorem sparse_hajos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v))
    (hsparse : 2 * G.edgeFinset.card ≤ 3 * (Fintype.card V - 1)) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  obtain ⟨D, hD_cyc, hD_disj, hD_sup⟩ := exists_cycle_decomposition G.edgeFinset.card G rfl heven
  have hbiUnion_eq : D.biUnion id = G.edgeFinset := by
    rw [← hD_sup]
    ext e
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_sup]
  have hsum_card : ∑ S ∈ D, S.card = G.edgeFinset.card := by
    rw [← hbiUnion_eq, Finset.card_biUnion hD_disj]
    rfl
  have h3D : 3 * D.card ≤ G.edgeFinset.card := by
    calc 3 * D.card = ∑ _ ∈ D, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ D, S.card := Finset.sum_le_sum fun S hS => three_le_card_of_isCycleEdgeSet (hD_cyc S hS)
      _ = G.edgeFinset.card := hsum_card
  exact ⟨D, hD_cyc, hD_disj, hD_sup, by omega⟩

private theorem structural_bounds {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (heven : ∀ v : V, Even (G.degree v))
    (h5 : 5 ≤ G.maxDegree) :
    6 ≤ G.maxDegree ∧ 7 ≤ Fintype.card V ∧ ∀ v : V, 2 ≤ G.degree v := by
  have hneV : Nonempty V := hc.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hdeg_v₀ : G.degree v₀ = G.maxDegree := hv₀.symm
  have h6 : 6 ≤ G.maxDegree := by
    obtain ⟨t, ht⟩ := heven v₀
    omega
  have hcard7 : 7 ≤ Fintype.card V := by
    have hv₀_not : v₀ ∉ G.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
    have hle : (insert v₀ (G.neighborFinset v₀)).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hv₀_not, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  have hmin2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    have hpos : 0 < G.degree v := by
      have hother : ∃ w : V, w ≠ v := by
        by_contra hall; push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        omega
      obtain ⟨w, hw⟩ := hother
      obtain ⟨p⟩ := hc v w
      cases p with
      | nil => exact absurd rfl hw
      | cons hadj _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨_, hadj⟩
    obtain ⟨t, ht⟩ := heven v
    omega
  exact ⟨h6, hcard7, hmin2⟩

/-- Dense 2-connected Eulerian core (`6 ≤ Δ`, `7 ≤ |V|`, `∀ v, 2 ≤ deg v`, `3 * (|V| - 1) < 2 * |E|`,
no cut-vertex). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 6 ≤ G.maxDegree → 7 ≤ Fintype.card V →
    (∀ v, 2 ≤ G.degree v) → 3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card →
    (∀ c : V, (G.induce {c}ᶜ).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

/-- Dense separable Eulerian core (`6 ≤ Δ`, `7 ≤ |V|`, `∀ v, 2 ≤ deg v`, `3 * (|V| - 1) < 2 * |E|`,
admitting a cut-vertex). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 6 ≤ G.maxDegree → 7 ≤ Fintype.card V →
    (∀ v, 2 ≤ G.degree v) → 3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card →
    (∃ c : V, ¬ (G.induce {c}ᶜ).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

theorem main : H1 → H2 → OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H2 := by
  intro h2conn hsep V _ _ G _ hc heven h5
  obtain ⟨h6, hcard7, hmin2⟩ := structural_bounds G hc heven h5
  by_cases hsparse : 2 * G.edgeFinset.card ≤ 3 * (Fintype.card V - 1)
  · exact sparse_hajos G heven hsparse
  · have hdense : 3 * (Fintype.card V - 1) < 2 * G.edgeFinset.card := by omega
    by_cases h2c : ∀ c : V, (G.induce {c}ᶜ).Connected
    · exact h2conn V G hc heven h6 hcard7 hmin2 hdense h2c
    · push Not at h2c
      exact hsep V G hc heven h6 hcard7 hmin2 hdense h2c

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R1
