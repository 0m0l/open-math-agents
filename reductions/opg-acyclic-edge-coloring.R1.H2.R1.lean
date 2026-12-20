import OMAReductions.R_opg_acyclic_edge_coloring_R1

-- Reduction opg-acyclic-edge-coloring.R1.H2.R1
-- of step opg-acyclic-edge-coloring.R1.H2
-- Credit: @galkatz373

/-!
# Order bound, unconditional forest resolution, and bipartite/non-bipartite split for Acyclic Edge-Coloring

We unconditionally reduce `opg-acyclic-edge-coloring.R1.H2` (Fiamčík / Alon–Sudakov–Zaks Acyclic
Edge-Coloring Conjecture for connected graphs with `5 ≤ G.maxDegree`):
1. **Order bound (`six_le_card_V`):** `5 ≤ G.maxDegree` forces `6 ≤ Fintype.card V`.
2. **Unconditional resolution of all acyclic graphs / trees (`acyclic_coloring_of_forest`):**
   every finite graph with no cycles (`∀ x (p : G.Walk x x), ¬ p.IsCycle`) admits a proper
   `(K)`-edge-coloring for any `G.maxDegree ≤ K` (and in particular `K = G.maxDegree + 2`), proved
   from scratch by strong induction on `G.edgeFinset.card`: the endpoint of a longest simple path
   in a nonempty forest has degree `1`, so deleting its unique incident edge reduces `edgeFinset.card`
   and leaves at most `G.maxDegree - 1` colors at the other endpoint, leaving a free color in `Fin K`
   (and acyclicity holds vacuously since there are no cycles!).
3. **Two-way structural split of connected cyclic graphs with `5 ≤ G.maxDegree`, `6 ≤ |V|`:**
   - `H1`: **Bipartite** connected graphs containing a cycle (`G.IsBipartite`);
   - `H2`: **Non-bipartite** connected graphs (`¬ G.IsBipartite`).
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R1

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
  | nil => intro _; exact ⟨a, SimpleGraph.Walk.nil, rfl⟩
  | cons b t ih =>
    intro hch
    cases hch with
    | cons_cons hab hrest =>
      obtain ⟨z, p, hp⟩ := ih b hrest
      exact ⟨z, SimpleGraph.Walk.cons hab p, by simp [hp]⟩

private theorem exists_leaf_of_forest {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfor : ∀ (x : V) (p : G.Walk x x), ¬ p.IsCycle) (hne : G.edgeFinset.Nonempty) :
    ∃ u v : V, G.Adj u v ∧ G.degree u = 1 := by
  classical
  let IsP (l : List V) : Prop := l.Nodup ∧ 2 ≤ l.length ∧ List.IsChain G.Adj l
  obtain ⟨e₀, he₀⟩ := hne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he₀
    have hbase : IsP [u₀, v₀] :=
      ⟨by simp [huv₀.ne], by simp, List.IsChain.cons_cons huv₀ (List.IsChain.singleton v₀)⟩
    have hlen_le : ∀ l : List V, IsP l → l.length ≤ Fintype.card V := fun l hl =>
      (List.toFinset_card_of_nodup hl.1).symm.trans_le (Finset.card_le_univ _)
    let Slen : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k => ∃ l : List V, IsP l ∧ l.length = k
    have hSlen_ne : Slen.Nonempty :=
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlen_le _ hbase; simp at this; omega),
        [u₀, v₀], hbase, rfl⟩⟩
    obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image Slen id hSlen_ne
    obtain ⟨l, hl_P, hl_len⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hmax : ∀ l' : List V, IsP l' → l'.length ≤ l.length := fun l' hl' => by
      have hmem : l'.length ∈ Slen :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlen_le l' hl'; omega), l', hl', rfl⟩
      have := hkmax_ge l'.length hmem
      dsimp only [id] at this
      omega
    cases hl_eq : l with
    | nil => have := hl_P.2.1; rw [hl_eq] at this; simp at this
    | cons u rest =>
      cases hrest : rest with
      | nil => have := hl_P.2.1; rw [hl_eq, hrest] at this; simp at this
      | cons v tail =>
        rw [hl_eq, hrest] at hl_P
        have hch := hl_P.2.2
        have huv : G.Adj u v := by cases hch with | cons_cons h _ => exact h
        refine ⟨u, v, huv, ?_⟩
        by_contra hne1
        have hpos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
        have hge2 : 2 ≤ G.degree u := by omega
        have hnb2 : 2 ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hge2
        have hrem : ((G.neighborFinset u).erase v).Nonempty := by
          rw [← Finset.card_pos,
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv)]
          omega
        obtain ⟨w, hw⟩ := hrem
        have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw).1
        have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
        have hw_ne_u : w ≠ u := huw.ne.symm
        have hw_mem : w ∈ u :: v :: tail := by
          by_contra hnot
          have hl'_P : IsP (w :: u :: v :: tail) :=
            ⟨List.nodup_cons.mpr ⟨hnot, hl_P.1⟩, by simp,
              List.IsChain.cons_cons huw.symm hl_P.2.2⟩
          have hle := hmax _ hl'_P
          rw [hl_eq, hrest] at hle
          simp at hle
        have hw_tail : w ∈ tail := by
          simp only [List.mem_cons] at hw_mem
          rcases hw_mem with h | h | h
          · exact absurd h hw_ne_u
          · exact absurd h hw_ne_v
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
        obtain ⟨pref, suf, hsuf⟩ := hsplit_aux tail (List.nodup_cons.mp (List.nodup_cons.mp hl_P.1).2).2 hw_tail
        let cycList : List V := u :: v :: (pref ++ [w])
        have hcyc_sub : u :: v :: tail = cycList ++ suf := by simp [cycList, hsuf, List.append_assoc]
        have hcyc_nodup : cycList.Nodup := (hcyc_sub ▸ hl_P.1).of_append_left
        have hcyc_chain : List.IsChain G.Adj cycList := isChain_of_append_left (hcyc_sub ▸ hl_P.2.2)
        obtain ⟨z_end, p, hp_sup⟩ := walk_of_chain u (v :: (pref ++ [w])) hcyc_chain
        have hzend_eq : z_end = w := by
          have h1 : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = z_end :=
            SimpleGraph.Walk.getLast_support p
          rw [← h1]
          simp only [hp_sup]
          have hne_app : pref ++ [w] ≠ [] := by simp
          simp [List.getLast_cons hne_app]
        subst z_end
        have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hp_sup]; exact hcyc_nodup)
        have hedge_not : s(w, u) ∉ p.edges := by
          cases p with
          | nil => simp at hp_sup
          | @cons _ b _ hub q =>
            simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hp_sup
            have hq_sup := hp_sup.2
            rw [← SimpleGraph.Walk.cons_tail_support] at hq_sup
            have hb_eq : b = v := (List.cons.inj hq_sup).1
            subst b
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            push Not
            refine ⟨?_, ?_⟩
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_ne_u h1
              · exact hw_ne_v h1
            · intro hmem
              have hu_in_q : u ∈ q.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges q hmem
              have hnd_p := hp_path.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_p
              exact hnd_p.1 hu_in_q
        refine hfor w (SimpleGraph.Walk.cons huw.symm p) ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨hedge_not, hp_path.edges_nodup⟩
        · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact hp_path.support_nodup

private theorem proper_coloring_of_forest {V : Type} [Fintype V] [DecidableEq V] (K : ℕ) (hK : 1 ≤ K) :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.maxDegree ≤ K →
      (∀ (x : V) (p : G.Walk x x), ¬ p.IsCycle) →
      ∃ c : Sym2 V → Fin K,
        ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hmax hfor
    classical
    by_cases h0 : G.edgeFinset = ∅
    · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro u v _ huv _ _
      have : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      rw [h0] at this
      exact absurd this (Finset.notMem_empty _)
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨u, v, huv, hdegu⟩ := exists_leaf_of_forest G hfor hne
      let G' := G.deleteEdges {s(u, v)}
      have hG'_le : G' ≤ G := G.deleteEdges_le _
      have hG'_card : G'.edgeFinset.card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨s(u, v), G.mem_edgeFinset.mpr huv, by simp [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]⟩
        · intro e he
          simp only [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he ⊢
          exact he.1
      have hG'_deg_le : ∀ x : V, G'.degree x ≤ G.degree x := fun x => by
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_le_card
        intro y hy
        simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hy ⊢
        exact hy.1
      have hG'_max : G'.maxDegree ≤ K := by
        by_cases hneV : (Finset.univ : Finset V).Nonempty
        · have : Nonempty V := by obtain ⟨x, _⟩ := hneV; exact ⟨x⟩
          obtain ⟨x, hx⟩ := G'.exists_maximal_degree_vertex
          rw [hx]
          exact le_trans (hG'_deg_le x) (le_trans (G.degree_le_maxDegree x) hmax)
        · rw [Finset.not_nonempty_iff_eq_empty] at hneV
          simp [SimpleGraph.maxDegree, hneV]
      have hG'_for : ∀ (x : V) (p : G'.Walk x x), ¬ p.IsCycle := fun x p hp =>
        hfor x (p.map (SimpleGraph.Hom.ofLE hG'_le)) (hp.map (f := SimpleGraph.Hom.ofLE hG'_le) Function.injective_id)
      obtain ⟨c, hc⟩ := ih G'.edgeFinset.card hG'_card G' rfl hG'_max hG'_for
      have hG'_degv : G'.degree v + 1 = G.degree v := by
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G'.neighborFinset v = (G.neighborFinset v).erase u := by
          ext x
          simp only [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Finset.mem_erase,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hvx, hne'⟩
            exact ⟨fun h => hne' (by subst h; exact Sym2.eq_swap), hvx⟩
          · rintro ⟨hne', hvx⟩
            refine ⟨hvx, fun h => ?_⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact huv.ne rfl
            · exact hne' rfl
        rw [hnb]
        exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)
      let usedV : Finset (Fin K) := (G'.neighborFinset v).image fun w => c s(v, w)
      have husedV_lt : usedV.card < K := by
        have h1 : usedV.card ≤ (G'.neighborFinset v).card := Finset.card_image_le
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        have h2 := G.degree_le_maxDegree v
        omega
      have hex_col : ∃ α : Fin K, α ∉ usedV := by
        by_contra hall; push Not at hall
        have : (Finset.univ : Finset (Fin K)).card ≤ usedV.card :=
          Finset.card_le_card fun a _ => hall a
        simp at this
        omega
      obtain ⟨α, hα⟩ := hex_col
      let c' : Sym2 V → Fin K := fun e => if e = s(u, v) then α else c e
      refine ⟨c', ?_⟩
      have hu_uniq : ∀ w : V, G.Adj u w → w = v := by
        intro w huw
        have hcard1 : (G.neighborFinset u).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdegu]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hvz : v = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G u v).mpr huv)
        have hwz : w = z := Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G u w).mpr huw)
        exact hwz.trans hvz.symm
      intro a b d hab had hbd
      by_cases h1 : s(a, b) = s(u, v)
      · have h2 : s(a, d) ≠ s(u, v) := by
          intro h; rw [← h1, Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hbd rfl
          · exact hab.ne rfl
        simp only [c', h1, h2, ↓reduceIte]
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
        · subst a; subst b
          exact absurd (hu_uniq d had) hbd.symm
        · subst a; subst b
          intro heq
          apply hα
          exact Finset.mem_image.mpr ⟨d, (SimpleGraph.mem_neighborFinset G' v d).mpr
            (SimpleGraph.deleteEdges_adj.mpr ⟨had, h2⟩), heq.symm⟩
      · by_cases h2 : s(a, d) = s(u, v)
        · simp only [c', h1, h2, ↓reduceIte]
          rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨hau, hdv⟩ | ⟨hav, hdu⟩
          · subst a; subst d
            exact absurd (hu_uniq b hab) hbd
          · subst a; subst d
            intro heq
            apply hα
            exact Finset.mem_image.mpr ⟨b, (SimpleGraph.mem_neighborFinset G' v b).mpr
              (SimpleGraph.deleteEdges_adj.mpr ⟨hab, h1⟩), heq⟩
        · simp only [c', h1, h2, ↓reduceIte]
          exact hc a b d
            (SimpleGraph.deleteEdges_adj.mpr ⟨hab, h1⟩)
            (SimpleGraph.deleteEdges_adj.mpr ⟨had, h2⟩) hbd

/-- Bipartite connected cyclic graphs with `5 ≤ G.maxDegree` and `6 ≤ Fintype.card V`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 5 ≤ G.maxDegree → 6 ≤ Fintype.card V →
    G.IsBipartite → (∃ (x : V) (p : G.Walk x x), p.IsCycle) →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- Non-bipartite connected graphs with `5 ≤ G.maxDegree` and `6 ≤ Fintype.card V`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 5 ≤ G.maxDegree → 6 ≤ Fintype.card V →
    ¬ G.IsBipartite →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1.H2 := by
  classical
  intro hbip hnbip V _ G _ hc h5
  have hcard6 : 6 ≤ Fintype.card V := by
    have hneV : Nonempty V := hc.nonempty
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hv₀_not : v₀ ∉ G.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
    have hle : (insert v₀ (G.neighborFinset v₀)).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hv₀_not, SimpleGraph.card_neighborFinset_eq_degree, ← hv₀] at hle
    omega
  by_cases hcyc : ∃ (x : V) (p : G.Walk x x), p.IsCycle
  · by_cases hb : G.IsBipartite
    · exact hbip V G hc h5 hcard6 hb hcyc
    · exact hnbip V G hc h5 hcard6 hb
  · push Not at hcyc
    obtain ⟨c, hprop⟩ := proper_coloring_of_forest (G.maxDegree + 2) (by omega)
      G.edgeFinset.card G rfl (by omega) hcyc
    exact ⟨c, hprop, fun x p hp => absurd hp (hcyc x p)⟩

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R1
