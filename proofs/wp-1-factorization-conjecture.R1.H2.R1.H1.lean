import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1

/-
Released under the Apache License 2.0.
Uses the merged reduction by galkatz373 and Mathlib Hall and matching APIs.
-/

open SimpleGraph

namespace OMA.BipartiteMatching

theorem regular_hall_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    (s : Finset V) : s.card ≤ (s.biUnion (fun v => G.neighborFinset v)).card := by
  classical
  have hcount : s.card * k ≤ (s.biUnion (fun v => G.neighborFinset v)).card * k := by
    apply Finset.card_mul_le_card_mul G.Adj
    · intro a ha
      have heq : (s.biUnion (fun v => G.neighborFinset v)).bipartiteAbove G.Adj a =
          G.neighborFinset a := by
        ext b
        simp only [Finset.mem_bipartiteAbove, SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h => h.2
        · intro hab
          exact ⟨Finset.mem_biUnion.mpr ⟨a, ha, G.mem_neighborFinset a b |>.mpr hab⟩,
            hab⟩
      rw [heq, G.card_neighborFinset_eq_degree, hreg a]
    · intro b hb
      have hsub : s.bipartiteBelow G.Adj b ⊆ G.neighborFinset b := by
        intro a ha
        exact G.mem_neighborFinset b a |>.mpr
          ((Finset.mem_bipartiteBelow G.Adj).mp ha).2.symm
      calc
        (s.bipartiteBelow G.Adj b).card ≤ (G.neighborFinset b).card :=
          Finset.card_le_card hsub
        _ = k := by rw [G.card_neighborFinset_eq_degree, hreg b]
  exact le_of_mul_le_mul_right hcount hk

theorem regular_hall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    (s : Set V) : s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  have hh := regular_hall_finset G hk hreg s.toFinset
  have heq : ((s.toFinset.biUnion (fun v => G.neighborFinset v) : Finset V) : Set V) =
      ⋃ x ∈ s, G.neighborSet x := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.mem_toFinset,
      SimpleGraph.mem_neighborFinset, Set.mem_iUnion, SimpleGraph.mem_neighborSet,
      exists_prop]
  rw [← heq, Set.ncard_coe_finset]
  simpa only [Set.ncard_eq_toFinset_card'] using hh

theorem exists_perfectMatching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    (hb : G.Colorable 2) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨s, t, hst⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hb
  exact SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hst
    (regular_hall G hk hreg)

end OMA.BipartiteMatching

namespace OMA.BipartiteColoring

private theorem matching_edge_eq {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (hm : M.IsMatching) {e f : Sym2 V}
    (he : e ∈ M.spanningCoe.edgeSet) (hf : f ∈ M.spanningCoe.edgeSet)
    (h : ∃ v, v ∈ e ∧ v ∈ f) : e = f := by
  obtain ⟨v, hv, hw⟩ := h
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hw
  change M.Adj v a at he
  change M.Adj v b at hf
  rw [hm.eq_of_adj_left he hf]

private theorem remove_matching_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree (k + 1))
    (M : G.Subgraph) [DecidableRel M.spanningCoe.Adj] (hm : M.IsPerfectMatching) :
    (G \ M.spanningCoe).IsRegularOfDegree k := by
  classical
  intro v
  have hM : M.spanningCoe.degree v = 1 := by
    rw [Subgraph.degree_spanningCoe]
    exact (Subgraph.isPerfectMatching_iff_forall_degree.mp hm) v
  have hsub : M.spanningCoe.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    exact G.mem_neighborFinset v w |>.mpr
      (M.adj_sub (M.spanningCoe.mem_neighborFinset v w |>.mp hw))
  rw [← card_neighborFinset_eq_degree, neighborFinset_sdiff,
    Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hreg v, hM]
  omega

private theorem add_matching_coloring {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (M : G.Subgraph) (hm : M.IsMatching)
    (C : (G \ M.spanningCoe).lineGraph.Coloring (Fin k)) :
    Nonempty (G.lineGraph.Coloring (Fin (k + 1))) := by
  classical
  let R := G \ M.spanningCoe
  let c : G.edgeSet → Fin (k + 1) := fun e =>
    if h : e.1 ∈ M.spanningCoe.edgeSet then
      ⟨k, by omega⟩
    else
      (C ⟨e.1, by rw [edgeSet_sdiff]; exact ⟨e.2, h⟩⟩).castSucc
  refine ⟨Coloring.mk c ?_⟩
  intro e f hadj
  obtain ⟨hne, hint⟩ := lineGraph_adj_iff_exists.mp hadj
  by_cases he : e.1 ∈ M.spanningCoe.edgeSet
  · by_cases hf : f.1 ∈ M.spanningCoe.edgeSet
    · exact False.elim (hne (Subtype.ext (matching_edge_eq M hm he hf hint)))
    · intro h
      have hh := congrArg Fin.val h
      simp only [c, he, hf, dite_true, dite_false, Fin.val_castSucc] at hh
      have hb := (C ⟨f.1, by rw [edgeSet_sdiff]; exact ⟨f.2, hf⟩⟩).isLt
      omega
  · by_cases hf : f.1 ∈ M.spanningCoe.edgeSet
    · intro h
      have hh := congrArg Fin.val h
      simp only [c, he, hf, dite_true, dite_false, Fin.val_castSucc] at hh
      have hb := (C ⟨e.1, by rw [edgeSet_sdiff]; exact ⟨e.2, he⟩⟩).isLt
      omega
    · let er : R.edgeSet :=
        ⟨e.1, by rw [edgeSet_sdiff]; exact ⟨e.2, he⟩⟩
      let fr : R.edgeSet :=
        ⟨f.1, by rw [edgeSet_sdiff]; exact ⟨f.2, hf⟩⟩
      have hrel : R.lineGraph.Adj er fr := by
        apply lineGraph_adj_iff_exists.mpr
        refine ⟨?_, hint⟩
        intro h
        have hv : er.val = fr.val :=
          congrArg (fun x : R.edgeSet => x.val) h
        exact hne (Subtype.ext hv)
      intro h
      apply C.valid hrel
      apply Fin.ext
      have hh := congrArg Fin.val h
      simpa only [c, he, hf, dite_false, Fin.val_castSucc] using hh

end OMA.BipartiteColoring

namespace OMA.BipartiteColoring

private theorem regular_bipartite_coloring {V : Type*} [Fintype V] (k : ℕ) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Colorable 2 →
      Nonempty (G.lineGraph.Coloring (Fin k)) := by
  classical
  induction k with
  | zero =>
      intro G _ hreg _
      letI : IsEmpty G.edgeSet := ⟨by
        rintro ⟨⟨u, v⟩, he⟩
        have hpos : 0 < G.degree u :=
          (G.mem_edgeSet.mp he).degree_pos_left
        rw [hreg u] at hpos
        omega⟩
      exact ⟨Coloring.ofIsEmpty⟩
  | succ k ih =>
      intro G _ hreg hb
      obtain ⟨M, hm⟩ := OMA.BipartiteMatching.exists_perfectMatching
        G (Nat.succ_pos k) hreg hb
      have hregR := remove_matching_regular G hreg M hm
      have hbR : (G \ M.spanningCoe).Colorable 2 :=
        hb.mono_left sdiff_le
      obtain ⟨C⟩ := ih (G \ M.spanningCoe) hregR hbR
      exact add_matching_coloring M hm.1 C

end OMA.BipartiteColoring

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ _ _ G _ hreg _ hb
  exact OMA.BipartiteColoring.regular_bipartite_coloring k G hreg hb
