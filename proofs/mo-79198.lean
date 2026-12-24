import OMAStatements.S_mo_79198
/- References:
fubau, Minimum sum of distances of G for spanning tree of G, 2011, https://mathoverflow.net/questions/79198
-/

open SimpleGraph OMA.S_mo_79198

namespace OMA.StretchBound

lemma offTree {V : Type*} {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (hG : G.Adj u v) (hn : ¬ T.Adj u v) : G.girth - 1 ≤ T.dist u v := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  let q := p.mapLe hTG
  have havoid : s(v, u) ∉ q.edges := by
    rw [Walk.edges_mapLe_eq_edges]
    intro h
    exact hn (show T.Adj v u from p.edges_subset_edgeSet h).symm
  have hc := (q.cons_isCycle_iff hG.symm).mpr ⟨(p.isPath_of_length_eq_dist hp).mapLe _, havoid⟩
  have hlen := girth_le_length hc
  simp only [Walk.length_cons, q, Walk.length_mapLe, hp] at hlen
  omega

end OMA.StretchBound

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  classical
  intro V _ G hG
  let := Fintype.ofFinite G.edgeSet
  unfold minStretch
  apply le_csInf
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hTG, hT, rfl⟩
  rintro s ⟨T, hTG, hT, rfl⟩
  let := Fintype.ofFinite T.edgeSet
  have hsub := edgeFinset_mono hTG
  have htcard : Fintype.card V - 1 = T.edgeFinset.card := by
    have := hT.card_edgeFinset
    omega
  have hone : ∀ e ∈ T.edgeFinset, edgeDistance T e = 1 := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      exact dist_eq_one_iff_adj.mpr (mem_edgeFinset.mp he)
  have hoff : ∀ e ∈ G.edgeFinset \ T.edgeFinset, G.girth - 1 ≤ edgeDistance T e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      obtain ⟨hg, ht⟩ := Finset.mem_sdiff.mp he
      exact StretchBound.offTree hTG hT (mem_edgeFinset.mp hg) (fun h => ht (mem_edgeFinset.mpr h))
  have hsum := Finset.sum_le_sum hoff
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub] at hsum
  rw [← Finset.sum_sdiff hsub, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul,
    mul_one, htcard, Nat.card_eq_fintype_card, ← edgeFinset_card]
  simpa [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_right hsum T.edgeFinset.card
