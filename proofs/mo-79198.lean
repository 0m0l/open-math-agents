import OMAStatements.S_mo_79198
import Mathlib

open SimpleGraph OMA.S_mo_79198

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  unfold minStretch
  apply le_csInf
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hTG, hT, rfl⟩
  · rintro s ⟨T, hTG, hT, rfl⟩
    letI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    letI : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
    have hTcard := hT.card_edgeFinset
    have hd1 : ∀ e ∈ G.edgeFinset, e ∈ T.edgeSet → edgeDistance T e = 1 := by
      intro e _ he
      induction e using Sym2.ind with
      | h u v =>
        simp only [edgeDistance, Sym2.lift_mk]
        exact dist_eq_one_iff_adj.mpr he
    have hdg : ∀ e ∈ G.edgeFinset, e ∉ T.edgeSet → G.girth - 1 ≤ edgeDistance T e := by
      intro e heE he
      induction e using Sym2.ind with
      | h u v =>
        have hGuv : G.Adj u v := by simpa using heE
        have hTuv : ¬ T.Adj u v := he
        obtain ⟨p, hp, hpl⟩ := (hT.connected.preconnected v u).exists_path_of_dist
        have hcyc : (Walk.cons hGuv (p.mapLe hTG)).IsCycle := by
          rw [Walk.cons_isCycle_iff]
          refine ⟨hp.mapLe hTG, ?_⟩
          rw [Walk.edges_mapLe_eq_edges]
          intro hmem
          exact hTuv (p.adj_of_mem_edges hmem)
        have := G.girth_le_length hcyc
        simp only [Walk.length_cons, Walk.length_mapLe, hpl] at this
        simp only [edgeDistance, Sym2.lift_mk]
        rw [SimpleGraph.dist_comm]
        omega
    rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (· ∈ T.edgeSet)]
    have hA : G.edgeFinset.filter (· ∈ T.edgeSet) = T.edgeFinset := by
      ext e
      simp only [Finset.mem_filter, mem_edgeFinset]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨edgeSet_mono hTG h, h⟩
    have hsumA : ∑ e ∈ G.edgeFinset.filter (· ∈ T.edgeSet), edgeDistance T e =
        (G.edgeFinset.filter (· ∈ T.edgeSet)).card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro e he
      exact hd1 e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    have hsumB : (G.edgeFinset.filter (· ∉ T.edgeSet)).card * (G.girth - 1) ≤
        ∑ e ∈ G.edgeFinset.filter (· ∉ T.edgeSet), edgeDistance T e := by
      rw [← smul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro e he
      exact hdg e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    have hcards := Finset.card_filter_add_card_filter_not
      (s := G.edgeFinset) (fun e => e ∈ T.edgeSet)
    have hNat : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, edgeFinset_card]
    have hAc : (G.edgeFinset.filter (· ∈ T.edgeSet)).card = T.edgeFinset.card := by rw [hA]
    rw [hAc] at hsumA hcards
    rw [hsumA, hNat]
    have : G.edgeFinset.card - (Fintype.card V - 1) =
        (G.edgeFinset.filter (· ∉ T.edgeSet)).card := by omega
    rw [this]
    have h2 : Fintype.card V - 1 = T.edgeFinset.card := by omega
    rw [h2, mul_comm]
    omega
