import OMAStatements.S_mse_3117996
import Mathlib.Order.ConditionallyCompleteLattice.Finset

open OMA.S_mse_3117996

theorem OMA.solution : type_of% @OMA.S_mse_3117996.main := by
  classical
  intro V _ _ G w
  have mwn {H : SimpleGraph V} {M : H.Subgraph} (hM : M.IsPerfectMatching) : (w '' M.edgeSet).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨u, hvu, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
    exact ⟨w s(v, u), s(v, u), SimpleGraph.Subgraph.mem_edgeSet.mpr hvu, rfl⟩
  have hBudget (budget : ℝ) :
      (∃ M : G.Subgraph, M.IsPerfectMatching ∧ weightSpread M w ≤ budget) ↔
        ∃ lo ∈ G.edgeSet, ∃ hi ∈ G.edgeSet,
          w lo ≤ w hi ∧ w hi - w lo ≤ budget ∧ hasPerfectMatching (intervalGraph G w (w lo) (w hi)) := by
    constructor
    · rintro ⟨M, hM, hsp⟩
      have hF : (w '' M.edgeSet).Finite := (Set.toFinite M.edgeSet).image w
      have hN := mwn hM
      obtain ⟨lo, hlo, hLo⟩ := hN.csInf_mem hF
      obtain ⟨hi, hhi, hHi⟩ := hN.csSup_mem hF
      have hL e (he : e ∈ M.edgeSet) : w lo ≤ w e := hLo ▸ csInf_le hF.bddBelow ⟨e, he, rfl⟩
      have hU e (he : e ∈ M.edgeSet) : w e ≤ w hi := hHi ▸ le_csSup hF.bddAbove ⟨e, he, rfl⟩
      have hSub : M.spanningCoe ≤ intervalGraph G w (w lo) (w hi) :=
        SimpleGraph.le_iff_adj.mpr fun _ _ h => let he := SimpleGraph.Subgraph.mem_edgeSet.mpr h; ⟨M.spanningCoe_le h, hL _ he, hU _ he⟩
      refine ⟨lo, M.edgeSet_subset hlo, hi, M.edgeSet_subset hhi, hL hi hhi, ?_,
        (intervalGraph G w (w lo) (w hi)).toSubgraph M.spanningCoe hSub, (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hSub).mpr hM⟩
      rw [weightSpread, ← hLo, ← hHi] at hsp; exact hsp
    · rintro ⟨lo, _, hi, _, _, hW, N, hN⟩
      have hSub : N.spanningCoe ≤ G := N.spanningCoe_le.trans <| SimpleGraph.le_iff_adj.mpr fun _ _ h => h.1
      have hB (e : Sym2 V) (he : e ∈ N.edgeSet) : w lo ≤ w e ∧ w e ≤ w hi := by
        induction e using Sym2.ind with
        | h v u => exact (N.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he)).2
      have hNon := mwn hN
      refine ⟨G.toSubgraph N.spanningCoe hSub, (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hSub).mpr hN, ?_⟩
      rw [weightSpread]; change sSup (w '' N.spanningCoe.edgeSet) - sInf (w '' N.spanningCoe.edgeSet) ≤ budget
      rw [N.edgeSet_spanningCoe]
      exact (sub_le_sub (csSup_le hNon fun _ ⟨e, he, hr⟩ => hr ▸ (hB e he).2)
        (le_csInf hNon fun _ ⟨e, he, hr⟩ => hr ▸ (hB e he).1)).trans hW
  refine ⟨hBudget, ?_, fun ⟨N, hN⟩ => ?_⟩
  · rw [candidatePairs, Finset.card_product, ← Set.ncard_eq_toFinset_card', pow_two]
  · have hF : (matchingSpreads G w).Finite := (Set.toFinite {M : G.Subgraph | M.IsPerfectMatching}).image _
    have hNe : (matchingSpreads G w).Nonempty := ⟨weightSpread N w, N, hN, rfl⟩
    obtain ⟨M, hM, hMd⟩ := hNe.csInf_mem hF
    have hL : IsLeast (matchingSpreads G w) (sInf (matchingSpreads G w)) :=
      ⟨⟨M, hM, hMd⟩, fun _ hu => csInf_le hF.bddBelow hu⟩
    have hF2 : (w '' M.edgeSet).Finite := (Set.toFinite M.edgeSet).image w
    have hN2 := mwn hM
    obtain ⟨lo, hlo, hLo⟩ := hN2.csInf_mem hF2
    obtain ⟨hi, hhi, hHi⟩ := hN2.csSup_mem hF2
    have hL2 e (he : e ∈ M.edgeSet) : w lo ≤ w e := hLo ▸ csInf_le hF2.bddBelow ⟨e, he, rfl⟩
    have hU2 e (he : e ∈ M.edgeSet) : w e ≤ w hi := hHi ▸ le_csSup hF2.bddAbove ⟨e, he, rfl⟩
    have hSub : M.spanningCoe ≤ intervalGraph G w (w lo) (w hi) :=
      SimpleGraph.le_iff_adj.mpr fun _ _ h => let he := SimpleGraph.Subgraph.mem_edgeSet.mpr h; ⟨M.spanningCoe_le h, hL2 _ he, hU2 _ he⟩
    refine ⟨_, hL, ⟨⟨lo, M.edgeSet_subset hlo, hi, M.edgeSet_subset hhi, hL2 hi hhi,
      by rw [weightSpread, ← hLo, ← hHi] at hMd; exact hMd, _, (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hSub).mpr hM⟩,
      fun u ⟨lo', hlo', hi', hhi', hO', hW', hM'⟩ => ?_⟩⟩
    obtain ⟨K, hK, hKu⟩ := (hBudget u).mpr ⟨lo', hlo', hi', hhi', hO', hW'.le, hM'⟩
    exact (hL.2 ⟨K, hK, rfl⟩).trans hKu
