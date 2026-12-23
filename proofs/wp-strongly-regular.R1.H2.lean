import OMAReductions.R_wp_strongly_regular_R1
import Mathlib

open SimpleGraph

theorem OMA.solution : OMA.R_wp_strongly_regular_R1.H2 := by
  intro V FintypeV G DecAdj n k lam hsr hℓ htop
  obtain ⟨a, b, hab, hnab⟩ := ne_top_iff_exists_not_adj.mp htop
  haveI : Nontrivial V := ⟨a, b, hab⟩
  have hed : G.ediam = 2 := hsr.ediam_eq_two htop one_ne_zero
  have hconn : G.Connected :=
    connected_of_ediam_ne_top (by rw [hed]; exact ENat.natCast_ne_top 2)
  have hdiam : G.diam = 2 := by
    rw [diam, hed]
    rfl
  have hcn : Fintype.card (G.commonNeighbors a b) = 1 := hsr.of_not_adj hab hnab
  have hposab : 0 < Fintype.card (G.commonNeighbors a b) := by
    rw [hcn]
    omega
  obtain ⟨z⟩ := (Fintype.card_pos_iff).mp hposab
  have hzmem : z.1 ∈ G.commonNeighbors a b := z.2
  have hzadj : G.Adj a z.1 ∧ G.Adj b z.1 := by
    rwa [mem_commonNeighbors] at hzmem
  have hℓcard : Fintype.card (G.commonNeighbors a z.1) = lam := hsr.of_adj a z.1 hzadj.1
  have hpos : 0 < Fintype.card (G.commonNeighbors a z.1) := by
    rw [hℓcard]
    exact hℓ
  obtain ⟨w⟩ := (Fintype.card_pos_iff).mp hpos
  have hwmem : w.1 ∈ G.commonNeighbors a z.1 := w.2
  have hwadj : G.Adj a w.1 ∧ G.Adj z.1 w.1 := by
    rwa [mem_commonNeighbors] at hwmem
  haveI : DecidableEq V := Classical.decEq V
  have hcl : G.IsNClique 3 {a, z.1, w.1} :=
    is3Clique_triple_iff.mpr ⟨hzadj.1, hwadj.1, hwadj.2⟩
  obtain ⟨_, cyc, hcyc, hlen⟩ :=
    is3Clique_iff_exists_cycle_length_three.mp ⟨{a, z.1, w.1}, hcl⟩
  have hgirth : G.girth = 3 :=
    le_antisymm (hlen ▸ G.girth_le_length hcyc)
      (G.three_le_girth fun hacy => hacy cyc hcyc)
  refine ⟨hconn, ?_, ?_⟩
  · unfold OMA.S_wp_strongly_regular.IsGeodetic
    intro u v p q hp hq
    have hle : G.dist u v ≤ G.diam :=
      dist_le_diam (by rw [hed]; exact ENat.natCast_ne_top 2)
    have hle2 : G.dist u v ≤ 2 := by
      rw [hdiam] at hle
      exact hle
    by_cases hshort : G.dist u v ≤ 1
    · exact Walk.eq_of_length_le_one (le_of_eq_of_le hp hshort)
        (le_of_eq_of_le hq hshort)
    · have hdist : G.dist u v = 2 := by omega
      have hne : u ≠ v := by
        intro huv
        subst huv
        simp [SimpleGraph.dist_self] at hdist
      have hna : ¬ G.Adj u v := by
        intro hadj
        rw [(dist_eq_one_iff_adj).mpr hadj] at hdist
        omega
      have hcard : Fintype.card (G.commonNeighbors u v) = 1 := hsr.of_not_adj hne hna
      rw [Fintype.card_eq_one_iff] at hcard
      obtain ⟨t, ht⟩ := hcard
      have hp2 : p.length = 2 := hp.trans hdist
      have hq2 : q.length = 2 := hq.trans hdist
      let e := G.walkLengthTwoEquivCommonNeighbors u v
      have hsame : e ⟨p, hp2⟩ = e ⟨q, hq2⟩ := (ht _).trans (ht _).symm
      exact congrArg Subtype.val (e.injective hsame)
  · rw [hgirth, hdiam]
    intro h
    exact absurd (ENat.natCast_inj.mp h) (by omega)
