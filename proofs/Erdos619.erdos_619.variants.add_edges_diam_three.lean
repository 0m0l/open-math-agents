import FormalConjectures.ErdosProblems.«619»

/-! Extend to a maximal triangle-free graph. Adding a missing edge would make a
triangle, so its endpoints already have a common neighbor. -/

open SimpleGraph

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.add_edges_diam_three := by
  classical
  intro V _ G _ hG
  obtain ⟨H, hGH, hH⟩ := Finite.exists_le_maximal (p := fun K => CliqueFree K 3) hG
  refine ⟨H, hGH, hH.1, ediam_le_iff.2 fun u v => ?_⟩
  by_contra! hd
  obtain ⟨hne, hn, empty⟩ := two_lt_edist_iff.mp (lt_trans (by decide : (2 : ℕ∞) < 3) hd)
  obtain ⟨s, hu, hv, cu, cv⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) hH hne hn
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (by simpa [Finset.card_insert_of_notMem hu] using cu.2)
  have cliqueU := cu.1
  have cliqueV := cv.1
  simp_all [Set.ext_iff, mem_commonNeighbors]
