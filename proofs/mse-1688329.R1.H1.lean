import OMAReductions.R_mse_1688329_R1

open OMA.S_mse_1688329

/-- In the four-vertex walk, the tail is a path precisely because its
vertices are distinct. The edges already distinguish consecutive vertices. -/
private theorem fourCycle {V : Type} {G : SimpleGraph V} {u x w y : V}
    (a : G.Adj u x) (b : G.Adj x w) (c : G.Adj w y) (d : G.Adj y u)
    (huw : u ≠ w) (hxy : x ≠ y) : HasPowerOfTwoCycle G := by
  refine ⟨u, .cons a (.cons b (.cons c (.cons d .nil))), 2, ?_, rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 4; decide⟩
  rw [SimpleGraph.Walk.isPath_def]
  change ([x, w, y, u] : List V).Nodup
  simp [b.ne, hxy, a.ne.symm, c.ne, huw.symm, d.ne]

/-- Following Ciphore's common-neighbor argument, count both neighborhoods
inside the complement of the two nonadjacent endpoints. -/
theorem OMA.solution : OMA.R_mse_1688329_R1.H1 := by
  intro V _ _ _ G _ hdeg hdense
  classical
  by_cases hex : ∃ u w : V, u ≠ w ∧ ¬ G.Adj u w
  · obtain ⟨u, w, huw, hna⟩ := hex
    have hrev : ¬ G.Adj w u := fun h => hna h.symm
    have hsub : G.neighborFinset u ∪ G.neighborFinset w ⊆ ({u, w} : Finset V)ᶜ := by
      intro z hz
      simp only [Finset.mem_union, G.mem_neighborFinset] at hz
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> simp_all
    have bound := Finset.card_le_card hsub
    rw [Finset.card_compl, Finset.card_pair huw] at bound
    have count := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset w)
    simp only [G.card_neighborFinset_eq_degree] at count
    have two : 1 < (G.neighborFinset u ∩ G.neighborFinset w).card := by
      have := hdense u
      have := hdense w
      have := hdeg u
      have := G.degree_lt_card_verts u
      omega
    obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp two
    simp only [Finset.mem_inter, G.mem_neighborFinset] at hx hy
    exact fourCycle hx.1 hx.2.symm hy.2 hy.1.symm huw hxy
  · push Not at hex
    obtain ⟨u⟩ := ‹Nonempty V›
    have three : 2 < (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg u
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp three
    simp only [G.mem_neighborFinset] at hx hy hz
    exact fourCycle hx (hex _ _ hxy) (hex _ _ hyz) hz.symm hy.ne hxz
