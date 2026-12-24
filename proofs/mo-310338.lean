import OMAStatements.S_mo_310338

open OMA.S_mo_310338

theorem OMA.solution : type_of% @OMA.S_mo_310338.main := by
  intro V _ _ G _
  have hmem : ∀ u v : V, (u, v) ∈ directedEdges G ↔ G.Adj u v := by
    intro u v
    simp [directedEdges]
  have hsum : (directedEdges G).card = ∑ v : V, G.degree v := by
    have hbij : (directedEdges G).card =
        (Finset.univ.sigma (fun v : V => G.neighborFinset v)).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, (G.mem_neighborFinset p.1 p.2).mpr ((hmem p.1 p.2).mp hp)⟩
      · intro p₁ _ p₂ _ h
        cases p₁
        cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro s hs
        rw [Finset.mem_sigma] at hs
        refine ⟨(s.1, s.2), (hmem s.1 s.2).mpr ((G.mem_neighborFinset s.1 s.2).mp hs.2), ?_⟩
        cases s
        rfl
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    exact G.card_neighborFinset_eq_degree v
  refine ⟨?_, ?_, ?_, hsum, ?_⟩
  · intro u v
    rw [hmem, hmem]
    exact G.adj_comm u v
  · intro v hv
    exact G.loopless.irrefl v ((hmem v v).mp hv)
  · intro v
    constructor
    · have hEq : Finset.univ.filter (fun w : V => (v, w) ∈ directedEdges G) =
          G.neighborFinset v := by
        ext w
        simp [hmem, G.mem_neighborFinset]
      rw [hEq, G.card_neighborFinset_eq_degree]
    · have hEq : Finset.univ.filter (fun u : V => (u, v) ∈ directedEdges G) =
          G.neighborFinset v := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, G.mem_neighborFinset]
        exact G.adj_comm u v
      rw [hEq, G.card_neighborFinset_eq_degree]
  · rw [hsum]
    exact G.sum_degrees_eq_twice_card_edges
