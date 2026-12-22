import OMAReductions.R_mo_514260_R1

-- Credit: @qwe75983

/-!
A vertex-deleted card loses exactly the degree of its missing vertex.
Summing the resulting equalities and using the handshaking lemma recovers
the edge count of the original graph, and hence every missing degree.
-/

theorem OMA.solution : OMA.R_mo_514260_R1.H1 := by
  intro V W _ _ _ _ G H _ _ f hn cards
  have balance (v : V) :
      G.edgeFinset.card + H.degree (f v) = H.edgeFinset.card + G.degree v := by
    obtain ⟨e⟩ := cards v
    have h : (G.induce {v}ᶜ).edgeFinset.card = (H.induce {f v}ᶜ).edgeFinset.card :=
      e.card_edgeFinset_eq
    rw [G.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_induce_compl_singleton,
      G.card_edgeFinset_deleteIncidenceSet, H.card_edgeFinset_deleteIncidenceSet] at h
    have hg := G.degree_le_card_edgeFinset v
    have hh := H.degree_le_card_edgeFinset (f v)
    omega
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => balance v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, f.sum_comp (fun w => H.degree w),
    G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul] at total
  have edges : G.edgeFinset.card = H.edgeFinset.card := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card V - 2 by omega)
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  intro v
  have := balance v
  omega
