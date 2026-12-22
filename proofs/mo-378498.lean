import OMAStatements.S_mo_378498

open AlgebraicGeometry OMA.S_mo_378498 in
theorem OMA.solution : type_of% @OMA.S_mo_378498.main := by
  classical
  intro k _ _ X _ f D _ _ _ L hbpf hsi hdim
  letI : Module k Γ(L.sheaf, ⊤) := Module.compHom _ (constants f)
  obtain ⟨s, t, p, -, -, -, hspan, hout⟩ := hsi
  obtain ⟨u, -, hu⟩ := hbpf p
  refine ⟨Submodule.span k {s, t, u}, ?_, ?_⟩
  · refine lt_of_le_of_ne le_top ?_
    intro hW
    have h1 : Module.finrank k (Submodule.span k ({s, t, u} : Set Γ(L.sheaf, ⊤))) ≤ 3 := by
      have := finrank_span_le_card (R := k) ({s, t, u} : Set Γ(L.sheaf, ⊤))
      refine this.trans ?_
      simpa using Finset.card_le_three (a := s) (b := t) (c := u)
    rw [hW, finrank_top] at h1
    omega
  · intro x
    by_cases hx : x = p
    · subst hx
      exact ⟨u, Submodule.subset_span (by simp), hu⟩
    · rcases hout x hx with h | h
      · exact ⟨s, Submodule.subset_span (by simp), h⟩
      · exact ⟨t, Submodule.subset_span (by simp), h⟩
