import OMAStatements.S_mo_187535

open OMA.S_mo_187535

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun X ρ σ τ => ⟨?_, ?_⟩, ?_⟩
  · rintro a b ⟨c, hac, hc⟩ d
    rcases hc d with h | h
    · exact Or.inl ⟨c, hac, h⟩
    · exact Or.inr h
  · rintro a b ⟨c, hc, hcb⟩ d
    rcases hc d with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, h, hcb⟩
  · refine ⟨fun a c => a = false ∧ c = false, fun _ _ => False, fun _ _ => True, ?_⟩
    intro h
    have h1 := h false false ⟨false, ⟨rfl, rfl⟩, fun d => Or.inr trivial⟩ true
    rcases h1 with ⟨c, ⟨_, _⟩, hc⟩ | ⟨c, ⟨hc, _⟩, _⟩
    · exact hc
    · exact Bool.noConfusion hc
