import OMAStatements.S_mo_41809

open OMA.S_mo_41809 Set

theorem OMA.solution : type_of% @OMA.S_mo_41809.main := by
  intro X S _ _ _ fbar hp Z hZ ho
  have h1 : Z = ∅ ∨ fbar '' Z = univ := by
    have hcl : IsClosed (fbar '' Z) := hp.isClosedMap Z hZ
    have hop : IsOpen (fbar '' Z) := by
      rw [← Set.range_domRestrict]; exact ho.isOpen_range
    rcases isClopen_iff.mp ⟨hcl, hop⟩ with h | h
    · exact Or.inl (image_eq_empty.mp h)
    · exact Or.inr h
  refine ⟨h1, ?_⟩
  intro _ hnp s₀ hc hd
  rw [hc.isClosed.closure_eq] at hd
  have hs : s₀ ∉ fbar '' Z := by
    rintro ⟨x, hx, rfl⟩
    exact (hd (show x ∈ fbar ⁻¹' {fbar x} from rfl)).1 hx
  rcases h1 with h | h
  · subst h
    exact hnp (hp.restrict (by simp))
  · exact hs (h ▸ mem_univ _)
