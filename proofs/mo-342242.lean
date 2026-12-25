import OMAStatements.S_mo_342242

/-!
Source: https://mathoverflow.net/questions/342242
Credit: @Kay0k1

Necessary fixed locus obstruction for a proposed equivariant spine. For any family of symmetries, a continuous equivariant retraction identifies the fixed locus on the spine with a continuous image of the ambient fixed locus, preserving preconnectedness. No spine existence claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342242.main := by
  intro X I _ g r hc hi he F
  have h : r '' F = F ∩ Set.range r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨fun i => (he i y).symm.trans (congrArg r (hy i)), y, rfl⟩
    · rintro ⟨hx,y,rfl⟩
      exact ⟨r y,hx,hi y⟩
  refine ⟨h, ?_⟩
  intro hp
  rw [← h]
  exact hp.image r hc.continuousOn
