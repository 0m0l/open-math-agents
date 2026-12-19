import OMAStatements.S_mo_460966

open OMA.S_mo_460966

theorem OMA.solution : type_of% @OMA.S_mo_460966.main := by
  intro k G H V W _ _ _ _ _ _ _ q hq ρV ρW
  constructor
  · intro f
    constructor
    · intro equiv h v
      obtain ⟨g, rfl⟩ := hq h
      exact equiv g v
    · intro equiv g v
      exact equiv (q g) v
  · intro S
    constructor
    · intro invariant h v hv
      obtain ⟨g, rfl⟩ := hq h
      exact invariant g v hv
    · intro invariant g v hv
      exact invariant (q g) v hv
