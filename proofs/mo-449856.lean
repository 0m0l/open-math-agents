import OMAStatements.S_mo_449856

/-!
Source: https://mathoverflow.net/questions/449856
Credit: @Kay0k1

Strict transport case on wrapped Floer morphism complexes: mutually inverse chain maps modulo chain homotopies reflect and preserve boundaries on cycles and give surjectivity modulo boundaries. These are the cohomological full-faithfulness conditions; no geometric construction or essential surjectivity is claimed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449856.main := by
  intro A B _ _ d δ f g h k hf hg ha hb
  constructor
  · intro x hx
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨g y - h x, ?_⟩
      have e := ha x
      rw [hx, map_zero, add_zero] at e
      rw [map_sub, ← hg, hy, ← e, sub_sub_cancel]
    · rintro ⟨z,rfl⟩
      exact ⟨f z, (hf z).symm⟩
  · intro y hy
    refine ⟨g y, by rw [← hg, hy, map_zero], k y, ?_⟩
    rw [hb, hy, map_zero, add_zero]
