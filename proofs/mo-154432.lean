import OMAStatements.S_mo_154432

/-- Colour each interaction by a row covering it; conversely merge the pairwise compatible interactions of a colour class into one row. -/
theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    choose f hf using hA
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    rintro p q ⟨j, hp, hq, hne⟩ heq
    apply hne
    have h1 := hf p ⟨j, hp⟩
    have h2 := hf q ⟨j, hq⟩
    rw [← h1, ← h2, heq]
  · rintro ⟨C⟩
    classical
    refine ⟨fun i j => if h : ∃ p : OMA.S_mo_154432.Interaction k v t, C p = i ∧ j ∈ p.cols then
      h.choose.symbol ⟨j, h.choose_spec.2⟩ else ⟨0, hv⟩, ?_⟩
    intro p
    refine ⟨C p, fun j => ?_⟩
    have h : ∃ p' : OMA.S_mo_154432.Interaction k v t, C p' = C p ∧ (j : Fin k) ∈ p'.cols :=
      ⟨p, rfl, j.2⟩
    simp only [dif_pos h]
    by_contra hne
    exact C.valid ⟨j, h.choose_spec.2, j.2, hne⟩ h.choose_spec.1
