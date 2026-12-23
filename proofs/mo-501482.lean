import OMAStatements.S_mo_501482

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨rfl, fun b => (b, false), fun d => ((d, false), false), ?_, ?_, ?_⟩ <;> first | decide | (unfold GaloisConnection; decide)
  · refine ⟨rfl, fun b => (false, b), fun d => ((false, d), false), ?_, ?_, ?_⟩ <;> first | decide | (unfold GaloisConnection; decide)
  · rintro ⟨_, l, r, hl, hr, h⟩
    have h1 : (true, true) ≤ l (true, true) := (hl (true, true) (l (true, true))).1 le_rfl
    have h2 : l (true, true) = (true, true) := le_antisymm le_top h1
    have h3 := congrFun h (true, true)
    simp only [Function.comp, h2, id] at h3
    have := (hr (true, true) ((true, true), false)).2 (by decide)
    rw [← h3] at this
    revert this
    decide
