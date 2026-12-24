import OMAStatements.S_mo_463244

-- Credit: @andreafulcheri

theorem OMA.solution : type_of% @OMA.S_mo_463244.main := by
  intro D mem ⟨e, he⟩ φ ⟨A, hA, _⟩
  obtain ⟨y, _, hye⟩ := hA e (fun y hy => (he y hy).elim)
  exact he y hye
