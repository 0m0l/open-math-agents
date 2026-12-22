import OMAStatements.S_mo_121037
-- Credit: @Genbox (original proof).

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_121037.main := by
  intro n hn
  ext x
  simp only [Finset.mem_sub, Finset.mem_Icc]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    omega
  · intro hx
    exact ⟨max 1 (x+1),by omega,max 1 (1-x),by omega,by omega⟩
