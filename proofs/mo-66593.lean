import OMAStatements.S_mo_66593

open OMA.S_mo_66593

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I hle hmono hidem
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx; exact ⟨x, hx⟩
    · rintro ⟨y, rfl⟩; exact hidem y
  · intro S hS
    apply le_antisymm (hle (sSup S))
    apply sSup_le
    intro s hs
    have hfix : I s = s := hS hs
    rw [← hfix]
    exact hmono (le_sSup hs)
  · intro hinf x y hx hy
    constructor
    · apply le_antisymm (hle (x ⊔ y))
      apply sup_le
      · exact hx.symm.le.trans (hmono le_sup_left)
      · exact hy.symm.le.trans (hmono le_sup_right)
    · rw [hinf, hx, hy]
