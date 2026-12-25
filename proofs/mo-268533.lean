import OMAStatements.S_mo_268533

open OMA.S_mo_268533 OMA.S_mo_268533.Sheet in
theorem OMA.solution : type_of% @OMA.S_mo_268533.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [right, left, colors, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext i <;> cases i <;> rfl
  · rintro ⟨f, hinj, h1, -, h3⟩
    have e1 := h1 a; have e2 := h1 b; have e3 := h1 c
    have g1 := h3 a; have g2 := h3 b; have g3 := h3 c
    have i1 := hinj a b; have i2 := hinj a c; have i3 := hinj b c
    simp only [left, colors] at e1 e2 e3 g1 g2 g3
    clear h1 h3 hinj
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
      simp [p, q, ha, hb, hc] at e1 e2 e3 g1 g2 g3 i1 i2 i3
