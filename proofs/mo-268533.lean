import OMAStatements.S_mo_268533
/-- Finite case check: the braid relations hold by evaluation; an injective intertwiner would force (ac)=(ab) on all sheets. -/
theorem OMA.solution : type_of% @OMA.S_mo_268533.main := by
  open OMA.S_mo_268533 OMA.S_mo_268533.Sheet in
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro i; cases i <;> exact ⟨rfl, rfl⟩
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
      cases i <;> rfl
  · rintro ⟨f, hf, h1, h2, h3⟩
    have key : ∀ i, (left colors).1 (f i) = p (f i) := fun i => (h1 i).symm.trans (h3 i)
    have ka := key a
    have kb := key b
    have kc := key c
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
      simp only [ha, hb, hc, left, colors, p, q] at ka kb kc <;>
      first
      | exact absurd (hf a b (ha.trans hb.symm)) (by intro h; cases h)
      | exact absurd (hf a c (ha.trans hc.symm)) (by intro h; cases h)
      | exact absurd (hf b c (hb.trans hc.symm)) (by intro h; cases h)
      | cases ka
