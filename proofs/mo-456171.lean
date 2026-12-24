import OMAStatements.S_mo_456171

/-!
Source: https://mathoverflow.net/questions/456171
Credit: @Kay0k1

Shape-free thin case: natural transformations between principal downsets (expressed as predicate inclusions) recover the order, and every inclusion between arbitrary unions of representables is tested on their generators. No higher mapping spaces.
-/

open OMA.S_mo_456171

theorem OMA.solution : type_of% @OMA.S_mo_456171.main := by
  intro P inst A B
  constructor
  · constructor
    · exact fun h a ha => h a ⟨a, ha, le_rfl⟩
    · rintro h x ⟨a, ha, hx⟩
      obtain ⟨b, hb, hab⟩ := h a ha
      exact ⟨b, hb, hx.trans hab⟩
  · intro a b
    constructor
    · exact fun h => le_antisymm ((h a).mp le_rfl) ((h b).mpr le_rfl)
    · rintro rfl x
      rfl
