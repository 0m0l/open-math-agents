import OMAStatements.S_mo_371402

/-!
Source: https://mathoverflow.net/questions/371402
Credit: @Kay0k1

Set-valued descent for split covers: compatible sections glue uniquely via a section of the cover. No claim about nonsplit covers or spectral stacks.
-/

open OMA.S_mo_371402

theorem OMA.solution : type_of% @OMA.S_mo_371402.main := by
  intro A B C pull back l h j _ hb hl hh b e
  refine ⟨back b, ?_, ?_⟩
  · change pull (back b) = b
    rw [← hh, ← e, hl]
  · intro a ha
    rw [← ha, hb]
