import OMAStatements.S_mo_451015

open OMA.S_mo_451015

theorem OMA.solution : type_of% @OMA.S_mo_451015.main := by
  intro d x y hxy ⟨z, hz⟩
  have hx : ‖x.val‖ = 1 := by simpa using x.prop
  have hy : ‖y.val‖ = 1 := by simpa using y.prop
  have hzn : ‖z.val‖ = 1 := by simpa using z.prop
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have hlt := (norm_midpoint_lt_iff (hx.trans hy.symm)).2 hne
  rw [← hz, hzn, hx] at hlt
  exact lt_irrefl _ hlt
