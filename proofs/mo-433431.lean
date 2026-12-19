import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => ?_, fun x => ?_, fun h => ?_⟩
  · have h' : 2 * a = 2 * b := h
    omega
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  · exact absurd (h (show (2 : ZMod 2) * 0 = 2 * 1 by decide)) (by decide)
