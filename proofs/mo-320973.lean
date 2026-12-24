import OMAStatements.S_mo_320973

open OMA.S_mo_320973

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨Tropical.add_self, fun a b h => Tropical.add_eq_zero_iff.mp h, ?_⟩
  intro S R _ _ hidem hf x y
  obtain ⟨f, hinj⟩ := hf
  have hz (z : S) : f z = 0 := by
    have h := congrArg f (hidem z)
    rw [map_add] at h
    apply add_left_cancel (a := f z)
    simpa only [add_zero] using h
  exact hinj ((hz x).trans (hz y).symm)
