import OMAStatements.S_mo_337620

open OMA.S_mo_337620 in
theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hne hd
    have hz : transform b d d = 0 := by simp [transform, hd]
    exact ⟨hz, fun hi => hne (hi (hz.trans (by simp [transform])))⟩
  · intro hd
    simp [transform, hd]
    <;> abel
