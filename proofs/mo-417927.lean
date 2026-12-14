import OMAStatements.S_mo_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB _ hmax hg hlap hpde x
  suffices h : f x₀ ≤ B from (hmax x).trans h
  by_contra! h
  have hmul := mul_pos (hB.trans_lt h) (sub_pos.mpr (hg.trans_lt h))
  nlinarith
