import OMAStatements.S_mo_64363

open OMA.S_mo_64363

theorem OMA.solution : type_of% @OMA.S_mo_64363.main := by
  intro K E _ _ D
  constructor
  · intro hP e hEnd
    by_cases hs : D.semistable e
    · exfalso
      exact hEnd ((D.const_iff_EndZ e hs).mp (hP e hs))
    · exact D.not_semistable_imp_bad e hs
  · intro hQ e hs
    have hEnd : D.EndZ e := by
      by_contra hne
      exact D.semistable_not_bad_of_not_EndZ e hs hne (hQ e hne)
    exact (D.const_iff_EndZ e hs).mpr hEnd
