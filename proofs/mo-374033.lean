import OMAStatements.S_mo_374033
open OMA.S_mo_374033
theorem OMA.solution : type_of% @OMA.S_mo_374033.main := by
  refine ⟨3, [(0, true), (0, true), (0, true), (1, true), (0, false), (0, false), (0, false), (1, false)], by decide, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, 0, 1, by decide⟩
    funext i
    fin_cases i <;> decide
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨[(0, true), (0, true), (0, true), (1, true)], [(0, false), (0, false), (0, false), (1, false)], rfl, rfl⟩)
