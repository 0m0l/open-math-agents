import OMAStatements.S_mo_390798
import Mathlib
-- Credit: @pankajarm


open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_390798.main := by
  intro C _ _
  refine ⟨fun sq hi => MorphismProperty.IsStableUnderCobaseChange.of_isPushout sq hi, ?_⟩
  intro A B i X hi
  apply MorphismProperty.colimMap
  rintro (_ | _)
  · exact hi
  · exact (trivialCofibrations C).id_mem X
