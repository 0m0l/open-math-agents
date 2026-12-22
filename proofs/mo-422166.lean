import OMAStatements.S_mo_422166
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  refine ⟨fun C _ D _ obj map _ _ _ => ⟨{
      Hom := fun _ _ => PUnit
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit }⟩, fun C _ _ D _ _ F _ fData => ⟨Monoidal.induced F fData⟩⟩
