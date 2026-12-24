import OMAStatements.S_mo_422140
import Mathlib
-- Credit: @pankajarm
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_422140.main := by
  intro C _ T hT
  refine ⟨⟨Over.equivalenceOfIsTerminal hT⟩, ?_⟩
  intro _ X Y f g
  have h := IsPullback.of_is_product (prodIsProd X Y) hT
  rw [hT.hom_ext f (hT.from X), hT.hom_ext g (hT.from Y)]
  simpa using h
