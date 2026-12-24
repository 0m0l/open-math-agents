import OMAStatements.S_mo_381363
import Mathlib

/-!
Both parts hold in Lean's classical logic: excluded middle, and a choice function picked with
the axiom of choice.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381363.main :=
  ⟨Classical.em, fun h => ⟨fun i => Classical.choice (h i)⟩⟩
