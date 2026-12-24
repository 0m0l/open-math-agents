import OMAStatements.S_mo_407652
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_407652.main := by
  intro C _ J U A _ _ _
  exact ⟨Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.forget U) A (J.over U) J⟩
