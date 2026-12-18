import OMAStatements.S_mo_184984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184984.main := by
  intro V _ _ G _
  exact SimpleGraph.posSemidef_lapMatrix ℝ G
