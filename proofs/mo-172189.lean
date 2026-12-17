import OMAStatements.S_mo_172189
import Mathlib

/-! Proof of mo-172189 from Mathlib. -/

theorem OMA.solution : type_of% @OMA.S_mo_172189.main := by
  intro E F _ _ _ _ _ _ g hg
  exact g.continuous_of_isClosed_graph hg
