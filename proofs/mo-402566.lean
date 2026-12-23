import OMAStatements.S_mo_402566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402566.main := by
  intro X _ _ A w
  exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A w
