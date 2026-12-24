import OMAStatements.S_mo_426736
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected

open OMA.S_mo_426736

theorem OMA.solution : type_of% @OMA.S_mo_426736.main := by
  intro A _ _ f hf x y
  exact PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hf
