import OMAStatements.S_mo_151267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151267.main := by
  intro X _ S C D hC hD hne hDC hmax
  refine ⟨IsConnected.union hne hC hD, fun Z hZ h => hmax Z hZ ?_⟩
  refine ⟨Set.subset_union_left.trans h, fun hZC => hDC ?_⟩
  exact (Set.subset_union_right.trans h).trans hZC
