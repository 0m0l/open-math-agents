import OMAStatements.S_mo_501516
import Mathlib

/-!
This is the Banach open mapping theorem, available in Mathlib as `ContinuousLinearMap.isOpenMap`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_501516.main := by
  intro E F _ _ _ _ _ _ f hf
  exact f.isOpenMap hf
