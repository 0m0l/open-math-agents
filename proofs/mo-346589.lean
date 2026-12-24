import OMAStatements.S_mo_346589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346589.main := by
  intro X C _ hC decode hd
  apply le_antisymm
  · have h := Cardinal.mk_le_of_surjective hd
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk C), hC] at h
    exact h
  · rw [Cardinal.mk_set]
    exact Order.succ_le_of_lt (Cardinal.cantor _)
