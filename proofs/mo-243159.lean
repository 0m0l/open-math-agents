import OMAStatements.S_mo_243159
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243159.main := by
  intro R _ q a b c d _
  have key : c*b - (q : R)*(d*a) = -(q : R) ↔ d*a = 1 + (↑(q⁻¹) : R)*(c*b) := by
    constructor
    · intro h
      have h1 : c*b = (q : R)*(d*a) - q := by
        rw [sub_eq_iff_eq_add] at h
        rw [h]; abel
      rw [h1, mul_sub, Units.inv_mul_cancel_left, Units.inv_mul]
      abel
    · intro h
      rw [h, mul_add, Units.mul_inv_cancel_left, mul_one]
      abel
  rw [key, sub_eq_zero, sub_eq_zero, sub_eq_iff_eq_add]
  tauto
