import OMAStatements.S_mo_247882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  constructor
  · intro x y u v hx hx1 hy hy1 hu hu1 hv hv1
    have hxu : -1 ≤ x - u := by linarith
    have hxu' : x - u ≤ 1 := by linarith
    have hyv : -1 ≤ y - v := by linarith
    have hyv' : y - v ≤ 1 := by linarith
    norm_cast at *
    nlinarith
  · norm_num
