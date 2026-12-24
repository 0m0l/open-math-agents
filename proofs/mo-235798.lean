import OMAStatements.S_mo_235798
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  constructor
  · rw [one_mul, two_mul, Cardinal.add_eq_self hκ]
  · norm_num
