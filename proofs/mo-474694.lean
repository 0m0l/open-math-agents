import OMAStatements.S_mo_474694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A h1 hsq
  have d1 := congrArg Matrix.det h1
  have d2 := congrArg Matrix.det hsq
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at d1
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, d1, mul_one] at d2
  by_contra hm
  rw [Nat.not_even_iff_odd] at hm
  rw [hm.neg_one_pow] at d2
  apply h2
  calc (2 : K) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← d2]
    _ = 0 := by ring
