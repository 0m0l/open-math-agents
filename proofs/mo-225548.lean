import OMAStatements.S_mo_225548
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (k * z.im),
    sq_nonneg (k * z.re)]
