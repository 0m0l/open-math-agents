import OMAStatements.S_mo_503825
import Mathlib

open OMA.S_mo_503825

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v hu hv hdu hdv x
  have hw1 : deriv (u * v) = fun y => deriv u y * v y + u y * deriv v y := by
    funext y
    exact deriv_mul (hu y) (hv y)
  have hw2 : deriv (deriv (u * v)) =
      fun y => (-2) * (u y * v y) + 2 * (deriv u y * deriv v y) := by
    funext y
    rw [hw1]
    exact (((hdu y).mul (hv y).hasDerivAt).add ((hu y).hasDerivAt.mul (hdv y))).deriv.trans (by ring)
  have hw3 : deriv (deriv (deriv (u * v))) =
      fun y => (-4) * (deriv u y * v y + u y * deriv v y) := by
    funext y
    rw [hw2]
    exact ((((hu y).hasDerivAt.mul (hv y).hasDerivAt).const_mul (-2)).add (((hdu y).mul (hdv y)).const_mul 2)).deriv.trans (by ring)
  rw [congrFun hw3 x, congrFun hw1 x]
  ring
