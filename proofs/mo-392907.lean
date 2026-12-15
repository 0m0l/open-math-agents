import OMAStatements.S_mo_392907
import Mathlib

/-!
Split the second difference into (f(x-h) - f x) + (f(x+h) - f x); each part is at most K|h|
by the Lipschitz bound, so the numerator is at most 2K|h|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hK x h hh
  have hpos : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hpos]
  have e1 := hK (x - h) x
  have e2 := hK (x + h) x
  have a1 : |x - h - x| = |h| := by rw [show x - h - x = -h by ring, abs_neg]
  have a2 : |x + h - x| = |h| := by rw [show x + h - x = h by ring]
  rw [a1] at e1
  rw [a2] at e2
  have e3 := abs_add_le (f (x - h) - f x) (f (x + h) - f x)
  rw [show f (x - h) + f (x + h) - 2 * f x = (f (x - h) - f x) + (f (x + h) - f x) by ring]
  linarith
