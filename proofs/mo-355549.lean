import OMAStatements.S_mo_355549
import Mathlib

/-!
By the fundamental theorem of calculus the map y ↦ ∫ t in 0..y, h t has derivative h x at x
for continuous h; negate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  exact (hh.integral_hasStrictDerivAt 0 x).hasDerivAt.neg
