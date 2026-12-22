import OMAStatements.S_mo_440451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b h => ?_, fun a => by push_cast; simp⟩
  have h1 : (1:ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h2 : (1:ℝ) ≤ |(a:ℝ) - b| := by exact_mod_cast h1
  linarith
