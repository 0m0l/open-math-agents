import OMAStatements.S_mo_280607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h2 := congrArg (Polynomial.eval (-1 : ℚ)) h
  simp at h2
  rcases n with _ | n <;> norm_num at h2
