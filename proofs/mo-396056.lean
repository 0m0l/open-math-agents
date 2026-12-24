import OMAStatements.S_mo_396056
import Mathlib

-- Problem: the derivative of the distance to {0} on R is nonzero off the origin
-- Upstream: formal-conjectures statements/mo-396056.lean (declaration OMA.S_mo_396056.main)

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x h1 h2
  rcases lt_trichotomy x 0 with h | h | h
  · rw [deriv_abs_neg h]
    norm_num
  · subst h
    simp at h1
    linarith
  · rw [deriv_abs_pos h]
    norm_num
