import OMAStatements.S_mo_201564
import Mathlib

-- Problem: mo-201564, for x > 1 the differences x^0 - x^n are unbounded below
-- Upstream: formal-conjectures statements/mo-201564.lean:0 (declaration OMA.S_mo_201564.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 - M) hx
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have h : x ^ n ≤ x ^ (n + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ n)
  simp only [pow_zero]
  linarith
