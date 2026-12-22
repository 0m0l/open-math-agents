import OMAStatements.S_oeis_a094846
import Mathlib

-- Problem: oeis-a094846
-- Upstream: https://oeis.org/A094846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_oeis_a094846.main := by
  intro n h1 h2
  interval_cases n <;> decide
