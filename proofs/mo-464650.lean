import OMAStatements.S_mo_464650
import Mathlib

-- Problem: mo-464650
-- Upstream: https://mathoverflow.net/questions/464650
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  change OMA.S_mo_464650.toQuotientProd A a = 0 ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro n
  exact QuotientAddGroup.eq_zero_iff a
