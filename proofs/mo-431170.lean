import OMAStatements.S_mo_431170

-- Problem: Questions in number theory related to $NC$ and $P$-completeness
-- Upstream: formal-conjectures statements/mo-431170.lean:0 (declaration OMA.S_mo_431170.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  rw [← Int.gcd_natCast_natCast, Int.gcd_dvd_iff]
  constructor <;> rintro ⟨x, y, h⟩ <;> exact ⟨x, y, h.symm⟩

