import OMAStatements.S_oeis_a190423

-- Problem: oeis-a190423
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a190423.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- An infinite record set has a record p above 2; improvesBelow at q = 2 then
-- gives j with 2 + 2j prime and j at least 1, impossible by parity.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190423.main) := fun h =>
  let ⟨_, ⟨_, _, _, hb⟩, hp⟩ := h.exists_gt 2
  let ⟨_, _, _, _, h⟩ := hb 2 Nat.prime_two hp
  by cases h.eq_two_or_odd <;> omega
