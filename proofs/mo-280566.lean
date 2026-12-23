import OMAStatements.S_mo_280566

-- Problem: mo-280566
-- Statement: statements/mo-280566.lean (declaration OMA.S_mo_280566.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  simpa [Nat.totient_prime_pow Nat.prime_two hν] using Nat.ModEq.pow_totient h
