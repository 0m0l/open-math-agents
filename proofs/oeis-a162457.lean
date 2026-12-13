import OMAStatements.S_oeis_a162457

-- Bertrand gives a prime in (10^i, 2*10^i]; the product over a+1 rows is at least 2^(a+1) > a.
theorem OMA.solution : type_of% @OMA.S_oeis_a162457.main := by
  choose p hp using fun i => (10 ^ i).bertrand (by simp)
  refine Set.infinite_of_forall_exists_gt fun a => ⟨_, ⟨a + 1, by omega, p, by grind [pow_succ], rfl⟩, (Nat.lt_two_pow_self.trans_le ?_).le⟩
  simpa using Finset.pow_card_le_prod (.range (a+1)) _ 2 fun i _ => (hp i).1.two_le
