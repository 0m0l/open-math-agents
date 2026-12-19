import OMAStatements.S_oeis_a360533

open OMA.S_oeis_a360533

-- On diagonal one the entries are twice a square, so the only possible prime is two.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360533.main) := by
  intro h
  apply h 1 (by decide)
  apply (Set.finite_singleton 2).subset
  rintro p ⟨hp, r, c, hr, _, hd, rfl⟩
  change entry r c = 2
  symm
  apply (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
  cases r with
  | zero => omega
  | succ s =>
    refine ⟨(s+1)^2, ?_⟩
    unfold entry
    rw [show s+1+c-2 = 2*s+1 by omega, show s+1+c-1 = 2*s+2 by omega]
    ring_nf
    omega
