import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1

-- Shorter proof of step CunninghamChain.infinitely_many_firstKind_chains.R1.H1: primes p ≡ 1 (mod 3) have 3 ∣ 2p + 1.
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1.H1 :=
  (Nat.infinite_setOfPred_prime_modEq_one (k := 3) (by norm_num)).mono fun p (⟨hp, hm⟩ : p.Prime ∧ _) =>
    ⟨one_pos, fun i hi => by simpa [Nat.lt_one_iff.1 hi, CunninghamChain.firstKindTerm], fun h => by
      have := hp.two_le
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).1
        (by simp [CunninghamChain.firstKindTerm, Nat.ModEq] at *; omega)
      simp [CunninghamChain.firstKindTerm] at this; omega⟩
