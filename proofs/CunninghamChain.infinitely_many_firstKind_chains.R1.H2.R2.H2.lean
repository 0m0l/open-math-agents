import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2

/-! Two has finite multiplicative order modulo every odd prime. -/

/-- By Fermat's little theorem `2 ^ (p - 1) ≡ 1 [MOD p]` for an odd prime `p`. -/
theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R2.H2 := by
  intro p hp hp2
  refine ⟨p - 1, by omega, ?_⟩
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h := Nat.ModEq.pow_totient hcop
  rwa [Nat.totient_prime hp] at h
