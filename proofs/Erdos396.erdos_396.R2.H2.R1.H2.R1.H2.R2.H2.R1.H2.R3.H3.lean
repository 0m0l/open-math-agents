import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro B M hM hs
  have hmp : M.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨⟨M.minFac, Nat.mem_primeFactors.2 ⟨hmp, Nat.minFac_dvd M, by omega⟩,
    hs _ hmp (Nat.minFac_dvd M)⟩, ?_⟩
  exact Nat.prod_factorization_pow_eq_self (by omega)
