import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @wcqqq1214
-- Every divisor of a product of distinct primes is the product of a subset.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro U z hprime hdiv
  have hsq : Squarefree (∏ p ∈ U, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp ↦ (hprime p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)
  have hsub : z.primeFactors ⊆ U := by
    simpa only [Nat.primeFactors_prod hprime] using Nat.primeFactors_mono hdiv hsq.ne_zero
  exact ⟨z.primeFactors, U \ z.primeFactors, Finset.disjoint_sdiff,
    (Finset.union_sdiff_of_subset hsub).symm,
    (Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdiv)).symm⟩
