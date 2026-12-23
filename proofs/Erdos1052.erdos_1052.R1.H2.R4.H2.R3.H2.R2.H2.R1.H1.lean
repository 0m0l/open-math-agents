import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R4.H2.R3.H2.R2.H2.R1.H1`.

For a unitary perfect `n`, the unitary divisor sum factors as
`∏ q ∈ n.primeFactors, (1 + q ^ v_q(n)) = 2 * n` (merged reduction `Erdos1052.erdos_1052.R1`).
For distinct `p, r ∈ n.primeFactors` the sub-product over `{p, r}` divides the full product.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R3_H2_R2_H2_R1.H1 := by
  intro n hn p hp r hr hne
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    ← Finset.prod_pair (f := fun q => 1 + q ^ n.factorization q) hne]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr))
