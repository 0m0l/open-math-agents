import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1

/-!
Proof of `Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H2.R2.H1.R1.H1`.

For a unitary perfect `n`, the sum of all unitary divisors of `n` is `2 * n`, and this sum
factors as `∏ q ∈ n.primeFactors, (1 + q ^ v_q(n))` (both facts are in the merged reduction
`Erdos1052.erdos_1052.R2`).  Each factor `1 + p ^ v_p(n)` therefore divides `2 * n`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1.H1 := by
  intro n hn p hp
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  rw [← hs, Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
