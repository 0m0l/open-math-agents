import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2.H2 := by
  intro n q p hn hq hqn hp hpne hdiv
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hcomponent : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  rw [Nat.add_comm] at hdiv
  exact (hp.dvd_mul.mp (hdiv.trans hcomponent)).resolve_left
    (fun hd => hpne ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one))
