import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1

/-!
Chinese remainder theorem: the primes up to `k` are pairwise coprime, so one number `t` meets
all the congruences `t ≡ r p (mod p)` at once (`Nat.chineseRemainderOfFinset`).
-/

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro k r
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset r id ((Finset.range (k + 1)).filter Nat.Prime)
    (fun i hi => (Finset.mem_filter.mp hi).2.ne_zero)
    (fun i hi j hj hij =>
      (Nat.coprime_primes (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2).mpr hij)
  exact ⟨t, fun p hp hpk => ht p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)⟩
