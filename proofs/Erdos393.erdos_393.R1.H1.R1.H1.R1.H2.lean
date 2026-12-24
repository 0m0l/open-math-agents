import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1.H2 := by
  intro u v hu hv
  have hu0 : u ≠ 0 := hu.ne'
  have hv0 : v ≠ 0 := hv.ne'
  unfold ABC.radical
  constructor
  · exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  · rw [Nat.primeFactors_mul hu0 hv0]
    have hunion :
        ∏ p ∈ u.primeFactors ∪ v.primeFactors, p ≤
          (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
      apply Nat.mul_le_mul_left
      exact Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset fun p hp _ =>
        (Nat.prime_of_mem_primeFactors hp).one_le
    calc
      ∏ p ∈ u.primeFactors ∪ v.primeFactors, p
          ≤ (∏ p ∈ u.primeFactors, p) * (∏ p ∈ v.primeFactors, p) := hunion
      _ ≤ (∏ p ∈ u.primeFactors, p) * v := by
            apply Nat.mul_le_mul_left
            exact Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
