import OMAReductions.R_mo_435208_R1_H1_R1

/-! Halving all prime exponents gives a square root if the exponents are even. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_435208_R1_H1_R1.H2 := by
  intro n hn
  by_contra! hall
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by simp⟩
  refine hn ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn0
    _ = _ := Finset.prod_congr rfl fun p hp => by
      have he := Nat.not_odd_iff_even.mp (hall p (Nat.prime_of_mem_primeFactors hp))
      rw [← pow_add]
      congr 1
      obtain ⟨k, hk⟩ := he
      omega
