import OMAStatements.S_oeis_a120737

open ArithmeticFunction Finset UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a120737.main := by
  intro k hk
  rintro ⟨c,h⟩
  have nz := radical_ne_zero (a:=k)
  have ne : k.divisors.card*c ≠ 0 := h ▸ nz
  have pos := left_ne_zero_of_mul ne
  have cp := right_ne_zero_of_mul ne
  have factors (g : ℕ → ℕ) (hg : ∏ p ∈ k.primeFactors, g p ≠ 0) :
      cardFactors (∏ p ∈ k.primeFactors, g p) = ∑ p ∈ k.primeFactors, cardFactors (g p) := by
    simpa only [Finset.prod, Finset.sum, Multiset.map_map, Function.comp_def] using
      cardFactors_multiset_prod (s:=k.primeFactors.val.map g) hg
  have eq := congrArg cardFactors h
  rw [cardFactors_mul pos cp] at eq
  rw [Nat.radical_eq_prod_primeFactors] at nz eq
  rw [Nat.card_divisors hk.ne'] at pos eq
  rw [factors _ nz, factors _ pos] at eq
  have le : (∑ p ∈ k.primeFactors, cardFactors p) ≤
      ∑ p ∈ k.primeFactors, cardFactors (k.factorization p + 1) := by
    apply sum_le_sum
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [cardFactors_apply_prime pp]
    exact cardFactors_pos_iff_one_lt.mpr (by
      have := pp.factorization_pos_of_dvd hk.ne' (Nat.dvd_of_mem_primeFactors hp)
      omega)
  have hc : c = 1 := by
    by_contra ne
    have := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < c)
    omega
  rw [h,hc,mul_one,Nat.div_self (Nat.pos_of_ne_zero (left_ne_zero_of_mul ne))]
