import OMAReductions.R_mo_375261_R1
-- Credit: @evstki

open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_375261_R1.H1 := by
  intro n hn hs
  have h0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma h0,
    Nat.prod_factorization_eq_prod_primeFactors] at hs
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization h0).trans (Finset.prod_congr rfl ?_)
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have ho : Odd (sigma 1 (p ^ n.factorization p)) :=
    hs.of_dvd_nat (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ n.factorization q)) hp)
  rw [sigma_one_apply_prime_pow hprime, Nat.odd_iff] at ho
  have h : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hn.of_dvd_nat hdvd)
  have he : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) ≡
      n.factorization p + 1 [MOD 2] := by
    simpa using Nat.ModEq.sum (s := Finset.range (n.factorization p + 1))
      (fun i _ => h.pow i)
  rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by
    unfold Nat.ModEq at he
    omega]
