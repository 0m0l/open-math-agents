import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1

-- The 2-adic exponent is at least 8 by hypothesis, so 2 divides n and 1 + 2 ^ a is odd; the three facts
-- follow from the balance equation prod (1 + p ^ e) = 2 * n.
open Nat Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro n hn _ _ _ _ h8
  intros
  have hn0 := hn.2.ne'
  have hp := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  simp only [← factorization_def _ prime_two] at h8 ⊢
  have h2 : 2 ∈ n.primeFactors := mem_primeFactors.2 ⟨prime_two, dvd_of_factorization_pos (by omega), hn0⟩
  have hd : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := fun p h => hp ▸ dvd_prod_of_mem _ h
  have ho : Odd (1 + 2 ^ n.factorization 2) := (even_two.pow_of_ne_zero (by omega)).one_add
  have hv := congrArg (·.factorization 2) hp
  rw [factorization_prod_apply fun p _ => by positivity, ← add_sum_erase _ _ h2,
    factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat, Nat.factorization_mul two_ne_zero hn0,
    Finsupp.add_apply, prime_two.factorization_self] at hv
  refine ⟨dvd_ordCompl_of_dvd_not_dvd ((coprime_two_right.2 ho).dvd_of_dvd_mul_left (hd 2 h2))
    ho.not_two_dvd_nat, by omega, fun q hq r hr hr2 h => ⟨mem_erase.2 ⟨hr2, mem_primeFactors.2 ⟨hr,
    ((coprime_primes hr prime_two).2 hr2).dvd_of_dvd_mul_left (h.trans (hd q (mem_of_mem_erase hq))),
    hn0⟩⟩, ?_⟩⟩
  rintro rfl
  exact hr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self r
    (Finsupp.mem_support_iff.1 (by simpa using mem_of_mem_erase hq)))).1 h)
