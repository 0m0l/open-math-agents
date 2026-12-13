import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1

/-!
# Uniqueness of Source Factor Consuming a Simple Odd Prime

If an odd prime `p` divides `n` with multiplicity `1` and divides both
`1 + a ^ v_a(n)` and `1 + b ^ v_b(n)` for distinct prime factors `a ≠ b` of `n`,
then `p ^ 2` divides `∏ q ∈ n.primeFactors, (1 + q ^ v_q(n)) = 2 * n`,
contradicting `p ≠ 2` and `n.factorization p = 1`. Hence `a = b`.
-/

-- Credit: @longvvy

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n hn p hp hp2 hfac1 a ha b hb hpa hpb
  by_contra hab
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hbal : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hb_erase : b ∈ n.primeFactors.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hmul_dvd : (1 + a ^ n.factorization a) * (1 + b ^ n.factorization b) ∣ 2 * n := by
    rw [← hbal,
      ← Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) ha,
      ← Finset.mul_prod_erase (n.primeFactors.erase a) (fun q => 1 + q ^ n.factorization q) hb_erase,
      ← mul_assoc]
    exact dvd_mul_right _ _
  have hp2_dvd_2n : p ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (Nat.mul_dvd_mul hpa hpb).trans hmul_dvd
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    ((Nat.coprime_primes hpP Nat.prime_two).mpr hp2).pow_left 2
  have hp2_dvd_n : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hp2_dvd_2n
  have hle := (hpP.pow_dvd_iff_le_factorization hn0).mp hp2_dvd_n
  omega
