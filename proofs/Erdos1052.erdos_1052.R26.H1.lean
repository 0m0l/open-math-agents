import OMAReductions.R_Erdos1052_erdos_1052_R26
import Mathlib

/-!
# Step `Erdos1052.erdos_1052.R26.H1`

Elementary bookkeeping: with `a = v_2(n)`, `m = n / 2^a` and
`U = ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ v_p(n))`, the unitary identity
`(1 + 2^a) * U = 2 * n = 2^(a+1) * m` and the coprimality of `1 + 2^a` with `2^(a+1)`
give `m = (1 + 2^a) * q` and `U = 2^(a+1) * q`, from which every listed fact follows.
-/

namespace OMAStepErdos1052R26H1

theorem key (a m U : ℕ) (ha : 1 ≤ a) (hm : 0 < m) (hP : (1 + 2 ^ a) * U = 2 ^ (a + 1) * m) :
    1 + 2 ^ a ∣ m ∧ U = 2 ^ (a + 1) * (m / (1 + 2 ^ a)) ∧
      (1 + 2 ^ a) * (m / (1 + 2 ^ a)) = m ∧ 0 < m / (1 + 2 ^ a) ∧
      Nat.gcd m U = m / (1 + 2 ^ a) ∧ U + 2 * (m / (1 + 2 ^ a)) = 2 * m := by
  have hodd : Odd (1 + 2 ^ a) := Even.one_add (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  have hd : 1 + 2 ^ a ∣ m := hcop.dvd_of_dvd_mul_left ⟨U, hP.symm⟩
  obtain ⟨q, rfl⟩ := hd
  have hpos : 0 < 1 + 2 ^ a := by positivity
  rw [Nat.mul_div_cancel_left _ hpos]
  have hU : U = 2 ^ (a + 1) * q := by
    have : (1 + 2 ^ a) * U = (1 + 2 ^ a) * (2 ^ (a + 1) * q) := by rw [hP]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  subst hU
  refine ⟨dvd_mul_right _ _, rfl, rfl, Nat.pos_of_mul_pos_left hm, ?_, ?_⟩
  · rw [Nat.gcd_mul_right, hcop, one_mul]
  · ring

end OMAStepErdos1052R26H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R26.H1 := by
  intro n hn h2 hprod
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have hself : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hmpos : 0 < n / 2 ^ n.factorization 2 := Nat.ordCompl_pos 2 hn0
  have hmodd : Odd (n / 2 ^ n.factorization 2) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn0)
  have hpf : (n / 2 ^ n.factorization 2).primeFactors = n.primeFactors.erase 2 := by
    rw [← Nat.support_factorization, ← Nat.support_factorization, Nat.factorization_ordCompl,
      Finsupp.support_erase]
  have hP : (1 + 2 ^ n.factorization 2) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) =
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [hsplit, hprod]
    nth_rewrite 1 [← hself]
    ring
  obtain ⟨hd, hU, hq, hqpos, hg, hdef⟩ := OMAStepErdos1052R26H1.key _ _ _ h2 hmpos hP
  have hqodd : Odd ((n / 2 ^ n.factorization 2) / (1 + 2 ^ n.factorization 2)) :=
    hmodd.of_dvd_nat (Nat.div_dvd_of_dvd hd)
  exact ⟨hself, hmodd, hpf, hd, ⟨_, hU⟩, hqpos, hqodd, hq, hU, hg, hdef⟩
