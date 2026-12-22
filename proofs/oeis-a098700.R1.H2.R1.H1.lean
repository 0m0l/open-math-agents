import OMAReductions.R_oeis_a098700_R1_H2_R1
import Mathlib

open OMA.S_oeis_a098700

private lemma arithDeriv_prime_sq {p : ℕ} (hp : p.Prime) :
    arithDeriv (p ^ 2) = 2 * p := by
  have hne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  unfold arithDeriv
  rw [if_neg hne, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors,
    Finset.sum_singleton, hp.factorization_pow, Finsupp.single_eq_same,
    sq, Nat.mul_div_cancel_left p hp.pos]

private lemma arithDeriv_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    arithDeriv (p * q) = p + q := by
  have hmul_ne : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  unfold arithDeriv
  rw [if_neg hmul_ne, hcop.primeFactors_mul, hp.primeFactors, hq.primeFactors,
    Finset.singleton_union, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, Nat.factorization_mul hp.ne_zero hq.ne_zero,
    Finsupp.add_apply, Finsupp.add_apply, hp.factorization_self, hq.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd ((hq.coprime_iff_not_dvd.mp hcop.symm)),
    Nat.factorization_eq_zero_of_not_dvd ((hp.coprime_iff_not_dvd.mp hcop)),
    Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
  omega

theorem OMA.solution : OMA.R_oeis_a098700_R1_H2_R1.H1 := by
  intro k hgt hle ⟨m, hm⟩
  rcases (by omega :
      k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7 ^ 2, arithDeriv_prime_sq (by norm_num)⟩
  · exact ⟨3 * 13, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨5 * 13, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨3 * 17, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨11 ^ 2, arithDeriv_prime_sq (by norm_num)⟩
  · exact ⟨5 * 19, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨13 ^ 2, arithDeriv_prime_sq (by norm_num)⟩
  · exact ⟨5 * 23, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
  · exact ⟨7 * 23, arithDeriv_mul_primes (by norm_num) (by norm_num) (by decide)⟩
