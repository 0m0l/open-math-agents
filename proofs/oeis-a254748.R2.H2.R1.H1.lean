import OMAReductions.R_oeis_a254748_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Ordered prime factorization and the divisor sum.

-- Extends the prime-factor and divisor-sum argument of @hafidh561 in
-- oeis-a254748.R2 to exactly three distinct prime factors.
private lemma ordered_triple (S : Finset ℕ) (hs : S.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ S = {p,q,r} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
  have order : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases order with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;>
    refine ⟨_,_,_,h,g,?_⟩ <;> ext t <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H1 := by
  rintro n ⟨hn,hperf⟩ ho hcard
  obtain ⟨p,q,r,hpq,hqr,hs⟩ := ordered_triple _ hcard
  have hp : p ∈ n.primeFactors := by rw [hs]; simp
  have hq : q ∈ n.primeFactors := by rw [hs]; simp
  have hr : r ∈ n.primeFactors := by rw [hs]; simp
  have pos {t : ℕ} (h : t ∈ n.primeFactors) : 0 < n.factorization t :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h3 : 3 ≤ p := by
    obtain ⟨k,hk⟩ := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
    have := hp'.two_le
    omega
  have hn0 : n ≠ 0 := by omega
  have hprod := Nat.prod_primeFactors_pow_factorization hn0
  have hsum : ∑ d ∈ n.divisors, d = 2 * n := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hperf, two_mul]
  rw [Nat.sum_divisors hn0] at hsum
  have hnot : p ∉ ({q,r} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hs, Finset.prod_insert hnot, Finset.prod_pair hqr.ne, ← mul_assoc] at hprod hsum
  refine ⟨p,q,r,_,_,_,hp',Nat.prime_of_mem_primeFactors hq,Nat.prime_of_mem_primeFactors hr,
    h3,hpq,hqr,pos hp,pos hq,pos hr,hprod,?_⟩
  rw [← hprod]
  exact hsum
