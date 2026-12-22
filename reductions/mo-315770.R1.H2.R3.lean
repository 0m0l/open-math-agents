import OMAReductions.R_mo_315770_R1
import Mathlib

/-!
# Sun's shifted reciprocal sum on two prime factors and deletion tests

H1 concerns all exponent pairs on two distinct primes. Splitting the
divisors into a rectangle follows @jangsa's coprime_split in mo-315770.R2.
A finite corner bounds the shifted sum from below. Add the unshifted
geometric tail to get an upper bound uniform in both exponents.

For other non-prime-powers, delete one nonunit divisor and reduce the
remaining sum to lowest terms. Its denominator must equal the deleted
divisor plus one if the complete sum is integral. H2 asks for one mismatch.
This tests actual cancellations, even if every prime power dividing the
deleted denominator occurs elsewhere. H2 is open.
-/

namespace OMA.R_mo_315770_R1_H2_R3

def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < a → 0 < b →
    ∀ z : ℤ, (∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      (1 : ℚ) / ((p : ℚ)^i * (q : ℚ)^j + 1)) ≠ z

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →
    (∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 0 < a → 0 < b → n ≠ p^a*q^b) →
    ∃ d ∈ n.divisors, 1 < d ∧
      (∑ e ∈ n.divisors.erase d, (1 : ℚ) / ((e : ℚ) + 1)).den ≠ d + 1

theorem main : H1 → H2 → OMA.R_mo_315770_R1.H2 := by
  intro rect test n hn hnpp z hz
  by_cases h : ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < a ∧ 0 < b ∧ n = p^a*q^b
  · obtain ⟨p,q,a,b,hp,hq,hlt,ha,hb,rfl⟩ := h
    have hc : Nat.Coprime (p^a) (q^b) :=
      ((Nat.coprime_primes hp hq).mpr hlt.ne).pow _ _
    rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image hc.mul_injOn_divisors,
      Finset.sum_product, Nat.sum_divisors_prime_pow hp] at hz
    simp only [Nat.sum_divisors_prime_pow hq, Nat.cast_mul, Nat.cast_pow] at hz
    exact rect p q a b hp hq hlt ha hb z hz
  · push Not at h
    obtain ⟨d,hd,_,hbad⟩ := test n hn hnpp h
    rw [← Finset.add_sum_erase _ _ hd] at hz
    apply hbad
    rw [eq_sub_of_add_eq' hz, Rat.intCast_sub_den, one_div, ← Nat.cast_add_one,
      Rat.inv_natCast_den_of_pos (by omega)]

end OMA.R_mo_315770_R1_H2_R3
