import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @Pampasgras

/-!
# A246133: the multi-prime core below ten million

The parent statement is the converse of Wolstenholme's theorem for odd n with at least
two prime factors, under five families of necessary conditions. Here it is split at ten
million.

H1 is a finite statement. Let p be the least prime factor of n and write n = p^v m.
For p ≤ 215 one generates only the m whose base p digits are below p/2 and whose digit
product of central binomial coefficients is 2 modulo p, and refutes each such n at a
second prime. For p ≥ 217 the cofactor is a prime q > 2p, the digit test at q says that
q divides C(2p,p) - 2 and the test modulo q^3 says that q^3 does. One gcd of C(2p,p) - 2
with the product of the odd numbers in a dyadic window shows that no q^2 divides.
Seven numbers pass the digit test at all their primes and fail modulo p^3:
333, 27173, 30899, 61479, 115625, 708831, 2126493.
The eighth such number below ten million, 2001341 = 787 * 2543, has least prime factor
above 215 and is ruled out by the gcd.

H2 is the parent statement for n from ten million on. It stays open.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Range step. No odd `n` below ten million with at least two prime factors passes the
Kummer-Lucas digit test at every prime together with the test modulo `p ^ 3` at every
prime `p ≥ 5`. Only two of the five families of the parent are used. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n < 10000000 → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    False

/-- Tail. The parent statement for `n` from ten million on. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000000 ≤ n → Odd n → 1 < n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    (3 ∣ n →
      Nat.centralBinom (n / 3 ^ n.factorization 3) *
        (1 + 9 * (n / 3 ^ n.factorization 3) ^ 3) ≡ 2 [MOD 27]) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 2 ≤ n.factorization p →
      (Nat.centralBinom (n / p ^ n.factorization p) : ZMod (p ^ 5)) *
        (1 + 2 * ((n / p ^ n.factorization p : ℕ) : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹) = 2) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → ∀ L : List (ℕ × ℕ),
      (∀ d ∈ L, 0 < d.1 ∧ 2*d.1 < p^d.2) →
      n / p ^ n.factorization p = L.foldr (fun d u => p^(d.2+2)*u+d.1) 0 →
      let D := L.map Prod.fst
      17 ≤ D.sum ∧ (D.map Nat.centralBinom).prod ≡ 2 [MOD p^3] ∧ p^3+2 ≤ 4^D.sum) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧
      ¬ Nat.centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
    (3 ∣ n ∧ ¬ Nat.centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2
      [MOD 3 ^ (3 * n.factorization 3)])

theorem main : H1 → H2 → OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro range tail n oddn h1 notpower digits cubes three repeated blocks
  by_cases small : n < 10000000
  · exact (range n oddn h1 small notpower digits cubes).elim
  · exact tail n (not_lt.mp small) oddn h1 notpower digits cubes three repeated blocks

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1
