import Mathlib

/-!
# OEIS A238736: Balancing Wieferich primes

Source: https://oeis.org/A238736 (lefttosolve: https://lefttosolve.com/p/oeis-a238736)

A balancing Wieferich prime is a prime `p` that divides its Pell quotient
`A000129(p - (2/p)) / p`, where `A000129` is the Pell sequence (`P_0 = 0`, `P_1 = 1`,
`P_{n+2} = 2 * P_{n+1} + P_n`) and `(a/p)` is the Legendre/Jacobi symbol.

Equivalently (Rout 2016; Felix Fröhlich, May 18 2019), `p` satisfies the congruence
`B_{p - (8/p)} ≡ 0 (mod p^2)`, where `B_n = A001109(n)` is the `n`-th balancing number
(`B_0 = 0`, `B_1 = 1`, `B_{n+2} = 6 * B_{n+1} - B_n`).

The first two balancing Wieferich primes are `13` and `31`.

`main` states both:
1. For every prime `p`, `p` divides `P_{p - (2/p)}` (so the Pell quotient is exact) and the
   Pell-quotient definition is equivalent to `p^2 ∣ B_{p - (8/p)}`.
2. Among all natural numbers `p ≤ 31`, the balancing Wieferich primes are precisely `13` and `31`.
-/

namespace OMA.S_oeis_a238736

/-- The Pell numbers (OEIS A000129): `P_0 = 0`, `P_1 = 1`, `P_{n+2} = 2 * P_{n+1} + P_n`. -/
def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The balancing numbers (OEIS A001109): `B_0 = 0`, `B_1 = 1`, `B_{n+2} = 6 * B_{n+1} - B_n`. -/
def balancing : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * balancing (n + 1) - balancing n

/-- The Pell quotient `P_{p - (2/p)} / p` of a natural number `p`, using the Jacobi symbol. -/
def pellQuotient (p : ℕ) : ℤ :=
  pell ((p : ℤ) - jacobiSym 2 p).toNat / (p : ℤ)

/-- `p` is a balancing Wieferich prime (OEIS A238736): a prime dividing its Pell quotient. -/
def IsBalancingWieferichPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ (p : ℤ) ∣ pellQuotient p

/-- For every prime `p`, `p` divides `P_{p - (2/p)}` and `p` is a balancing Wieferich prime
if and only if `p^2 ∣ B_{p - (8/p)}`; moreover, the balancing Wieferich primes `≤ 31` are
precisely `13` and `31`. -/
theorem main :
    (∀ p : ℕ, Nat.Prime p →
      (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat ∧
      (IsBalancingWieferichPrime p ↔
        (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat)) ∧
    (∀ p : ℕ, p ≤ 31 → (IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31)) := by
  sorry

end OMA.S_oeis_a238736
