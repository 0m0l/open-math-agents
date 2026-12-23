import Mathlib

/-!
# Every prime p > 29 has two primes below p whose product is 1 modulo p

Source: https://lefttosolve.com/p/every-prime-p-29-has-two-primes-below-p-whose-product-is-1-m-p-0071
(the Conjecture of this community proposal by GuillaumeBAUD-coder, text CC BY-SA 4.0). Its first
reference, https://arxiv.org/pdf/1103.2879 (I. E. Shparlinski, Modular Hyperbolas, Section 3.3), surveys
products of two primes on modular hyperbolas after Erdős, Odlyzko and Sárközy, but does not state this
conjecture.

For a prime `p` let `R(p)` be the number of ordered pairs `(q₁, q₂)` of primes `q₁, q₂ < p` with
`q₁ q₂ ≡ 1 (mod p)`.

Conjecture. `R(p) ≥ 1` for every prime `p > 29`. Equivalently, for every prime `p > 29` there is a prime
`q < p` whose inverse modulo `p`, taken in `{1, …, p - 1}`, is also prime.

The source's examples: `R(3) = 1` from `(2, 2)`, `R(5) = 2` from `(2, 3)` and `(3, 2)`, and for `p = 31`
the pair `(11, 17)` works since `11 · 17 = 187 ≡ 1 (mod 31)`. The values of `R(p)` for the first 15 primes
`2, 3, …, 47` are `0, 1, 2, 2, 0, 2, 2, 4, 2, 0, 2, 4, 4, 4, 4`, and a computation over all primes
`p ≤ 20000` finds `R(p) = 0` only for `p = 2, 11, 29`.

Conventions:
- `p`, `q₁`, `q₂` are natural numbers, and prime means `Nat.Prime`.
- Primes below `p` are strictly below `p`: `Nat.primesBelow p` is the `Finset` of primes `q < p`
  (by definition `{q ∈ Finset.range p | q.Prime}`).
- `R p` counts ordered pairs in `Nat.primesBelow p ×ˢ Nat.primesBelow p`: `(q₁, q₂)` and `(q₂, q₁)` are
  counted separately and `q₁ = q₂` is allowed, as in the source's example `R(3) = 1` from `(2, 2)`.
- `q₁ q₂ ≡ 1 (mod p)` is `Nat.ModEq p (q₁ * q₂) 1`, written `q₁ * q₂ ≡ 1 [MOD p]`.
- `p > 29` is the strict inequality `29 < p`, and `R(p) ≥ 1` is `1 ≤ R p`.
- The equivalent formulation with inverses modulo `p` is not stated separately.

Not stated here: the proposer's further expectation `R(p) ∼ p / (ln p)²`, which the source says is not
part of the question, and the background on the character-sum identity for `R(p)` and on the
Erdős–Odlyzko–Sárközy conjecture.

Credit: @cenyejinxi
-/

namespace OMA.S_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071

/-- `R p` is the number of ordered pairs `(q₁, q₂)` of primes `q₁ < p`, `q₂ < p` with
`q₁ * q₂ ≡ 1 [MOD p]`. -/
def R (p : ℕ) : ℕ :=
  (Finset.filter (fun x : ℕ × ℕ => x.1 * x.2 ≡ 1 [MOD p])
    (Nat.primesBelow p ×ˢ Nat.primesBelow p)).card

theorem main : ∀ p : ℕ, p.Prime → 29 < p → 1 ≤ R p := by
  sorry

end OMA.S_every_prime_p_29_has_two_primes_below_p_whose_product_is_1_m_p_0071
