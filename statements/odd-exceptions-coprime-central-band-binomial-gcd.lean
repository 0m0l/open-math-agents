import Mathlib

/-!
# Odd exceptions to gcd B₁(n) = n p in the coprime central band

Source: https://arxiv.org/abs/2612.11603 (C.-L. Chung, v1: b(n) and B₁(n) from Section 1,
Corollary 3.6, Conjecture 5.2); the question is the one posed in the Left to Solve community
proposal https://lefttosolve.com/p/odd-exceptions-coprime-central-band-binomial-gcd, which reports
a counterexample to Conjecture 5.2.

For an integer n ≥ 2 let p^e be the largest prime power not exceeding n (p prime, e ≥ 1), put
b(n) = n - p^e, and let

  B₁(n) = { C(n, k) : b(n) < k < n - b(n), gcd(n, k) = 1 }.

(Following Soulé, b(n) is the least b ≥ 0 such that the C(n, k) with b < k < n - b have a
nontrivial common divisor; by a theorem of Granville it equals n - p^e, the form used throughout.)
For every n that is not a prime power, n p divides gcd B₁(n) (Chung, Corollary 3.6). Chung's
Conjecture 5.2 asserts gcd B₁(n) = n p for every odd integer n > 2 that is not a prime power
(checked for odd n ≤ 20000). The proposer reports that it fails at n = 4782975 = 3^14 + 6 =
3 · 5^2 · 63773, where p^e = 4782971 is prime, b(n) = 4 and gcd B₁(n) = 3 n p, the only odd
exception below 10^8.

Question: are there infinitely many odd integers n > 2 that are not prime powers and satisfy
gcd B₁(n) ≠ n p?

Conventions:
- n ranges over ℕ; Odd n, 2 < n and ¬ IsPrimePow n are the three conditions of the question.
  Mathlib's IsPrimePow n means n = q ^ k with q prime and k ≥ 1, the source's convention
  (p^e with e ≥ 1); in particular 1 is not a prime power.
- pe n = Nat.findGreatest IsPrimePow n is the largest i ≤ n with IsPrimePow i, the source's p^e
  (at least 2 once n ≥ 2, as 2 is a prime power; its value 0 for n < 2 plays no role here).
  p n = (pe n).minFac is the prime p, since the least prime factor of q ^ k (q prime, k ≥ 1) is q.
- b n = n - pe n; this natural subtraction does not truncate since pe n ≤ n, and n - b n = pe n.
- The band b(n) < k < n - b(n) is Finset.Ioo (b n) (n - b n), strict at both ends as in the
  source, and gcd(n, k) = 1 is Nat.Coprime n k. B₁ n is the finite set of the values n.choose k
  over these k, and gcd B₁(n) is Finset.gcd (B₁ n) id.
- Finset.gcd of the empty set is 0, which is also the paper's convention (Section 1: gcd S = 0
  if S is empty); for odd n > 2 the set B₁(n) is nonempty anyway (Lemma 1.1, from Chiu, Yuan and
  Zhou: a coprime k in the band exists for every n ≥ 2 with n ≠ 6).
- The question is a yes/no question and neither the paper nor the proposer conjectures its answer
  (Conjecture 5.2, which would allow no odd exception at all, is reported false); main states the
  affirmative: the set of such n is infinite (Set.Infinite).

Not stated here: the paper's other open questions (Conjectures 5.1 and 5.3, the problem on even
n), and the proposer's computations (the exception n = 4782975, the family n = 3^m + 6).

Credit: @cenyejinxi
-/

namespace OMA.S_odd_exceptions_coprime_central_band_binomial_gcd

/-- The largest prime power not exceeding `n`, written `p^e` in the source. -/
def pe (n : ℕ) : ℕ := Nat.findGreatest IsPrimePow n

/-- The prime `p = p(n)` with `p^e = pe n`: the least prime factor of `pe n`. -/
def p (n : ℕ) : ℕ := (pe n).minFac

/-- `b(n) = n - p^e`. -/
def b (n : ℕ) : ℕ := n - pe n

/-- `B₁(n) = { C(n, k) : b(n) < k < n - b(n), gcd(n, k) = 1 }`. -/
def B₁ (n : ℕ) : Finset ℕ :=
  ((Finset.Ioo (b n) (n - b n)).filter (fun k => Nat.Coprime n k)).image (fun k => n.choose k)

theorem main :
    {n : ℕ | Odd n ∧ 2 < n ∧ ¬ IsPrimePow n ∧ (B₁ n).gcd id ≠ n * p n}.Infinite := by
  sorry

end OMA.S_odd_exceptions_coprime_central_band_binomial_gcd
