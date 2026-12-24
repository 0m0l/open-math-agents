import Mathlib

/-!
# Carmichael numbers with gcd(p - 1, q - 1) = 2 for every two prime factors

Source: https://lefttosolve.com/p/are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118
(the Conjecture of this accepted community proposal, posed by MingKai Su; reference for Carmichael
numbers: https://oeis.org/A002997)

Let n = p_1 p_2 ⋯ p_k (k ≥ 3) be a Carmichael number, that is, a squarefree odd composite
integer with prime factors p_1 < p_2 < ⋯ < p_k such that p_i - 1 ∣ n - 1 for every i.

Conjecture. If gcd(p_i - 1, p_j - 1) = 2 for all i ≠ j, then n = 561 = 3 · 11 · 17 or
n = 6601 = 7 · 23 · 41.

The title asks: are 561 and 6601 the only Carmichael numbers with gcd(p - 1, q - 1) = 2 for all
pairs of prime factors? The source adds that a counterexample is another such Carmichael number,
and a positive answer is a proof for every k ≥ 3.

Conventions:
- The question is yes/no; main states the affirmative, which is what the source conjectures.
- main is the Conjecture as stated, an implication: every Carmichael number with the gcd condition
  is 561 or 6601. It does not also assert that 561 and 6601 satisfy the hypotheses (they do, as the
  source checks: their p - 1 are 2, 10, 16 and 6, 22, 40).
- n ranges over ℕ. A Carmichael number is taken with the source's own definition (Korselt's
  criterion), see IsCarmichael: Mathlib's Squarefree and Odd, composite meaning 1 < n and n not
  prime, and p - 1 ∣ n - 1 for every prime factor p of n.
- The prime factors p_1 < ⋯ < p_k are the elements of n.primeFactors (Nat.primeFactors), so
  k = n.primeFactors.card, and n is their product because n is squarefree. Their order by size plays
  no role: for all i ≠ j becomes for all distinct p, q in n.primeFactors.
- p - 1, q - 1 and n - 1 are natural-number subtractions; they are exact since every prime is at
  least 2 and n > 1. gcd is Nat.gcd.
- The source's k ≥ 3 is kept as the hypothesis 3 ≤ n.primeFactors.card. It already follows from
  the definition (for n = p q with p < q, q - 1 ∣ n - 1 = p (q - 1) + (p - 1) would force
  q - 1 ∣ p - 1), so it neither weakens nor strengthens the claim.

Not stated here: the source's remark that, with d_i = (p_i - 1)/2, the condition says the d_i are
pairwise coprime and then 2 d_1 d_2 ⋯ d_k ∣ n - 1 (an equivalent reformulation and a consequence,
not part of the conjecture), and its numerical evidence (no other example below 10^9).

Credit: @cenyejinxi
-/

namespace OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

/-- A Carmichael number in the source's definition: a squarefree odd composite natural number `n`
such that `p - 1 ∣ n - 1` for every prime factor `p` of `n` (Korselt's criterion). -/
def IsCarmichael (n : ℕ) : Prop :=
  Squarefree n ∧ Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1

theorem main :
    ∀ n : ℕ, IsCarmichael n → 3 ≤ n.primeFactors.card →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) = 2) →
      n = 561 ∨ n = 6601 := by
  sorry

end OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118
