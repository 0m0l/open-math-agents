import Mathlib

/-!
# Question on globally convergent formulas for the Riemann zeta function

Source: https://mathoverflow.net/questions/425056
Credit: @xor2k

The post (MathOverflow 425056) reads, in part:
  Consider the following two formulas for ζ(s)
  ζ(s) = lim_{K→∞} ( 1/(1-2^(1-s)) Σ_{n=0}^K 1/2^(n+1) Σ_{k=0}^n binom(n,k) (-1)^k/(k+1)^s )   (1)
  [...]
  I believe the formula
  ζ(s) = lim_{K→∞} ( 1/(1-2^(1-s)) 1/2^(K+1) Σ_{n=0}^K (-1)^n/(n+1)^s Σ_{k=0}^{K-n}
    binom(K+1,K-n-k) )   (3)
  is exactly equivalent to formula (1) above for non-negative integer values of K and all s∈ℂ.
  [...]
  Question: Can the exponentiation operation in formula (2) above also be moved from the inner
  sum to the outer sum analogous to formula (3) above?
  [...]
  A formal proof of the equivalence of formulas (1) and (3) above is still of interest to me [...]

What is stated: the equivalence of formulas (1) and (3), the precise claim the post makes and
says it has no proof of yet. The explicit 'Question:' line (about formula (2)) asks whether some
rearrangement exists; it fixes no target formula, so it is not a precise claim and is not stated.

Reading choices:
* 'Exactly equivalent for non-negative integer values of K and all s' is read as: for every
  K : ℕ and every s : ℂ, the expression inside the limit of (1) equals the expression inside the
  limit of (3). This is equality term by term in K, which is stronger than (and implies) equality
  of the two limits; the post says it checked exactly this.
* Powers with complex exponent are the principal powers `Complex.cpow`; the bases 2 and k+1 are
  positive reals, so these are the usual exp(s log(k+1)) and exp((1-s) log 2).
* At the points where 2^(1-s) = 1 the common factor 1/(1-2^(1-s)) is undefined on paper; in Lean
  it is 0 there, so both sides are 0. The content of the claim is the equality of the two finite
  sums multiplying this factor, which holds for all s.
* binom is `Nat.choose`; in (3) the index K-n-k is at least 0 on the whole range k ≤ K-n.

Disclosure: the copy of the source page available to us (a dump ending April 2024) contains the
question only, no answers; whether the page has answers, accepted or not, and any later answers
were not available.

Numeric check: both sides agree to 1e-29 for 0 ≤ K < 25 at s = 2.7, 0.5+14.1i, -3, 0, -1+2i.
-/

namespace OMA.S_mo_425056

/-- The expression inside the limit of formula (1), for a given K. -/
noncomputable def formula1 (K : ℕ) (s : ℂ) : ℂ :=
  1 / (1 - (2 : ℂ) ^ (1 - s)) *
    ∑ n ∈ Finset.range (K + 1), 1 / (2 : ℂ) ^ (n + 1) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1) ^ k / ((k : ℂ) + 1) ^ s

/-- The expression inside the limit of formula (3), for a given K. -/
noncomputable def formula3 (K : ℕ) (s : ℂ) : ℂ :=
  1 / (1 - (2 : ℂ) ^ (1 - s)) * (1 / (2 : ℂ) ^ (K + 1)) *
    ∑ n ∈ Finset.range (K + 1), (-1) ^ n / ((n : ℂ) + 1) ^ s *
      ∑ k ∈ Finset.range (K - n + 1), ((K + 1).choose (K - n - k) : ℂ)

/-- Formulas (1) and (3) agree for every non-negative integer K and every complex s. -/
theorem main : ∀ (K : ℕ) (s : ℂ), formula1 K s = formula3 K s := by
  sorry

end OMA.S_mo_425056
