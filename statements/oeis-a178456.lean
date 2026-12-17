import Mathlib

/-!
# A178456: Primes p such that p-1 or p+1 has more than two distinct prime divisors

Source: https://oeis.org/A178456
Credit: @Jakeybakeypants

The sequence begins 29, 31, 41, 43, 59, 61, 67, 71, ...

The OEIS entry (comment by the author) says: denote by `A(x)`, `t(x)`, `T(x)`
the counting functions of this sequence, of the twin primes in this sequence,
and of all twin primes, correspondingly.  In supposition of the infinitude of
twin primes, the very plausible conjectures are:
(1) for `x` tending to infinity, `t(x) ~ T(x)`, and
(2) for `x >= 31`, `t(x)/A(x) > T(x)/pi(x)`.

Here a twin prime is a prime `p` such that `p - 2` or `p + 2` is prime, and
the counting functions count terms `<= x`.  All four functions are constant
between consecutive integers, so it suffices to let `x` range over the
natural numbers.  Statement (1) is expressed as `t(x)/T(x) -> 1`.
-/

namespace OMA.S_oeis_a178456

open Filter

/-- Membership in A178456. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ (2 < (p - 1).primeFactors.card ∨ 2 < (p + 1).primeFactors.card)

/-- `p` is a twin prime: `p` is prime and `p - 2` or `p + 2` is prime. -/
def IsTwin (p : ℕ) : Prop :=
  p.Prime ∧ ((2 ≤ p ∧ (p - 2).Prime) ∨ (p + 2).Prime)

/-- Counting function of A178456. -/
noncomputable def A (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ InSeq p}

/-- Counting function of the twin primes that belong to A178456. -/
noncomputable def t (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ InSeq p ∧ IsTwin p}

/-- Counting function of all twin primes. -/
noncomputable def T (x : ℕ) : ℕ := Set.ncard {p : ℕ | p ≤ x ∧ IsTwin p}

/-- If there are infinitely many twin primes, then `t(x) ~ T(x)` and
`t(x)/A(x) > T(x)/pi(x)` for all `x ≥ 31`. -/
theorem main :
    Set.Infinite {p : ℕ | IsTwin p} →
      Tendsto (fun x : ℕ => (t x : ℝ) / (T x : ℝ)) atTop (nhds 1) ∧
      ∀ x : ℕ, 31 ≤ x →
        (T x : ℝ) / (Nat.primeCounting x : ℝ) < (t x : ℝ) / (A x : ℝ) := by
  sorry

end OMA.S_oeis_a178456
