import Mathlib

/-!
# A103363: Reduced denominators of the fraction of primes < 10^n that are full reptend primes.

Source: https://oeis.org/A103363
Credit: @moopmopper

Comment in the entry: A103362/A103363 is conjectured to approach Artin's constant A005596.

This is a consequence of Artin's primitive root conjecture for the base 10 (known under GRH by
Hooley's work; for 10 no correction factor arises) and is not known unconditionally. We state
the unconditional claim made in the entry.

Conventions:
* A103362(n)/A103363(n) is the fraction (number of full reptend primes < 10^n) / (number of
  primes < 10^n), n >= 1. The limit does not depend on the reduction to lowest terms, so the
  statement uses the unreduced ratio of the two counts.
* A full reptend prime (A001913) is a prime p such that 10 is a primitive root modulo p, i.e.
  the multiplicative order of 10 in `ZMod p` is p - 1 (then 1/p has decimal period p - 1). For
  p = 2, 5 the residue of 10 is 0, of `orderOf` 0, and for p = 3 it is 1, of order 1, so these
  are correctly excluded; the first full reptend prime is 7.
* Counts of p < 10^n are `Nat.count _ (10 ^ n)`.
* Artin's constant C (A005596) is the product over all primes q of (1 - 1/(q(q-1))), encoded as
  the value of this (convergent) infinite product via `HasProd` over `Nat.Primes`, quantified
  existentially so that no junk value of `tprod` can enter.
* Approach is read as convergence: the ratio tends to C as n tends to infinity.
-/

namespace OMA.S_oeis_a103363

open Filter

/-- `p` is a full reptend prime: `p` is prime and `10` is a primitive root modulo `p`. -/
def IsFullReptend (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (10 : ZMod p) = p - 1

open Classical in
theorem main :
    ∃ C : ℝ, HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C ∧
      Tendsto (fun n : ℕ =>
          (Nat.count IsFullReptend (10 ^ n) : ℝ) / (Nat.count Nat.Prime (10 ^ n) : ℝ))
        atTop (nhds C) := by
  sorry

end OMA.S_oeis_a103363
