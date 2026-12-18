import Mathlib

/-!
# A105875: Primes for which -3 is a primitive root.

Source: https://oeis.org/A105875
Credit: @moopmopper

Comment in the entry (Jianing Song, 2026): On Artin's conjecture, the number of terms <= N is
asymptotically equivalent to (6/5)*C*primepi(N), where C = A005596 is Artin's constant.

This asymptotic is a prediction of Artin's primitive root conjecture (it follows from GRH by
Hooley's work, the factor 6/5 being the correction for -3, whose field Q(sqrt(-3)) has odd
discriminant) and is not known unconditionally. We state the unconditional asymptotic claim
made in the entry.

Conventions:
* The terms are the primes p such that -3 is a primitive root modulo p, i.e. the multiplicative
  order of -3 in `ZMod p` is p - 1. For p = 2 the residue of -3 is 1, of order 1 = p - 1, so 2
  is a term (the data start with 2); for p = 3 the residue is 0, of `orderOf` 0, so 3 is not.
* The number of terms <= N is `Nat.count IsTerm (N + 1)`; primepi(N) is `Nat.primeCounting N`.
* Artin's constant C (A005596) is the product over all primes q of (1 - 1/(q(q-1))). It is
  encoded as the value of this (convergent) infinite product via `HasProd` over `Nat.Primes`,
  quantified existentially so that no junk value of `tprod` can enter.
* Asymptotically equivalent means the ratio (number of terms <= N) / primepi(N) tends to
  (6/5)*C as N tends to infinity.
-/

namespace OMA.S_oeis_a105875

open Filter

/-- `p` is a term of A105875: `p` is prime and `-3` is a primitive root modulo `p` (its
multiplicative order in `ZMod p` is `p - 1`). -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (-3 : ZMod p) = p - 1

open Classical in
theorem main :
    ∃ C : ℝ, HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C ∧
      Tendsto (fun N : ℕ => (Nat.count IsTerm (N + 1) : ℝ) / (Nat.primeCounting N : ℝ))
        atTop (nhds (6 / 5 * C)) := by
  sorry

end OMA.S_oeis_a105875
