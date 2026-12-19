import Mathlib

/-!
# A323577: Primes p such that 2 is a primitive root modulo p while 2048 is not.

Source: https://oeis.org/A323577
Credit: @moopmopper

Comment in the entry (Jianing Song, 2019): According to Artin's conjecture, the number of
terms <= N is roughly ((10/109)*C)*PrimePi(N), where C is Artin's constant = A005596,
PrimePi = A000720.

This asymptotic is a prediction of Artin's primitive root conjecture (it follows from GRH by the
work of Hooley and Lenstra) and is not known unconditionally. We state the unconditional
asymptotic claim made in the entry.

Conventions:
* The terms are the primes p such that 2 is a primitive root modulo p, i.e. the multiplicative
  order of 2 in `ZMod p` is p - 1, while the order of 2048 in `ZMod p` is not p - 1. (The entry
  notes this is the same as: 2 is a primitive root mod p and p = 1 mod 11, as 2048 = 2^11.)
  For p = 2 the residue of 2 is 0, whose `orderOf` is 0, so 2 is correctly excluded.
* The number of terms <= N is `Nat.count IsTerm (N + 1)`; PrimePi(N) is `Nat.primeCounting N`.
* Artin's constant C (A005596) is the product over all primes q of (1 - 1/(q(q-1))). It is
  encoded as the value of this (convergent) infinite product via `HasProd` over `Nat.Primes`,
  quantified existentially so that no junk value of `tprod` can enter.
* Roughly is read in the standard way: the ratio (number of terms <= N) / PrimePi(N) tends to
  (10/109)*C as N tends to infinity.
-/

namespace OMA.S_oeis_a323577

open Filter

/-- `p` is a term of A323577: `p` is prime, `2` is a primitive root modulo `p` (its
multiplicative order in `ZMod p` is `p - 1`), and `2048` is not a primitive root modulo `p`. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (2 : ZMod p) = p - 1 ∧ orderOf (2048 : ZMod p) ≠ p - 1

open Classical in
theorem main :
    ∃ C : ℝ, HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C ∧
      Tendsto (fun N : ℕ => (Nat.count IsTerm (N + 1) : ℝ) / (Nat.primeCounting N : ℝ))
        atTop (nhds (10 / 109 * C)) := by
  sorry

end OMA.S_oeis_a323577
