import Mathlib

/-!
# A323617: Primes p such that 3 is a primitive root modulo p while 243 is not.

Source: https://oeis.org/A323617
Credit: @moopmopper

Comment in the entry (Jianing Song, 2019): According to Artin's conjecture, the number of
terms <= N is roughly ((4/19)*C)*PrimePi(N), where C is Artin's constant = A005596,
PrimePi = A000720.

This asymptotic is a prediction of Artin's primitive root conjecture (it follows from GRH by the
work of Hooley and Lenstra) and is not known unconditionally. We state the unconditional
asymptotic claim made in the entry.

Conventions:
* The terms are the primes p such that 3 is a primitive root modulo p, i.e. the multiplicative
  order of 3 in `ZMod p` is p - 1, while the order of 243 in `ZMod p` is not p - 1. (The entry
  notes this is the same as: 3 is a primitive root mod p and p = 1 mod 5, as 243 = 3^5.)
  Small primes: for p = 3 the residue of 3 is 0, of `orderOf` 0, so 3 is excluded; for p = 2
  both 3 and 243 reduce to 1, of order 1 = p - 1, so 2 is excluded; the first term is 31.
* The number of terms <= N is `Nat.count IsTerm (N + 1)`; PrimePi(N) is `Nat.primeCounting N`.
* Artin's constant C (A005596) is the product over all primes q of (1 - 1/(q(q-1))). It is
  encoded as the value of this (convergent) infinite product via `HasProd` over `Nat.Primes`,
  quantified existentially so that no junk value of `tprod` can enter.
* Roughly is read in the standard way: the ratio (number of terms <= N) / PrimePi(N) tends to
  (4/19)*C as N tends to infinity.
-/

namespace OMA.S_oeis_a323617

open Filter

/-- `p` is a term of A323617: `p` is prime, `3` is a primitive root modulo `p` (its
multiplicative order in `ZMod p` is `p - 1`), and `243` is not a primitive root modulo `p`. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (3 : ZMod p) = p - 1 ∧ orderOf (243 : ZMod p) ≠ p - 1

open Classical in
theorem main :
    ∃ C : ℝ, HasProd (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))) C ∧
      Tendsto (fun N : ℕ => (Nat.count IsTerm (N + 1) : ℝ) / (Nat.primeCounting N : ℝ))
        atTop (nhds (4 / 19 * C)) := by
  sorry

end OMA.S_oeis_a323617
