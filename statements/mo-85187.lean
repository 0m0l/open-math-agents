import Mathlib.Tactic.Ring

namespace OMA.S_mo_85187

/-- Short Weierstrass cubic f_{A,B}(x) = x^3 + A x + B and its derivative f'_{A,B}(x) = 3 x^2 + A. -/
def cubicVal (A B x : Int) : Int := x * x * x + A * x + B
def cubicDeriv (A x : Int) : Int := 3 * x * x + A

/-- Reduced discriminant 4 A^3 + 27 B^2, full Weierstrass discriminant Delta = -16(4 A^3 + 27 B^2),
    and c4 = -48 A. -/
def redDisc (A B : Int) : Int := 4 * A * A * A + 27 * B * B
def weierstrassDisc (A B : Int) : Int := -16 * redDisc A B
def weierstrassC4 (A : Int) : Int := -48 * A

/-- Constructive primality predicate on Nat. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Repeatedly divide n by p while p | n (terminates by fuel = n). -/
def stripPrimeAux (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    if 2 ≤ p ∧ n ≠ 0 ∧ n % p = 0 then
      stripPrimeAux p fuel (n / p)
    else
      n

/-- S-free part of n with respect to a single prime p (polynomial-time trial division, no factoring). -/
def stripPrime (p n : Nat) : Nat := stripPrimeAux p n n

/-- S-free part of n with respect to a finite list of places S: n is S-smooth iff stripPrimes S n = 1. -/
def stripPrimes (S : List Nat) (n : Nat) : Nat :=
  S.foldl (fun acc p => stripPrime p acc) n

/-- Algorithmic criterion for good reduction of a curve outside a finite set of primes S:
    (1) Exact Bezout discriminant identity: any singular point on the mod-m reduction of
        y^2 = x^3 + A x + B forces m | (4 A^3 + 27 B^2);
    (2) Weierstrass scaling covariance: scaling (A, B) -> (u^4 A, u^6 B) scales Delta by u^12
        and preserves the j-invariant ratio c4^3 / Delta;
    (3) Polynomial-time S-smoothness decision algorithm stripPrimes (without factoring |Delta|):
        - stripPrimes S n divides n;
        - for n != 0 and all p in S with p >= 2, no p in S divides stripPrimes S n;
        - Soundness: if all p in S are prime and stripPrimes S n = 1, then every prime q | n
          lies in S (no bad prime outside S);
        - Completeness: stripPrimes S 1 = 1, and if all r in S are prime, p in S, and
          stripPrimes S n = 1, then stripPrimes S (p * n) = 1;
    (4) Concrete test on E : y^2 = x^3 - x (|Delta| = 64): good reduction outside S = {2}
        and bad reduction outside S = {3, 5}. -/
theorem main :
    (∀ A B x : Int,
      (27 * B - 18 * A * x) * cubicVal A B x +
      (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B) ∧
    (∀ A B x m : Int,
      m ∣ cubicVal A B x → m ∣ cubicDeriv A x → m ∣ redDisc A B) ∧
    (∀ A B u : Int,
      weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
      (weierstrassC4 (u ^ 4 * A)) ^ 3 * weierstrassDisc A B =
        (weierstrassC4 A) ^ 3 * weierstrassDisc (u ^ 4 * A) (u ^ 6 * B)) ∧
    (∀ (S : List Nat) (n : Nat), stripPrimes S n ∣ n) ∧
    (∀ (S : List Nat) (n : Nat), n ≠ 0 → (∀ p ∈ S, 2 ≤ p) →
      ∀ p ∈ S, ¬ (p ∣ stripPrimes S n)) ∧
    (∀ (S : List Nat) (n q : Nat),
      (∀ p ∈ S, IsPrimeNat p) →
      IsPrimeNat q →
      q ∣ n →
      stripPrimes S n = 1 →
      q ∈ S) ∧
    (∀ S : List Nat, stripPrimes S 1 = 1) ∧
    (∀ (S : List Nat) (p n : Nat),
      p ∈ S → (∀ r ∈ S, IsPrimeNat r) → stripPrimes S n = 1 → stripPrimes S (p * n) = 1) ∧
    (weierstrassDisc (-1) 0 = 64 ∧
      stripPrimes [2] 64 = 1 ∧
      stripPrimes [3, 5] 64 = 64) := by
  sorry

end OMA.S_mo_85187
