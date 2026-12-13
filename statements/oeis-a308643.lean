import Mathlib

/-!
# OEIS A308643: odd squarefree composite multiples of their prime-factor sum

Source: https://oeis.org/A308643

Robert Israel observes that this sequence includes `p*q*r` when `p` and `q` are distinct
odd primes and `r = (p-1)*(q-1)-1` is prime. He also notes that Dickson's conjecture
implies infinitely many terms of this form for each odd prime `p`.

Formalization notes:
* Membership uses the finite set of prime factors of `k`. Because `k` is squarefree,
  their sum equals the sum of the prime factors counted with multiplicity.
* `third p q` uses natural subtraction. For the distinct odd primes in the claim,
  the subtractions are exact.
* Dickson's conjecture is stated for finite families of positive-slope integer linear
  forms in one variable. Admissibility means that for every prime some input avoids
  divisibility by that prime in all forms. Infinitely many natural inputs must give
  prime values simultaneously.
* The infinitude conclusion counts distinct products for each fixed odd prime `p`.
-/

namespace OMA.S_oeis_a308643

def IsTerm (k : ℕ) : Prop :=
  Odd k ∧ Squarefree k ∧ 1 < k ∧ ¬ k.Prime ∧ (∑ p ∈ k.primeFactors, p) ∣ k

def third (p q : ℕ) : ℕ := (p - 1) * (q - 1) - 1

def family (p : ℕ) : Set ℕ :=
  {k | ∃ q : ℕ, q.Prime ∧ Odd q ∧ p ≠ q ∧ (third p q).Prime ∧
    k = p * q * third p q ∧ IsTerm k}

def Dickson : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℕ) (b : Fin m → ℤ),
    (∀ i, 0 < a i) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℕ, ∀ i,
      ¬ (ℓ : ℤ) ∣ (a i : ℤ) * (x : ℤ) + b i) →
    {x : ℕ | ∀ i, (((a i : ℤ) * (x : ℤ) + b i).toNat).Prime}.Infinite

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
      (third p q).Prime → IsTerm (p * q * third p q)) ∧
    (Dickson → ∀ p : ℕ, p.Prime → Odd p → (family p).Infinite) := by
  sorry

end OMA.S_oeis_a308643
