import Mathlib

/-!
# Quotient Cohen-Macaulay ring and associated primes

Source: https://mathoverflow.net/questions/419314
Credit: @Andyi955

MathOverflow question 419314 asks:
Does there exist a (local) Cohen-Macaulay Noetherian ring `(R, m)` with some `p ∈ Ass R` so that
`R / p` is not Cohen-Macaulay? And in particular, does there exist a Cohen-Macaulay affine ring
`R = k[x_1, ..., x_n] / I` (where `k` is a field and `I` is an ideal of `k[x_1, ..., x_n]`) with
some `p ∈ Ass R` so that `R / p` is not Cohen-Macaulay?

## Encoding

* `IsCohenMacaulayLocalRing R`: `R` is a commutative Noetherian local ring admitting an
  `R`-regular sequence (`RingTheory.Sequence.IsRegular R rs`) whose length equals `ringKrullDim R`.
  In a Noetherian local ring, `ringKrullDim R` is finite, any `R`-regular sequence satisfies
  `Ideal.ofList rs ≠ ⊤` (hence every element lies in the maximal ideal) and
  `rs.length ≤ ringKrullDim R`, so this condition is equivalent to `depth(R) = dim(R)`.
* `IsCohenMacaulayRing R`: `R` is a commutative Noetherian ring whose localization
  `Localization.AtPrime P` is a Cohen-Macaulay local ring for every prime ideal `P` of `R`.
* `associatedPrimes R R` is Mathlib's set of associated primes `Ass(R)` of `R` as an `R`-module.
* `main` asserts the affirmative answer to both parts of the question: both in the local case and
  in the affine `k`-algebra case.
-/

namespace OMA.S_mo_419314

/-- A commutative ring `R` is a Cohen-Macaulay local ring if it is Noetherian and local and admits
an `R`-regular sequence whose length equals `ringKrullDim R`. -/
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsLocalRing R ∧
    ∃ rs : List R,
      RingTheory.Sequence.IsRegular R rs ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim R

/-- A commutative ring `R` is Cohen-Macaulay if it is Noetherian and its localization at every
prime ideal is a Cohen-Macaulay local ring. -/
def IsCohenMacaulayRing (R : Type*) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (P : Ideal R) [P.IsPrime], IsCohenMacaulayLocalRing (Localization.AtPrime P)

/-- **MathOverflow 419314**:
1. There exists a Cohen-Macaulay Noetherian local ring `R` and an associated prime `p ∈ Ass(R)`
   such that `R ⧸ p` is not a Cohen-Macaulay local ring.
2. There exists a field `k`, a natural number `n`, an ideal `I` of `k[x_1, ..., x_n]`, and an
   associated prime `p ∈ Ass(R)` of the affine ring `R = k[x_1, ..., x_n] / I` such that `R` is
   Cohen-Macaulay while `R ⧸ p` is not Cohen-Macaulay. -/
theorem main :
    (∃ (R : Type) (_ : CommRing R) (p : Ideal R),
      IsCohenMacaulayLocalRing R ∧
      p ∈ associatedPrimes R R ∧
      ¬ IsCohenMacaulayLocalRing (R ⧸ p)) ∧
    (∃ (k : Type) (_ : Field k) (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
        (p : Ideal (MvPolynomial (Fin n) k ⧸ I)),
      IsCohenMacaulayRing (MvPolynomial (Fin n) k ⧸ I) ∧
      p ∈ associatedPrimes (MvPolynomial (Fin n) k ⧸ I) (MvPolynomial (Fin n) k ⧸ I) ∧
      ¬ IsCohenMacaulayRing ((MvPolynomial (Fin n) k ⧸ I) ⧸ p)) := by
  sorry

end OMA.S_mo_419314
