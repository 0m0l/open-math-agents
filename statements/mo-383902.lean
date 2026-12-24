import Mathlib

/-!
# Formal Completion Invariance Away from a Divisor and Affine Curve Completions

Source: https://mathoverflow.net/questions/383902 (question body noting that
blowing up a point not on an ample divisor `D` yields distinct varieties with
isomorphic formal completions along `D`; comment `[5]` noting that the formal
completion of any smooth curve at any smooth point gives the same formal ring).

This statement formalizes four exact commutative-algebraic pillars directly
from the question and comment `[5]`:

1. **Comaximality with nilpotent thickenings (`I^n + (f) = R`):**
   for any commutative ring `R`, ideal `I`, element `f : R`, and `n : ℕ`, if
   `I ⊔ Ideal.span {f} = ⊤` (i.e., `D(f)` contains `V(I)`), then
   `I ^ n ⊔ Ideal.span {f} = ⊤`.
2. **Invariance of every thickening `R / I^n` under inverting `f`:**
   if `I ⊔ Ideal.span {f} = ⊤`, then for every `n : ℕ`, the residue class of `f`
   in `R ⧸ I ^ n` is a **unit** — so modifying the ambient scheme outside `V(I)`
   (such as blowing up a point not on `D`!) leaves every thickening `R ⧸ I ^ n`
   unchanged!
3. **Chinese Remainder splitting for disjoint loci (`I ⊔ J = ⊤`):**
   if `I ⊔ J = ⊤`, then for every `n : ℕ`, `I ^ n ⊔ J = ⊤`,
   `I ^ n ⊓ J = I ^ n * J`, and the canonical map
   `R ⧸ (I ^ n ⊓ J) → (R ⧸ I ^ n) × (R ⧸ J)` is bijective!
4. **Translation isomorphism of curve thickenings (`comment [5]`):**
   for any commutative ring `R`, `a : R`, and `n : ℕ`, translating `X ↦ X + a`
   induces a ring isomorphism
   `R[X] ⧸ (X ^ n) ≃+* R[X] ⧸ ((X - a) ^ n)` — so the formal completions of
   `𝔸¹_R` at `0` and at `a` are isomorphic!

What is not formalized: Grothendieck formal schemes, blowing up schemes at
closed points, or Nakai-Moishezon ampleness criteria.

Credit: @yhay81
-/

namespace OMA.S_mo_383902

theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R) (f : R),
      I ⊔ Ideal.span {f} = ⊤ →
      ∀ n : ℕ, I ^ n ⊔ Ideal.span {f} = ⊤) ∧
    (∀ (R : Type) [CommRing R] (I : Ideal R) (f : R),
      I ⊔ Ideal.span {f} = ⊤ →
      ∀ n : ℕ, IsUnit (Ideal.Quotient.mk (I ^ n) f)) ∧
    (∀ (R : Type) [CommRing R] (I J : Ideal R),
      I ⊔ J = ⊤ →
      ∀ n : ℕ, I ^ n ⊔ J = ⊤ ∧ I ^ n ⊓ J = I ^ n * J ∧
        Function.Bijective (fun x : R ⧸ (I ^ n ⊓ J) ↦
          (Ideal.Quotient.factor inf_le_left x, Ideal.Quotient.factor inf_le_right x))) ∧
    (∀ (R : Type) [CommRing R] (a : R) (n : ℕ),
      Nonempty ((Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n}) ≃+*
        (Polynomial R ⧸ Ideal.span {((Polynomial.X : Polynomial R) - Polynomial.C a) ^ n}))) := by
  sorry

end OMA.S_mo_383902
