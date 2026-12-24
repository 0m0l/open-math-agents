import Mathlib

/-!
# Formal smoothness lifting over Henselian and adically complete pairs

Source: https://mathoverflow.net/q/464465 (question body).

In the question body, the author asks: given a Henselian pair `(A, I)` over a commutative ring `R`
and a smooth `R`-scheme `X`, is the reduction map `X(A) → X(A/I)` surjective? The author notes
that this is known when `X` is affine (or quasi-projective), or when `(A, I)` is a Henselian local
ring, and asks about the general case.

We formalize four core positive cases of this lifting phenomenon (in pure commutative algebra,
using Mathlib's `HenselianRing`, `IsAdicComplete`, and `Algebra.FormallySmooth`):
1. **Standard étale affine schemes over an arbitrary Henselian pair:** for any `HenselianRing A I`
   over `R`, any monic polynomial `p : Polynomial R`, and any `h : Polynomial R`, every
   `R`-algebra homomorphism `f₀ : Localization.Away (AdjoinRoot.mk p h) →ₐ[R] A ⧸ I` such that
   `f₀ (algebraMap _ _ (AdjoinRoot.mk p (Polynomial.derivative p)))` is a unit lifts to an
   `R`-algebra homomorphism `f : Localization.Away (AdjoinRoot.mk p h) →ₐ[R] A` with
   `(Ideal.Quotient.mkₐ R I).comp f = f₀`.
2. **Arbitrary affine formally smooth schemes over an `I`-adically complete pair (which is a
   Henselian pair):** for any `IsAdicComplete I A` and any `Algebra.FormallySmooth R S`, the
   reduction map `(Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] A) → (S →ₐ[R] A ⧸ I)` is surjective
   (and `HenselianRing A I` holds).
3. **Arbitrary affine formally smooth schemes over a nilpotent thickening:** if `IsNilpotent I` and
   `Algebra.FormallySmooth R S`, then `(Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] A) → (S →ₐ[R] A ⧸ I)`
   is surjective.
4. **Projective space (a non-affine smooth scheme) over an arbitrary Henselian pair:** for any
   `HenselianRing A I` and any `n : ℕ`, every unimodular tuple `v : Fin (n + 1) → A ⧸ I` (generating
   `⊤`) lifts to a unimodular tuple `w : Fin (n + 1) → A` generating `⊤` with
   `Ideal.Quotient.mk I (w i) = v i`.

We also include the sharpness witness that `ℤ` with `I = Ideal.span {5}` fails simple-root lifting
for `X^2 + 1`.

We do not formalize non-quasi-separated schemes or the general non-affine smooth scheme theorem
(Proposition 6.1.1 / Prop A.0.4 referenced in the comments).

Credit: @yhay81
-/

namespace OMA.S_mo_464465

universe u

theorem main : ∀ (R : Type u) [CommRing R], (∀ (A : Type u) [CommRing A] [Algebra R A] (I : Ideal A) [HenselianRing A I] (p h : Polynomial R), p.Monic → ∀ (f₀ : Localization.Away (AdjoinRoot.mk p h) →ₐ[R] A ⧸ I), IsUnit (f₀ (algebraMap (AdjoinRoot p) (Localization.Away (AdjoinRoot.mk p h)) (AdjoinRoot.mk p (Polynomial.derivative p)))) → ∃ f : Localization.Away (AdjoinRoot.mk p h) →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp f = f₀) ∧ (∀ (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] (I : Ideal A) [IsAdicComplete I A] [Algebra.FormallySmooth R S], HenselianRing A I ∧ Function.Surjective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] A) → (S →ₐ[R] A ⧸ I))) ∧ (∀ (A S : Type u) [CommRing A] [CommRing S] [Algebra R A] [Algebra R S] (I : Ideal A), IsNilpotent I → Algebra.FormallySmooth R S → Function.Surjective ((Ideal.Quotient.mkₐ R I).comp : (S →ₐ[R] A) → (S →ₐ[R] A ⧸ I))) ∧ (∀ (A : Type u) [CommRing A] (I : Ideal A) [HenselianRing A I] (n : ℕ) (v : Fin (n + 1) → A ⧸ I), Ideal.span (Set.range v) = ⊤ → ∃ w : Fin (n + 1) → A, (∀ i, Ideal.Quotient.mk I (w i) = v i) ∧ Ideal.span (Set.range w) = ⊤) ∧ (∃ (f : Polynomial ℤ), f.Monic ∧ ∃ a₀ : ℤ, f.eval a₀ ∈ Ideal.span ({5} : Set ℤ) ∧ IsUnit (Ideal.Quotient.mk (Ideal.span ({5} : Set ℤ)) (f.derivative.eval a₀)) ∧ ¬ ∃ a : ℤ, f.IsRoot a) := by sorry

end OMA.S_mo_464465
