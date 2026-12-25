/-
Non-reduced base locus of ample line bundles on smooth projective varieties

Source: https://mathoverflow.net/questions/336343
The question asks for examples and criteria for ample line bundles over
(possibly smooth) projective varieties whose base locus is non-reduced or
generically non-reduced, noting the curve example of a smooth curve C of
general type (g >= 2) with a point p satisfying h^0(C, 2 p) = 1.

We formalize the exact scheme-theoretic ideal-radical characterization,
the smooth-curve non-reduced base-locus example, and higher-dimensional
products/divisors:
1. Algebraic base-locus reducedness criterion:
   For any commutative ring R and defining base-locus ideal I : Ideal R,
   the base scheme Spec (R / I) is reduced iff IsReduced (R ⧸ I) iff I.IsRadical.
   (Also prove the exact equivalence IsReduced (R ⧸ I) ↔ I.IsRadical.)
2. Non-reduced principal base locus (k >= 2):
   In any integral domain R, for any nonzero nonunit f : R and any k >= 2,
   the principal base-locus ideal I = Ideal.span {f ^ k} is NOT radical
   (so Spec (R ⧸ I) is NOT reduced!), because f ^ k in I while f not in I.
   In particular, on A^1 = Spec K[x] over ANY field K, for every k >= 2,
   the base scheme V(x^k) = Spec (K[x] / (x^k)) is non-reduced (modeling
   the unique section of L = O_C(k p) vanishing to order k at p!).
3. Smooth curve of general type (g >= 2) with L = O_C(2 p):
   - L has degree 2 > 0, so L is ample on any smooth projective curve C.
   - By Riemann-Roch, h^0(2 p) - h^0(K_C - 2 p) = 2 + 1 - g = 3 - g, so
     h^0(2 p) = 1 iff h^0(K_C - 2 p) = g - 2 (in particular, for g = 2,
     h^0(2 p) = 1 iff h^0(K_C - 2 p) = 0, i.e., p is not a Weierstrass point!).
   - When h^0(L) = 1 with unique section s = f^2 (f a local uniformizer),
     the base locus is precisely V(f^2), which is strictly non-reduced!
   - By contrast, for a very ample / basepoint-free line bundle (I = top),
     R ⧸ top is trivial and hence reduced (empty base locus!).
4. Higher-dimensional generically non-reduced base locus on X x C:
   On a smooth projective product X x C (dim >= 2) with ample bundle
   L = p_1^* A tensor p_2^* O_C(k p) (A ample and basepoint-free on X, k >= 2),
   the ideal I = Ideal.span {X_0 ^ k} in MvPolynomial (Fin n) K (n >= 1) is
   NOT radical for every k >= 2, modeling a base divisor k * (X x {p}) that
   is generically non-reduced along every point of X x {p}!
5. Reduced-ideal criterion for squarefree intersections:
   For any prime element p in a commutative ring R, Ideal.span {p} IS radical
   (so a smooth reduced base divisor V(p) gives a reduced base scheme!).

Not formalized: Kodaira/Fujita-type vanishing criteria forcing reducedness
of base loci on Fano or Calabi-Yau manifolds in arbitrary dimension.

Conventions: fields and rings live in Type; base schemes use Ideal.Quotient.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_336343

open MvPolynomial

theorem main : (∀ (R : Type) [CommRing R] (I : Ideal R), IsReduced (R ⧸ I) ↔ I.IsRadical) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] (f : R) (k : ℕ), f ≠ 0 → ¬ IsUnit f → 2 ≤ k → ¬ (Ideal.span {f ^ k}).IsRadical ∧ ¬ IsReduced (R ⧸ Ideal.span {f ^ k})) ∧ (∀ (K : Type) [Field K] (k : ℕ), 2 ≤ k → ¬ IsReduced (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ k})) ∧ (∀ (g h0_2p h0_K2p : ℤ), 2 ≤ g → h0_2p - h0_K2p = 3 - g → (h0_2p = 1 ↔ h0_K2p = g - 2) ∧ (g = 2 → (h0_2p = 1 ↔ h0_K2p = 0))) ∧ (∀ (K : Type) [Field K] (n k : ℕ) (hn : 1 ≤ n), 2 ≤ k → ¬ (Ideal.span {(X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ k}).IsRadical ∧ ¬ IsReduced (MvPolynomial (Fin n) K ⧸ Ideal.span {(X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ k})) ∧ (∀ (R : Type) [CommRing R] (p : R), Prime p → (Ideal.span {p}).IsRadical ∧ IsReduced (R ⧸ Ideal.span {p})) := by sorry

end OMA.S_mo_336343
