/-
Global algebraic functions on a proper morphism over a normal base
(Hitchin map H^0(W, O_W) -> H^0(M, O_M))

Source: https://mathoverflow.net/questions/373622
Let X be a smooth projective curve, M the moduli space of semistable Higgs
bundles, and h : M -> W the Hitchin map (proper morphism to an affine space W).
The question asks how to show that H^0(W, O_W) -> H^0(M, O_M) is bijective,
outlining a proof via U = W \ Y (codim Y >= 2), Stein finiteness/integrality
over normal U, and extending from U to W.

We formalize the exact commutative-algebra proof:
1. Normality / Stein factorization step:
   - For any integrally closed domain R and any R-subalgebra S inside
     FractionRing R such that every element of S is integral over R (in
     particular whenever S is a finite R-module, as for h_* O_M|_U on an
     affine open U_i = Spec R), we have S = R (every s in S lies in the image
     of algebraMap R (FractionRing R)).
   - Every unique factorization domain R (in particular MvPolynomial (Fin n) K)
     is integrally closed.
2. Algebraic Hartogs lemma across codimension >= 2:
   - For any UFD R (in fact any domain with IsRelPrime x y) and any relatively
     prime nonzero x, y in R, if q in FractionRing R lies in both localizations
     R[1/x] and R[1/y] (i.e., q = a / x^m = b / y^k for some a, b in R and
     m, k in N), then q lies in R (q = algebraMap R (FractionRing R) r).
   - For any field K and n >= 2, the coordinate functions X_0, X_1 in
     MvPolynomial (Fin n) K are relatively prime (IsRelPrime (X 0) (X 1)),
     yielding K[x_0,...,x_{n-1}][1/X_0] inter K[x_0,...,x_{n-1}][1/X_1] =
     K[x_0,...,x_{n-1}] inside its fraction field.
3. Global-section bijection:
   - Combining dominant pullback (injectivity of R ->+* S) with the image
     landing inside R inside FractionRing R gives a ring equivalence R ~=+* S.
4. Sharpness of codimension >= 2:
   - In dimension 1 (MvPolynomial (Fin 1) K), the element 1 / X_0 in
     FractionRing (MvPolynomial (Fin 1) K) does NOT lie in MvPolynomial (Fin 1) K
     (codimension-1 punctures admit non-extending Laurent poles).

Not formalized: properness of the Hitchin map h, connectedness/irreducibility
of generic Hitchin fibers, and codim >= 2 of the reducible-fiber locus Y.

Conventions: rings and fields live in Type; fraction fields use FractionRing R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_373622

open MvPolynomial

/-- Membership in the localization R[1/x] inside FractionRing R. -/
def inLocAway {R : Type} [CommRing R] [IsDomain R] (x : R) (q : FractionRing R) : Prop :=
  ∃ (a : R) (m : ℕ), q * algebraMap R (FractionRing R) (x ^ m) = algebraMap R (FractionRing R) a

theorem main : (∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (S : Subalgebra R (FractionRing R)), Module.Finite R S → ∀ q ∈ S, ∃ r : R, algebraMap R (FractionRing R) r = q) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (x y : R), IsRelPrime x y → x ≠ 0 → y ≠ 0 → ∀ q : FractionRing R, inLocAway x q → inLocAway y q → ∃ r : R, algebraMap R (FractionRing R) r = q) ∧ (∀ (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n), IsRelPrime (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) (X (⟨1, by omega⟩ : Fin n)) ∧ (∀ q : FractionRing (MvPolynomial (Fin n) K), inLocAway (X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) q → inLocAway (X (⟨1, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) q → ∃ r : MvPolynomial (Fin n) K, algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) r = q)) ∧ (∀ (R S : Type) [CommRing R] [IsDomain R] [CommRing S] (f : R →+* S) (g : S →+* FractionRing R), (∀ r : R, g (f r) = algebraMap R (FractionRing R) r) → Function.Injective g → (∀ s : S, ∃ r : R, algebraMap R (FractionRing R) r = g s) → Nonempty (R ≃+* S)) ∧ (∀ (K : Type) [Field K], ¬ ∃ r : MvPolynomial (Fin 1) K, algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) r = (algebraMap (MvPolynomial (Fin 1) K) (FractionRing (MvPolynomial (Fin 1) K)) (X 0))⁻¹) := by sorry

end OMA.S_mo_373622
