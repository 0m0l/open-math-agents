import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Logic.ExistsUnique

/-!
Source: https://mathoverflow.net/questions/116540
Credit: @Kay0k1

Affine-line chart of the length d Quot problem on the projective line.
On the locus with support away from infinity, take the tautological
quotient of sections M (locally free of rank d) and its endomorphism T
from multiplication by the affine coordinate. The one-step presentation
over R[X] has both terms M[X] and differential X id - T.

We prove the stronger unique division property, coefficientwise over
any commutative base ring, without a freeness hypothesis. Each polynomial
has a unique expression c + (X id - T) g. Thus the differential is
injective and the quotient is M with X acting by T. The decomposition
commutes with every intertwining map. The result gives the algebraic
resolution on this chart; it does not construct the Quot scheme or a
global resolution in arbitrary dimension.
-/

namespace OMA.S_mo_116540

def FiniteCoeffs {M : Type} [Zero M] (f : ℕ → M) : Prop :=
  ∃ d : ℕ, ∀ n, d ≤ n → f n = 0

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Division (T : M →ₗ[R] M) (f : ℕ → M) (p : M × (ℕ → M)) : Prop :=
  FiniteCoeffs p.2 ∧ f 0 = p.1 - T (p.2 0) ∧
    ∀ n, f (n+1) = p.2 n - T (p.2 (n+1))

theorem main :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (T : M →ₗ[R] M) (f : ℕ → M), FiniteCoeffs f →
      (∃! p, Division T f p) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] (S : N →ₗ[R] N)
        (u : M →ₗ[R] N), (∀ x, u (T x) = S (u x)) →
        ∀ p, Division T f p → Division S (u ∘ f) (u p.1, u ∘ p.2) := by
  sorry

end OMA.S_mo_116540
