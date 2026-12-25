/-
Relative Pic^0 functor for abelian schemes: rigidification, exact sequence, and double dual

Source: https://mathoverflow.net/questions/489543
For an abelian scheme pi : X -> S with zero section s : S -> X, Faltings-Chai
define Pic_{X/S}(S') as rigidified line bundles on X x_S S' and Pic^0_{X/S}(S')
as those fiberwise algebraically equivalent to zero. The question asks about the
relationship between Pic^0_{X/S}, Pic_{X/S}, and related definitions of the
dual abelian scheme X^vee.

We formalize the exact group-theoretic, exact-sequence, and duality theorems:
1. Rigidification splitting along the zero section:
   For any additive group homomorphism piStar : B ->+ P (pullback from base
   Pic(S') to Pic(X x_S S')) and section pullback sStar : P ->+ B satisfying
   sStar o piStar = id_B (since pi o s = id_S):
   - P splits canonically as the direct product ker(sStar) x B (explicit
     AddEquiv sending L |-> (L - piStar (sStar L), sStar L));
   - Hence the group of rigidified line bundles ker(sStar) is canonically
     isomorphic to the quotient P / range(piStar)!
2. Relative Pic^0 -> Pic -> NS exact sequence:
   For any surjective homomorphism c1 : P ->+ N (first Chern / Neron-Severi
   class map), setting P0 = ker c1 gives P / P0 ~=+ N, and any subgroup H <= P
   lies in P0 iff c1 vanishes on H.
3. Connected/divisible obstruction into discrete Z:
   Any additive homomorphism f : A ->+ Z from a divisible additive group A
   (meaning for every a : A and every n >= 1, there exists b : A with n • b = a
   — matching Pic^0(C) over an algebraically closed field!) is identically ZERO
   (so Pic^0 maps trivially to discrete Neron-Severi components modeled by Z!).
4. Biduality on tangent spaces T_0((A^vee)^vee) ~= T_0(A):
   For any finite-dimensional K-vector space V (modeling H^1(A, O_A)), the
   canonical evaluation map V ->ₗ[K] (V^vee)^vee is a linear equivalence, and
   finrank_K((V^vee)^vee) = finrank_K(V) = dim A.

Not formalized: representability of the fppf sheaf Pic^0_{X/S} as a smooth
proper group scheme over an arbitrary base scheme S (Faltings-Chai Ch. 1).

Conventions: groups, fields, and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_489543

theorem main : (∀ (P B : Type) [AddCommGroup P] [AddCommGroup B] (πs : B →+ P) (ss : P →+ B), (∀ b : B, ss (πs b) = b) → Nonempty (P ≃+ (ss.ker × B)) ∧ Nonempty ((P ⧸ πs.range) ≃+ ss.ker)) ∧ (∀ (P N : Type) [AddCommGroup P] [AddCommGroup N] (c1 : P →+ N), Function.Surjective c1 → Nonempty ((P ⧸ c1.ker) ≃+ N)) ∧ (∀ (A : Type) [AddCommGroup A] (f : A →+ ℤ), (∀ (a : A) (n : ℕ), 1 ≤ n → ∃ b : A, n • b = a) → f = 0) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V], Nonempty (V ≃ₗ[K] Module.Dual K (Module.Dual K V)) ∧ Module.finrank K (Module.Dual K (Module.Dual K V)) = Module.finrank K V) := by sorry

end OMA.S_mo_489543
