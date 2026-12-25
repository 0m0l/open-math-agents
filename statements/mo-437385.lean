/-
Relative automorphism groups of holomorphic Lagrangian fibrations: symplectic duality and Hartogs

Source: https://mathoverflow.net/questions/437385
For a Lagrangian fibration p : X -> B of an irreducible holomorphic symplectic
manifold over a smooth base B, the symplectic form induces an injective morphism
Omega_B -> p_* T_{X/B}, which is an isomorphism on the image B' of the smooth
locus of p. When codim(B \ B') >= 2, reflexivity extends the isomorphism to all
of B (algebraic Hartogs' lemma).

We formalize both exact algebraic ingredients:
1. Symplectic Lagrangian duality (the pointwise isomorphism Omega_B ~= T_{X/B}):
   For any finite-dimensional vector space V over a field K, any nondegenerate
   bilinear form omega : V ->ₗ[K] (V ->ₗ[K] K) (modeled on the symplectic form),
   and any Lagrangian subspace L <= V (meaning omega v w = 0 for all w in L
   iff v in L):
   - The natural restriction map psi : V ->ₗ[K] Module.Dual K L sending v |->
     (w |-> omega v w) has ker psi = L and is SURJECTIVE;
   - Hence by the First Isomorphism Theorem, (V / L) ~=ₗ[K] Module.Dual K L
     (so T_B ~= Omega_fiber, and dually Omega_B ~= T_fiber!), and
     Module.finrank K V = 2 * Module.finrank K L!
2. Algebraic Hartogs extension across codimension >= 2 in any UFD:
   For any UniqueFactorizationMonoid R (with [IsDomain R]) and any two
   non-associated primes p, q in R (cutting out a codimension-2 locus such as
   {p = q = 0}), if x in FractionRing R belongs to BOTH R[p⁻¹] and R[q⁻¹]
   (i.e., p^m * x in R and q^n * x in R for some m, n in N), then x in R
   (there exists r : R with algebraMap R (FractionRing R) r = x)!
3. Concrete A^2 = Spec K[x, y] codimension-2 extension:
   For any field K and polynomials a, b in MvPolynomial (Fin 2) K and m, n : N,
   if a * X_1^n = b * X_0^m, then there exists r with a = X_0^m * r and
   b = X_1^n * r (exact extension of regular functions on A^2 \ {(0, 0)}!).

Not formalized: reflexive sheaf pushforward on complex analytic spaces and
smooth-point existence on general singular fibers of Lagrangian fibrations.

Conventions: fields, vector spaces, and rings live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_437385

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ω : V →ₗ[K] (V →ₗ[K] K)) (L : Submodule K V), Function.Injective ω → (∀ v : V, (∀ w : L, ω v w.1 = 0) ↔ v ∈ L) → let ψ : V →ₗ[K] Module.Dual K L := L.subtype.dualMap.comp ω; LinearMap.ker ψ = L ∧ Function.Surjective ψ ∧ Module.finrank K V = 2 * Module.finrank K L) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (p q : R) (a b : R) (m n : ℕ), Prime p → Prime q → ¬ Associated p q → a * q ^ n = b * p ^ m → ∃ r : R, a = p ^ m * r ∧ b = q ^ n * r) ∧ (∀ (K : Type) [Field K] (a b : MvPolynomial (Fin 2) K) (m n : ℕ), a * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ n = b * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ m → ∃ r : MvPolynomial (Fin 2) K, a = (MvPolynomial.X 0) ^ m * r ∧ b = (MvPolynomial.X 1) ^ n * r) := by sorry

end OMA.S_mo_437385
