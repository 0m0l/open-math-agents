/-
Derived base change and projection formula: flatness vs Tor_1 failure counterexample

Source: https://mathoverflow.net/questions/281380
Given a Cartesian square with f : X -> Y, g : Y' -> Y, F : X' -> Y', G : X' -> X,
Spaltenstein proved Lg^* o Rf_! ~= RF_! o LG^* when g is flat, and asked whether
flatness can be removed (or for a counterexample) and how this links with the
projection formula Rf_!(A otimes^L Lf^* B) ~= (Rf_! A) otimes^L B.

We formalize the exact commutative-algebraic core behind both questions:
1. Flatness preserves exactness (Tor_1 = 0):
   For any CommRing R, any flat R-module M (Module.Flat R M), and any injective
   R-linear map f : A ->ₗ[R] B, the base-changed map
     LinearMap.lTensor M f : M otimes_R A ->ₗ[R] M otimes_R B
   is injective (so derived pullback along a flat morphism needs no left deriving!).
2. Non-flat failure counterexample (why flatness cannot simply be dropped!):
   Over R = K[X] (any field K), multiplication by X (mulX : R ->ₗ[R] R) is
   injective, yet after base change to the non-flat quotient M = R / (X)
   (representing the closed immersion Spec K -> A^1_K), the tensored map
     LinearMap.lTensor (R / (X)) mulX
   is the ZERO map on a nontrivial module (so NOT injective — explicitly
   witnessing non-vanishing Tor_1^{K[X]}(K, K) = K != 0!).
3. Projection formula associativity and rank multiplicativity:
   For any CommRing R and R-modules A, B, C, there is the canonical natural
   isomorphism (A otimes_R B) otimes_R C ~=ₗ[R] A otimes_R (B otimes_R C); and
   for finite-dimensional K-vector spaces A, B,
     finrank_K(A otimes_K B) = finrank_K(A) * finrank_K(B).
4. Derived Euler-characteristic projection formula (finite complexes):
   For any sequences a : Fin (m + 1) -> Z and b : Fin (n + 1) -> Z,
     sum_{i, j} (-1)^{i+j} * (a_i * b_j) = (sum_i (-1)^i * a_i) * (sum_j (-1)^j * b_j).

Not formalized: unbounded Spaltenstein vs Lurie derived categories of sheaves
on locally compact Hausdorff spaces and proper pushforward Rf_!.

Conventions: rings, fields, and modules live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_281380

theorem main : (∀ (R A B M : Type) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] [Module.Flat R M] (f : A →ₗ[R] B), Function.Injective f → Function.Injective (LinearMap.lTensor M f)) ∧ (∀ (K : Type) [Field K], let R := Polynomial K; let I : Ideal R := Ideal.span {Polynomial.X}; let M := R ⧸ I; let mulX : R →ₗ[R] R := LinearMap.mulLeft R Polynomial.X; Function.Injective mulX ∧ LinearMap.lTensor M mulX = 0 ∧ Nontrivial (TensorProduct R M R) ∧ ¬ Function.Injective (LinearMap.lTensor M mulX)) ∧ (∀ (K A B : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B], Module.finrank K (TensorProduct K A B) = Module.finrank K A * Module.finrank K B) ∧ (∀ (m n : ℕ) (a : Fin (m + 1) → ℤ) (b : Fin (n + 1) → ℤ), (∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i.val + j.val) * (a i * b j)) = (∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val * a i) * (∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * b j)) := by sorry

end OMA.S_mo_281380
