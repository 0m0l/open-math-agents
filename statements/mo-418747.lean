import Mathlib

/-!
# Closed ideals of C*-ternary rings satisfy [M, I, M] ⊆ I
Source: https://mathoverflow.net/questions/418747

The asker reads Abadie and Ferraro, Applications of ternary rings to C*-algebras. There a
subspace I of a C*-ternary ring M is an ideal when [I,M,M] + [M,M,I] ⊆ I, and the paper asserts
without proof that a closed ideal also satisfies [M,I,M] ⊆ I. The asker cannot see why and asks
for a proof.

By Zettl's representation theorem (H. Zettl, A characterization of ternary rings of operators,
Adv. Math. 48 (1983)), every C*-ternary ring is isometrically isomorphic, as a ternary ring, to the
direct sum of a ternary ring of operators (product x y* z) and an anti-ternary ring of operators
(product - x y* z). Equivalently: to a closed subspace M of a C*-algebra A which is closed under the
product [x,y,z] = x y* z s, where s is a central self-adjoint element of A with s^2 = 1
(take A = A1 ⊕ A2 and s = (1, -1); s = 1 gives ternary rings of operators).

We prove the claim in this form, for every C*-algebra A, every such s and every such M: if I ⊆ M is
a closed subspace with [I,M,M] ⊆ I and [M,M,I] ⊆ I, then [M,I,M] ⊆ I. So the fact stated in the
paper is true.

Proof idea: for y in I put a = y* y. Then x a^2 lies in I for every x in M, hence so does
x (1 - (1 - c a^2)^n); and (1 - c a^2)^n y* tends to 0 in norm by the continuous functional
calculus and the C*-identity, so x y* z s is a limit of elements of I.
-/

namespace OMA.S_mo_418747

universe u

theorem main : ∀ (A : Type u) [CStarAlgebra A] (s : A), IsSelfAdjoint s →
    (∀ b : A, s * b = b * s) → s * s = 1 →
    ∀ (M I : Submodule ℂ A), IsClosed (M : Set A) →
    (∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x * star y * z * s ∈ M) →
    I ≤ M → IsClosed (I : Set A) →
    (∀ x ∈ I, ∀ y ∈ M, ∀ z ∈ M, x * star y * z * s ∈ I) →
    (∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ I, x * star y * z * s ∈ I) →
    ∀ x ∈ M, ∀ y ∈ I, ∀ z ∈ M, x * star y * z * s ∈ I := by
  sorry

end OMA.S_mo_418747
