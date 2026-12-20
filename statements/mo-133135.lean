import Mathlib.Init

/-!
For a diffeomorphism S² × M → S² × N of connected oriented closed
three-manifold products, if b₁(M) ≥ 2 the map M → N obtained by
inclusion, the diffeomorphism and projection has degree ±1. The same
applies in reverse. Here is the integral cohomology calculation.

Use Künneth and Poincaré duality. In H² of the source use the S²
coefficient and the first two free coordinates of H²(M), chosen by pairing
with two members of a basis of H¹(M). Write (a,b,c) for the pullback of
the sphere class, and (A x,B x,C x) for that of x ∈ H²(N). Surjectivity
onto these three coordinates follows from the cohomology isomorphism.
Products of base classes vanish, so their first two mixed coordinates
in H⁴ vanish. These are the two bilinear equations below.

Write the pullback of the orientation of N as d[M] + sphere · u,
so d is the degree in question. For z the base part of the pulled
back sphere class put t = ⟨z u,[M]⟩. Pairing its square with u gives
2at = 0. Taking the product with the pulled back orientation gives
ad + t = ±1. We deduce the sphere coefficient and degree are both
units and the base summand has zero sphere coordinate.
-/
namespace OMA.S_mo_133135

theorem main : ∀ (X : Type) (A B C : X → Int) (a b c d t : Int),
    (∀ i j k : Int, ∃ (n : Int) (x : X),
        n*a + A x = i ∧ n*b + B x = j ∧ n*c + C x = k) →
    (∀ x y, A x * B y + A y * B x = 0 ∧ A x * C y + A y * C x = 0) →
    2*a*t = 0 → (a*d + t = 1 ∨ a*d + t = -1) →
    (∀ x, A x = 0) ∧ (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1) := by
  sorry
end OMA.S_mo_133135
