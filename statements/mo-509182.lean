import Mathlib

/-!
# Two conventions for the star condition of a dual pairing of Hopf star-algebras
Source: https://mathoverflow.net/questions/509182
For a Hopf star-algebra B over the complex numbers (comultiplication and counit commute with star)
and a bilinear pairing `phi` from A times B to the complex numbers satisfying the standard condition
`phi (a*, b) = conj (phi (a, S(b)*))`, the alternative condition
`phi (a*, b) = conj (phi (a, S(b*)))` holds for all `a, b` if and only if `S^2 = id` on `B`,
provided the pairing separates the points of B (non-degenerate on the B side).
So for Hopf algebras with `S^2 != id` the alternative convention is incompatible with the
standard one for any non-degenerate pairing, which is the reason for the standard convention.
-/

namespace OMA.S_mo_509182

open HopfAlgebra Coalgebra

theorem main : ∀ (A B : Type) [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
    [Ring B] [HopfAlgebra ℂ B] [StarRing B] [StarModule ℂ B],
    (∀ b : B, comul (R := ℂ) (star b) = star (comul (R := ℂ) b)) →
    (∀ b : B, counit (R := ℂ) (star b) = star (counit (R := ℂ) b)) →
    ∀ (φ : A →ₗ[ℂ] B →ₗ[ℂ] ℂ),
    (∀ (a : A) (b : B), φ (star a) b = star (φ a (star (antipode ℂ b)))) →
    (∀ b : B, (∀ a : A, φ a b = 0) → b = 0) →
    ((∀ (a : A) (b : B), φ (star a) b = star (φ a (antipode ℂ (star b)))) ↔
      ∀ b : B, antipode ℂ (antipode ℂ b) = b) := by
  sorry

end OMA.S_mo_509182
