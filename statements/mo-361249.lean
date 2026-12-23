import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General construction of enveloping C*-algebra, left/right-regular representation, etc

Source: https://mathoverflow.net/questions/361249
Credit: @yhay81

The question asks about unified constructions of left and right regular representations across
groups, crossed products, groupoids, and Fell bundles. In the fundamental finite-group case on
`ℓ²(G) = EuclideanSpace ℂ G`, we formalize that the left and right regular actions
`(L g f)(x) = f(g⁻¹ * x)` and `(R g f)(x) = f(x * g)` define unitary representations
`L, R : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G)` that preserve the inner product
`⟪·, ·⟫_ℂ` and commute with each other (`L g (R h f) = R h (L g f)`).
-/

namespace OMA.S_mo_361249

open scoped InnerProductSpace

theorem main :
    ∀ (G : Type) [Group G] [Fintype G],
      ∃ (L R : G →* (EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G)),
        (∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (L g f) x = f (g⁻¹ * x)) ∧
        (∀ (g : G) (f : EuclideanSpace ℂ G) (x : G), (R g f) x = f (x * g)) ∧
        (∀ (g : G) (f₁ f₂ : EuclideanSpace ℂ G),
          ⟪L g f₁, L g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ ∧ ⟪R g f₁, R g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ) ∧
        (∀ (g h : G) (f : EuclideanSpace ℂ G), L g (R h f) = R h (L g f)) := by
  sorry

end OMA.S_mo_361249
