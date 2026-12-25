import Mathlib

/-!
Source: https://mathoverflow.net/questions/52018
Credit: @Kay0k1

Opposite-algebra mechanism at the level of coefficient sets: flipping left and right tests gives a homeomorphism for finite simultaneous approximation neighborhoods. Conditional on this presentation and a bijective flip; no factor construction or nonisomorphism proof.
-/

namespace OMA.S_mo_52018

theorem main :
  ∀ (X Y T : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (A : X → Set (T → T → ℂ)) (B : Y → Set (T → T → ℂ)) (e : X ≃ Y),
    (∀ x f, f ∈ A x ↔ Function.swap f ∈ B (e x)) →
    let basis := fun {Z : Type} [TopologicalSpace Z] (C : Z → Set (T → T → ℂ)) =>
      ∀ U : Set Z, IsOpen U ↔ ∀ z ∈ U, ∃ f ∈ C z, ∃ S : Finset (T × T), ∃ r : ℝ, 0 < r ∧
        ∀ w, (∃ g ∈ C w, ∀ t ∈ S, dist (f t.1 t.2) (g t.1 t.2) < r) → w ∈ U
    basis A → basis B → ∀ U : Set Y, IsOpen (e ⁻¹' U) ↔ IsOpen U := by
  sorry

end OMA.S_mo_52018
