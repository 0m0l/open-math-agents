import OMAStatements.S_mo_370366
import Mathlib

/-!
Forward: f is a linear equivalence with inverse g; take e₀ = f as an equivalence and e₁ = id.
Backward: injectivity of e₀ and e₁ turns the two intertwining identities into g ∘ f = id
and f ∘ g = id.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext h2) (LinearMap.ext h1),
      LinearEquiv.refl K V, fun _ => rfl, fun x => h2 x⟩
  · rintro ⟨e0, e1, h1, h2⟩
    refine ⟨fun x => e0.injective ?_, fun x => e1.injective ?_⟩
    · rw [h2, h1]
    · rw [h1, h2]
