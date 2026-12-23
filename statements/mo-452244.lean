import Mathlib

/-!
# New characters from old

Source: https://mathoverflow.net/questions/452244

A homomorphism back to the subgroup gives a character by pullback.
Two such pullbacks can also be combined through the tensor product
with the dual, giving a character with the indicated product formula.
A retraction makes the first construction extend the given character.
-/

namespace OMA.S_mo_452244

open scoped TensorProduct

theorem main : ∀ {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (r t : G →* H),
    (∃ ρ' : Representation ℂ G V,
      (∀ g : G, ρ'.character g = ρ.character (r g)) ∧
      ((∀ h : H, r h = h) → ∀ h : H, ρ'.character h = ρ.character h)) ∧
    (∃ ρ'' : Representation ℂ G (V ⊗[ℂ] Module.Dual ℂ V),
      ∀ g : G, ρ''.character g = ρ.character (r g) * ρ.character ((t g)⁻¹)) := by
  sorry

end OMA.S_mo_452244
