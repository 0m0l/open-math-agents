import Mathlib

/-! # Methods for showing homology of a subgroup survives to the larger group
Source: https://mathoverflow.net/questions/218036

A group-homomorphic retraction is a general sufficient criterion: functoriality
of rational group homology makes the map induced by the inclusion split injective.
-/

namespace OMA.S_mo_218036
open CategoryTheory

/-- The map on rational group homology with trivial coefficients induced by a
    group homomorphism. -/
noncomputable def rationalMap {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    groupHomology (Rep.trivial ℚ G ℚ) n ⟶ groupHomology (Rep.trivial ℚ H ℚ) n :=
  groupHomology.map f (𝟙 (Rep.trivial ℚ G ℚ)) n

/-- In every degree, a group-homomorphic retraction of an inclusion makes the
    induced map on rational homology split injective. -/
theorem main : ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (ι : G₁ →* G₂) (ρ : G₂ →* G₁),
    ρ.comp ι = MonoidHom.id G₁ → ∀ n : ℕ,
    rationalMap ι n ≫ rationalMap ρ n = 𝟙 _ ∧
    Function.Injective (rationalMap ι n) := by sorry

end OMA.S_mo_218036
