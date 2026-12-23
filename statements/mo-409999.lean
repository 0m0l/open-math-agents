import Mathlib
/-! # Localization of Bernstein center
Source: https://mathoverflow.net/questions/409999
A sufficient natural assumption is a nonzero generator with only scalar endomorphisms.
In fact the conclusion holds for every scalar-preserving function on the center,
and hence in particular for every k-algebra character. -/
namespace OMA.S_mo_409999
open CategoryTheory
universe u v w
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C]
def scalar (a : k) : (𝟭 C) ⟶ (𝟭 C) where
  app X := a • 𝟙 X
  naturality X Y f := by simp

theorem main :
    ∀ (G : C), (𝟙 G : G ⟶ G) ≠ 0 →
    (∀ (X Y : C) (f g : X ⟶ Y),
      (∀ h : G ⟶ X, h ≫ f = h ≫ g) → f = g) →
    (∀ f : G ⟶ G, ∃ a : k, f = a • 𝟙 G) →
    ∀ (χ : ((𝟭 C) ⟶ (𝟭 C)) → k),
      (∀ a : k, χ (scalar a) = a) →
      ∃ X : C, (𝟙 X : X ⟶ X) ≠ 0 ∧
        ∀ z : (𝟭 C) ⟶ (𝟭 C), z.app X = χ z • 𝟙 X := by sorry
end OMA.S_mo_409999
