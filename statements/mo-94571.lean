import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Gluing along the smash product of two homology theories

Source: https://mathoverflow.net/questions/94571

The question explicitly allows both Bousfield localizations to be smashing.
We work in the triangulated homotopy category formulation. The smash
functors for the two homology theories are exact. A homotopy pullback
with projections `p₁` and `p₂` is represented by the distinguished
fiber triangle for the difference of the two maps to the common target.
The common target is local for the smash product theory, and both
maps to it are localization equivalences for that theory. This also
allows the second map to be transported along the given isomorphism
of localized spectra.
-/

namespace OMA.S_mo_94571

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An equivalence for the homology theory represented by smashing with `E`. -/
def EquivalenceFor (E : C) {X Y : C} (f : X ⟶ Y) : Prop :=
  IsIso (E ◁ f)

/-- A local object is right orthogonal to all equivalences for the theory. -/
def LocalFor (E X : C) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), EquivalenceFor E f →
    Function.Bijective (fun g : B ⟶ X => f ≫ g)

/-- The localization unit has a target given by smashing with a fixed object. -/
def Smashing (E : C) : Prop :=
  ∃ (R : C) (η : 𝟭 C ⟶ tensorLeft R),
    ∀ X : C, EquivalenceFor E (η.app X) ∧ LocalFor E (R ⊗ X)

/-- Both projections from the homotopy pullback are equivalences for their respective theories. -/
theorem main :
    ∀ [BraidedCategory C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      (E₁ E₂ X₁ X₂ Y P : C)
      [(tensorLeft E₁).CommShift ℤ] [(tensorLeft E₂).CommShift ℤ]
      [(tensorLeft E₁).IsTriangulated] [(tensorLeft E₂).IsTriangulated]
      (f : X₁ ⟶ Y) (g : X₂ ⟶ Y) (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂)
      (h₁ : Smashing E₁) (h₂ : Smashing E₂)
      (hX₁ : LocalFor E₁ X₁) (hX₂ : LocalFor E₂ X₂)
      (hY : LocalFor (E₁ ⊗ E₂) Y)
      (hf : EquivalenceFor (E₁ ⊗ E₂) f) (hg : EquivalenceFor (E₁ ⊗ E₂) g)
      (hP : ∃ δ : Y ⟶ P⟦(1 : ℤ)⟧,
        Triangle.mk (biprod.lift p₁ p₂) (biprod.desc f (-g)) δ ∈ distTriang C),
      EquivalenceFor E₁ p₁ ∧ EquivalenceFor E₂ p₂ := by
  sorry

end OMA.S_mo_94571
