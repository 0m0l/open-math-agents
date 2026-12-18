import Mathlib

namespace OMA.S_mo_41642

open CategoryTheory

universe v u

/-- Finite homological dimension gives a common bound on the lengths
of injective resolutions of all objects. -/
def FiniteHomologicalDimension (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∃ d : ℕ, ∀ X : C, HasInjectiveDimensionLE X d

/-- In particular, this applies to the category of quasi-coherent sheaves
on a regular variety over a field. No boundedness is imposed on the complex. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [EnoughInjectives C],
      FiniteHomologicalDimension C →
      ∀ I : CochainComplex C ℤ, (∀ n : ℤ, Injective (I.X n)) → I.IsKInjective := by sorry

end OMA.S_mo_41642
