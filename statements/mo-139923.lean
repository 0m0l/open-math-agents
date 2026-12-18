import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u v

namespace OMA.S_mo_139923

variable {C : Type u} [Category.{v} C] {ι : Type v}

/-- Every map from the source into a test object extends along the arrow. -/
def ExtendsTo (J : ι → C) (g : Arrow C) : Prop :=
  ∀ (i : ι) (h : g.left ⟶ J i), ∃ k : g.right ⟶ J i, g.hom ≫ k = h

/-- A weak terminal object in the comma category over a target of the inclusion. -/
def HasSingletonRightSolutionSet (J : ι → C) : Prop :=
  ∀ f : Arrow C, ∃ g : Arrow C, ExtendsTo J g ∧
    ∃ s : g ⟶ f, ∀ (p : Arrow C), ExtendsTo J p → ∀ q : p ⟶ f,
      ∃ t : p ⟶ g, t ≫ s = q

/-- Precomposition with the arrow induces bijections on maps into the test objects. -/
def UniquelyExtendsTo (J : ι → C) (g : Arrow C) : Prop :=
  ∀ i : ι, Function.Bijective (fun k : g.right ⟶ J i => g.hom ≫ k)

/-- Each comma category over a target of the inclusion has a small weakly terminal family. -/
def HasRightSolutionSets (Q : Arrow C → Prop) : Prop :=
  ∀ f : Arrow C, ∃ (I : Type v) (source : I → Arrow C),
    (∀ i, Q (source i)) ∧ ∃ (edge : ∀ i, source i ⟶ f),
    ∀ (p : Arrow C), Q p → ∀ q : p ⟶ f, ∃ (i : I) (t : p ⟶ source i), t ≫ edge i = q

/-- The right solution-set question in https://mathoverflow.net/questions/139923.
For any small family of test objects, both unique lifting (the post) and ordinary
left lifting (the author’s comment) have right solution sets in the arrow category.
One square suffices for ordinary left lifting. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C] {ι : Type v} [IsLocallyPresentable.{v} C] (J : ι → C),
      HasSingletonRightSolutionSet J ∧ HasRightSolutionSets (UniquelyExtendsTo J) := by
  sorry

end OMA.S_mo_139923
