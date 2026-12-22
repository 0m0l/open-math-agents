import Mathlib

/-!
# Does a well-pointed topos with enough projectives satisfy the internal axiom of chioice?

Source: https://mathoverflow.net/questions/422112
Credit: @myonlinecode1988

The question (title of the post): does a well-pointed topos with enough projectives satisfy the
internal axiom of choice (IAC)?  This is an open yes/no question, not a claim of the source;
`main` states the affirmative answer, so a proof or a disproof of `main` settles it.
(The follow-up sub-questions of the post, about Boolean toposes and presheaf toposes over
groupoids, are not formalized here.)

Conventions (standard, e.g. Johnstone, *Sketches of an Elephant* D4.5 and A1.4; Mac Lane and
Moerdijk, *Sheaves in Geometry and Logic* VI.1):
* an (elementary) topos is a category with finite limits, which is cartesian closed and has a
  subobject classifier;
* a topos is well-pointed when it is non-degenerate (its terminal object is not initial) and
  the terminal object `1` is a generator: two parallel arrows `f g : X ⟶ Y` with
  `x ≫ f = x ≫ g` for every global element `x : 1 ⟶ X` are equal;
* enough projectives: Mathlib `EnoughProjectives`;
* the internal axiom of choice: for every object `X` the exponential functor `(-)^X`
  preserves epimorphisms.
-/

namespace OMA.S_mo_422112

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-- A (cartesian monoidal) category is well-pointed: it is non-degenerate (the terminal
object `𝟙_ C` is not initial) and the terminal object is a generator. -/
def IsWellPointed (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] : Prop :=
  IsEmpty (IsInitial (𝟙_ C)) ∧
    ∀ (X Y : C) (f g : X ⟶ Y), (∀ x : 𝟙_ C ⟶ X, x ≫ f = x ≫ g) → f = g

/-- The internal axiom of choice for a cartesian closed category: for every object `X`, the
exponential functor `(-)^X = ihom X` preserves epimorphisms. -/
def InternalAxiomOfChoice (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [MonoidalClosed C] : Prop :=
  ∀ (X A B : C) (e : A ⟶ B), Epi e → Epi ((ihom X).map e)

theorem main :
    ∀ (C : Type u) [Category.{v} C] [HasFiniteLimits C] [CartesianMonoidalCategory C]
      [MonoidalClosed C] [HasSubobjectClassifier C],
      IsWellPointed C → EnoughProjectives C → InternalAxiomOfChoice C := by
  sorry

end OMA.S_mo_422112
