import Mathlib

/-!
# Ex/reg toposes without generic monomorphisms

Source: https://mathoverflow.net/questions/145545
Credit: @bufoproover

Does there exist a locally Cartesian closed regular category C whose ex/reg
completion is a topos, but which has no generic monomorphism? The proposed
answer is yes: the question asks for a counterexample to the converse of
the sufficient condition proved by Matias Menni.

A monomorphism is generic if every monomorphism in C occurs as its pullback
along some map into its codomain. The classifying map need not be unique,
and the domain of the generic monomorphism need not be terminal. Local
Cartesian closure means that the slice over every object is Cartesian
closed. Topos means elementary topos, with finite limits, Cartesian closure,
and a subobject classifier.

The ex/reg completion is the Barr-exact completion universal for regular
functors, which preserve finite limits and regular epimorphisms. The
statement uses its equivalent recognition criterion: into a Barr-exact
target, the completion functor is fully faithful and regular, its essential
image is closed under subobjects, and every target object is a regular
epimorphic quotient of an object in its image. The target here is an
elementary topos and hence is Barr-exact. In finitely complete categories,
regular epimorphisms are exactly effective epimorphisms.
-/

namespace OMA.S_mo_145545

open CategoryTheory CategoryTheory.Limits

def IsGenericMono {C : Type*} [Category C] {S G : C} (g : S ⟶ G) : Prop :=
  Mono g ∧
    ∀ (A B : C) (m : A ⟶ B), Mono m →
      ∃ (f : B ⟶ G) (a : A ⟶ S), IsPullback a m g f

def IsRegularCategoryHere (C : Type*) [Category C] : Prop := by
  first
  | exact CategoryTheory.IsRegularCategory C
  | exact CategoryTheory.RegularCategory C
  | exact
      HasFiniteLimits C ∧
        (∀ (X Y : C) (f : X ⟶ Y),
          ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y),
            EffectiveEpi e ∧ Mono m ∧ e ≫ m = f) ∧
        (∀ (P X Y Z : C) (a : P ⟶ X) (b : P ⟶ Y)
            (f : X ⟶ Z) (g : Y ⟶ Z),
          IsPullback a b f g → EffectiveEpi f → EffectiveEpi b)

def IsCartesianClosedHere (C : Type*) [Category C] : Prop :=
  ∃ cart : CartesianMonoidalCategory C,
    letI := cart
    Nonempty (MonoidalClosed C)

def IsElementaryTopos (C : Type*) [Category C] : Prop :=
  ∃ h : HasFiniteLimits C,
    letI := h
    IsCartesianClosedHere C ∧ (by
      first
      | exact CategoryTheory.HasSubobjectClassifier C
      | exact CategoryTheory.HasClassifier C
      | exact
          ∃ (T Ω : C) (t : T ⟶ Ω), Nonempty (IsTerminal T) ∧ Mono t ∧
            ∀ (A B : C) (m : A ⟶ B), Mono m →
              ∃! f : B ⟶ Ω, ∃ a : A ⟶ T, IsPullback a m t f)

def ExhibitsExRegCompletion {C E : Type*} [Category C] [Category E]
    (i : C ⥤ E) : Prop :=
  i.Full ∧ i.Faithful ∧ PreservesFiniteLimits i ∧
    (∀ (X Y : C) (f : X ⟶ Y), EffectiveEpi f → EffectiveEpi (i.map f)) ∧
    (∀ (X : C) (Y : E) (m : Y ⟶ i.obj X), Mono m → i.essImage Y) ∧
    (∀ Y : E, ∃ (X : C) (q : i.obj X ⟶ Y), EffectiveEpi q)

theorem main :
    ∃ (C : Type*) (c : Category C) (E : Type*) (e : Category E),
      letI := c
      letI := e
      IsRegularCategoryHere C ∧
        (∀ X : C, IsCartesianClosedHere (Over X)) ∧
        (¬ ∃ (S G : C) (g : S ⟶ G), IsGenericMono g) ∧
        IsElementaryTopos E ∧
        (∃ i : C ⥤ E, ExhibitsExRegCompletion i) := by
  sorry

end OMA.S_mo_145545
