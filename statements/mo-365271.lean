import Mathlib

/-!
Source: https://mathoverflow.net/questions/365271

The question asks for a characterization internal to the bicategory of categories
and copresheaf parametric right adjoints, either of precomposition functors or of
their right adjoints. These are the two equivalent formulations in the post.

Copresheaves are covariant Set-valued functors on small categories. The parametric
right adjoint condition is right adjointness on the slice over the terminal
copresheaf. The class of pullbacks is defined up to natural isomorphism, and the
right Kan extensions are specified by adjunction to pullback. A characterization
internal to the bicategory must be invariant under equivalences at the source
and target and under natural isomorphism of the transported functor. Equivalences
of copresheaf categories give equivalences in this bicategory since both
directions are right adjoints and hence parametric right adjoints.

The MathOverflow answer explains the obstruction from Cauchy completion.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_365271

open CategoryTheory CategoryTheory.Limits

abbrev Copresheaves (C : Type) [SmallCategory C] := C ⥤ Type

def IsPra {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : Copresheaves C ⥤ Copresheaves D) : Prop :=
  (Over.post (X := ⊤_ (Copresheaves C)) F).IsRightAdjoint

def pullback {C D : Type} [SmallCategory C] [SmallCategory D] (f : D ⥤ C) :
    Copresheaves C ⥤ Copresheaves D :=
  (Functor.whiskeringLeft D C (Type 0)).obj f

def IsPullback {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : Copresheaves C ⥤ Copresheaves D) : Prop :=
  ∃ f : D ⥤ C, Nonempty (F ≅ pullback f)

def IsRightKan {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : Copresheaves C ⥤ Copresheaves D) : Prop :=
  ∃ f : C ⥤ D, Nonempty (pullback f ⊣ F)

abbrev Classification :=
  ∀ (C D : Type) [SmallCategory C] [SmallCategory D], (Copresheaves C ⥤ Copresheaves D) → Prop

def Intrinsic (P : Classification) : Prop :=
  ∀ (C D C' D' : Type) [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    (e : Copresheaves C' ≌ Copresheaves C) (e' : Copresheaves D ≌ Copresheaves D')
    (F : Copresheaves C ⥤ Copresheaves D) (F' : Copresheaves C' ⥤ Copresheaves D'),
    IsPra F → IsPra F' → Nonempty (F' ≅ e.functor ⋙ F ⋙ e'.functor) →
    (P C D F ↔ P C' D' F')

theorem main :
    (∃ P : Classification, Intrinsic P ∧
      ∀ (C D : Type) [SmallCategory C] [SmallCategory D]
        (F : Copresheaves C ⥤ Copresheaves D), IsPra F → (P C D F ↔ IsPullback F)) ∨
    (∃ P : Classification, Intrinsic P ∧
      ∀ (C D : Type) [SmallCategory C] [SmallCategory D]
        (F : Copresheaves C ⥤ Copresheaves D), IsPra F → (P C D F ↔ IsRightKan F)) := by
  sorry

end OMA.S_mo_365271
