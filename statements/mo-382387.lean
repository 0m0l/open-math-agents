import Mathlib

/-!
# Coslices of $\mathbb D$-presentable categories

Source: https://mathoverflow.net/questions/382387
Credit: @bufoproover

For the doctrine of λ-small limits, the coslice X/C of a locally
D-presentable category C under any object X is again locally D-presentable.
This is Proposition 1.57 of Adámek and Rosický. The property fails for the
empty doctrine, as in Remark 83 of Centazzo. The question asks for sufficient
or necessary conditions on a sound limit doctrine D for this preservation
property, in particular conditions met by the doctrines of λ-small limits
and finite products.

The criterion stated here is that every small D-filtered category is nonempty
and connected. Both example doctrines include the empty limit shape, so
their filtered colimits must preserve the terminal type. The source writes
C/X in the final question; following its title and opening paragraph, this
means the coslice X/C, whose objects are arrows out of X.

The doctrine is given by a small family of representatives D i. Small means
that the relevant index types, and both the objects and morphisms of
indexing categories, are in universe u. A category J is D-filtered when
J-shaped colimits in Type u commute with limits of each shape D i. Soundness
means that this is equivalent to connectedness of the category of cocones
for every diagram from the opposite of any D i into J. Connectedness
includes nonemptiness, both in this test and in the criterion.

An object is D-presentable when its covariant representable preserves all
small D-filtered colimits. A category is locally D-presentable when it has
all small colimits and each object is a small D-filtered colimit of objects
from a single small family of D-presentable objects. The ambient categories
have morphisms in universe u and objects in universe max (u + 1) w, where
w is arbitrary.
-/

namespace OMA.S_mo_382387

open CategoryTheory Limits

def IsDFiltered.{u} {ι : Type u} (D : ι → Cat.{u, u})
    (J : Cat.{u, u}) : Prop :=
  ∀ i : ι,
    PreservesLimitsOfShape (↥(D i)) (colim : (↥J ⥤ Type u) ⥤ Type u)

def IsSoundDoctrine.{u} {ι : Type u} (D : ι → Cat.{u, u}) : Prop :=
  ∀ J : Cat.{u, u},
    IsDFiltered D J ↔
      ∀ (i : ι) (F : (↥(D i))ᵒᵖ ⥤ ↥J), IsConnected (Cocone F)

def IsDPresentable.{u, w} {ι : Type u} (D : ι → Cat.{u, u})
    {C : Type w} [Category.{u} C] (A : C) : Prop :=
  ∀ J : Cat.{u, u}, IsDFiltered D J →
    PreservesColimitsOfShape (↥J) (coyoneda.obj (Opposite.op A))

def IsLocallyDPresentable.{u, w} {ι : Type u} (D : ι → Cat.{u, u})
    (C : Type w) [Category.{u} C] : Prop :=
  HasColimitsOfSize.{u, u} C ∧
    ∃ (S : Type u) (G : S → C),
      (∀ s : S, IsDPresentable D (G s)) ∧
        ∀ A : C, ∃ (J : Cat.{u, u}) (P : ColimitPresentation (↥J) A),
          IsDFiltered D J ∧ ∀ j : ↥J, P.diag.obj j ∈ Set.range G

def CosliceCriterion.{u, w} : Prop :=
  ∀ {ι : Type u} (D : ι → Cat.{u, u}), IsSoundDoctrine D →
    ((∀ (C : Type (max (u + 1) w)) [Category.{u} C],
        IsLocallyDPresentable D C →
          ∀ X : C, IsLocallyDPresentable D (Under X)) ↔
      (∀ J : Cat.{u, u}, IsDFiltered D J → IsConnected (↥J)))

theorem main : CosliceCriterion := by
  sorry

end OMA.S_mo_382387
