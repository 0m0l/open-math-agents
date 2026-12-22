import Mathlib

/-!
Source: https://mathoverflow.net/questions/196477

The question asks whether the category of complex Hilbert spaces and bounded linear maps
can be a colimit in Adámek's category of Scott-complete categories, specifically of a
diagram of familiar categories (topological spaces, metric spaces, modules, sets and
Banach spaces). The comments clarify the bounded-map convention and ask whether Hilb
is itself Scott complete.

The theorem states the negative answer for every small diagram in SCC, including any
choice of diagram on the listed categories. The obstruction is independent of the
diagram and even excludes a colimit whose underlying category is equivalent to Hilb.
Here SCC uses small filtered diagrams for finite accessibility and small diagrams for
consistent cocompleteness. A bounded linear map is a continuous linear map.

The proposed replacement of SCC by compactly accessible categories does not specify
which functors form the morphisms of that replacement.
-/

namespace OMA.S_mo_196477

open CategoryTheory CategoryTheory.Limits

/-- A complex Hilbert space. -/
structure Hilb where
  carrier : Type
  [normedAdd : NormedAddCommGroup carrier]
  [innerProduct : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]

instance (X : Hilb) : NormedAddCommGroup X.carrier := X.normedAdd
instance (X : Hilb) : InnerProductSpace ℂ X.carrier := X.innerProduct
instance (X : Hilb) : CompleteSpace X.carrier := X.complete

instance : Category.{0} Hilb where
  Hom X Y := X.carrier →L[ℂ] Y.carrier
  id X := ContinuousLinearMap.id ℂ X.carrier
  comp f g := g.comp f
  id_comp f := ContinuousLinearMap.ext fun _ => rfl
  comp_id f := ContinuousLinearMap.ext fun _ => rfl
  assoc f g h := ContinuousLinearMap.ext fun _ => rfl

/-- An SCC object, with finite accessibility and consistent cocompleteness. -/
structure SCC where
  cat : Cat.{0, 1}
  accessible : IsFinitelyAccessibleCategory.{0} cat
  initial : HasInitial cat
  consistent : ∀ (J : Cat.{0, 0}) (D : J ⥤ cat), Nonempty (Cocone D) → HasColimit D

/-- SCC morphisms are functors preserving small filtered colimits. -/
def SCC.Hom (X Y : SCC) :=
  {F : X.cat ⥤ Y.cat // PreservesFilteredColimitsOfSize.{0, 0} F}

instance : Category SCC where
  Hom := SCC.Hom
  id X := ⟨𝟭 X.cat, inferInstance⟩
  comp f g := by
    letI := f.property
    letI := g.property
    exact ⟨f.val ⋙ g.val, inferInstance⟩
  id_comp f := Subtype.ext (Functor.id_comp f.val)
  comp_id f := Subtype.ext (Functor.comp_id f.val)
  assoc f g h := Subtype.ext (Functor.assoc f.val g.val h.val)

theorem main :
    ∀ (J : Cat.{0, 0}) (D : J ⥤ SCC) (c : Cocone D), IsColimit c →
      ¬ Nonempty (c.pt.cat ≌ Hilb) := by
  sorry

end OMA.S_mo_196477
