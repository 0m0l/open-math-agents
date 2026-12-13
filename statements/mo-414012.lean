import Mathlib

/-!
# Presheaf fibers do not suffice for the Grothendieck construction

This answers the proposed sufficient condition in [MathOverflow 414012](https://mathoverflow.net/questions/414012).
Take the base to be presheaves on the terminal category and take the index category over
a presheaf to be the discrete category on the proposition that its unique value is inhabited.
The transition functors are restrictions along the induced maps of index categories.
The total category is not equivalent to a set-valued presheaf category on any small category.
-/

open CategoryTheory CategoryTheory.Functor Opposite

namespace OMA.S_mo_414012

universe u v w

abbrev Point := PLift True
abbrev Base := (Discrete Point)ᵒᵖ ⥤ Type u

def star : (Discrete Point)ᵒᵖ := op ⟨⟨True.intro⟩⟩

abbrev Carrier (X : Base.{u}) := X.obj star

abbrev Support (X : Base.{u}) : Type u := ULift.{u} (PLift (Nonempty (Carrier X)))

def supportMap {X Y : Base.{u}} (f : X ⟶ Y) (a : Support X) : Support Y :=
  ⟨⟨a.down.down.map (f.app star)⟩⟩

abbrev Index (X : Base.{u}) := (Discrete (Support X))ᵒᵖ

def indexMap {X Y : Base.{u}} (f : X ⟶ Y) : Index X ⥤ Index Y :=
  (Discrete.functor fun a : Support X => Discrete.mk (supportMap f a)).op

def presheafFibers : (Base.{u})ᵒᵖ ⥤ Cat.{u, u+1} where
  obj X := Cat.of (Index X.unop ⥤ Type u)
  map f := ((whiskeringLeft _ _ _).obj (indexMap f.unop)).toCatHom
  map_id X := by
    apply Cat.ext
    have h : indexMap (𝟙 X).unop = 𝟭 (Index X.unop) := by
      fapply CategoryTheory.Functor.ext
      · rintro ⟨⟨⟨⟨p⟩⟩⟩⟩
        rfl
      · intro i j f
        exact Subsingleton.elim _ _
    rw [h]
    rfl
  map_comp f g := by rfl

abbrev Total := Pseudofunctor.CoGrothendieck (presheafFibers.{u}).toPseudofunctor'

/-- The original fiberwise hypotheses can hold while the total category is not a presheaf category. -/
theorem main : ∀ (D : Type w) [Category.{v} D],
    IsEmpty (Total.{u} ≌ (Dᵒᵖ ⥤ Type u)) := by
  sorry

end OMA.S_mo_414012
