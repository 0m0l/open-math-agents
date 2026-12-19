import Mathlib

/-!
# Reflected Day convolution from a dense co-exponentially closed subcategory

Source: https://mathoverflow.net/questions/265924

The prompt asks whether the abstract hypotheses on a dense co-exponentially
closed subcategory `ι : C ⥤ D` (preserving finite limits and the initial
object, into a complete and cocomplete semicocartesian symmetric monoidal
category `D`) suffice to make `(A, B) ↦ colimit F_{A,B}` the tensor product
of a symmetric monoidal structure on `D`. The answer is negative: taking `C`
to be the finite Boolean algebra of subsets of `{0, 1, 2}` and `D` to be a
10-element intersection-closed family of downsets of `C` satisfies every
hypothesis (with cocartesian monoidal structure on `D`), yet the colimit
tensor fails associativity even up to isomorphism.
-/

namespace OMA.S_mo_265924

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

noncomputable section

/-- The restricted Yoneda functor `R : D ⥤ (Cᵒᵖ ⥤ Type)` sending `A` to `X ↦ (ι.obj X ⟶ A)`. -/
def restrictedYoneda {C : Type} [SmallCategory C] {D : Type 1} [LargeCategory D]
    (ι : C ⥤ D) : D ⥤ (Cᵒᵖ ⥤ Type) where
  obj A :=
    { obj := fun X => (ι.obj X.unop ⟶ A)
      map := fun f => TypeCat.ofHom (fun g => ι.map f.unop ≫ g)
      map_id := fun _ => by ext g; simp
      map_comp := fun _ _ => by ext g; simp }
  map {A B} h :=
    { app := fun _ => TypeCat.ofHom (fun g => g ≫ h)
      naturality := fun _ _ _ => by ext g; simp }
  map_id _ := by ext _ g; simp
  map_comp _ _ := by ext _ g; simp

/-- The coproduct functor `C × C ⥤ D` composed with `ι`. -/
def coprodDiagram {C : Type} [SmallCategory C] [HasBinaryCoproducts C]
    {D : Type 1} [LargeCategory D] (ι : C ⥤ D) : C × C ⥤ D where
  obj p := ι.obj (p.1 ⨿ p.2)
  map f := ι.map (coprod.map f.1 f.2)
  map_id p := by
    have h : coprod.map (𝟙 p.1) (𝟙 p.2) = 𝟙 (p.1 ⨿ p.2) := by
      apply coprod.hom_ext <;> simp
    change ι.map (coprod.map (𝟙 p.1) (𝟙 p.2)) = 𝟙 (ι.obj (p.1 ⨿ p.2))
    rw [h, ι.map_id]
  map_comp f g := by
    have h : coprod.map (f.1 ≫ g.1) (f.2 ≫ g.2) =
        coprod.map f.1 f.2 ≫ coprod.map g.1 g.2 := by
      apply coprod.hom_ext <;> simp
    change ι.map (coprod.map (f.1 ≫ g.1) (f.2 ≫ g.2)) =
      ι.map (coprod.map f.1 f.2) ≫ ι.map (coprod.map g.1 g.2)
    rw [h, ι.map_comp]

/-- The diagram `F_{A,B} : (R A).Elementsᵒᵖ × (R B).Elementsᵒᵖ ⥤ D` mapping `((X, g), (Y, h))`
to `ι(X ⨿ Y)`. -/
def pairCoprodDiagram {C : Type} [SmallCategory C] [HasBinaryCoproducts C]
    {D : Type 1} [LargeCategory D] (ι : C ⥤ D) (A B : D) :
    ((restrictedYoneda ι).obj A).Elementsᵒᵖ ×
      ((restrictedYoneda ι).obj B).Elementsᵒᵖ ⥤ D :=
  Functor.prod
      ((CategoryOfElements.π ((restrictedYoneda ι).obj A)).leftOp)
      ((CategoryOfElements.π ((restrictedYoneda ι).obj B)).leftOp) ⋙
    coprodDiagram ι

/-- The candidate tensor product `(A, B) ↦ colimit F_{A,B}` on `D`. -/
def colimitCoprod {C : Type} [SmallCategory C] [HasBinaryCoproducts C]
    {D : Type 1} [LargeCategory D] [HasColimits D] (ι : C ⥤ D) (A B : D) : D :=
  colimit (pairCoprodDiagram ι A B)

/-- The left adjoint `L : (Cᵒᵖ ⥤ Type) ⥤ D` sending `P` to `colimit (∫ P ⟶ C ↪ D)`. -/
def elementsColimit {C : Type} [SmallCategory C] {D : Type 1} [LargeCategory D] [HasColimits D]
    (ι : C ⥤ D) : (Cᵒᵖ ⥤ Type) ⥤ D where
  obj P := colimit ((CategoryOfElements.π P).leftOp ⋙ ι)
  map {P Q} α :=
    colimit.desc ((CategoryOfElements.π P).leftOp ⋙ ι)
      { pt := colimit ((CategoryOfElements.π Q).leftOp ⋙ ι)
        ι :=
          { app := fun j =>
              colimit.ι ((CategoryOfElements.π Q).leftOp ⋙ ι)
                ((CategoryOfElements.map α).op.obj j)
            naturality := fun _ _ f => by
              erw [Category.comp_id]
              exact colimit.w ((CategoryOfElements.π Q).leftOp ⋙ ι)
                ((CategoryOfElements.map α).op.map f) } }
  map_id P := by
    apply colimit.hom_ext
    intro j
    simp
    rfl
  map_comp α β := by
    apply colimit.hom_ext
    intro j
    erw [colimit.ι_desc, ← Category.assoc, colimit.ι_desc, colimit.ι_desc]
    rfl

/-- The functor `A ↦ A ⨿ X` on `C`. -/
def coprodRight {C : Type} [SmallCategory C] [HasBinaryCoproducts C] (X : C) : C ⥤ C where
  obj A := A ⨿ X
  map f := coprod.map f (𝟙 X)

theorem main :
    ∀ {D : Type 1} [instD : LargeCategory D] [HasLimits D] [HasColimits D]
      (MD : MonoidalCategory D) (_ : @SymmetricCategory D instD MD)
      (_hI : IsInitial (@MonoidalCategory.tensorUnit D instD MD.toMonoidalCategoryStruct))
      {C : Type} [SmallCategory C] [HasFiniteLimits C] [HasFiniteColimits C]
      (_hcoexp : ∀ X : C, (coprodRight X).IsRightAdjoint)
      (ι : C ⥤ D) [ι.Full] [ι.Faithful] [PreservesFiniteLimits ι]
      (_hinit : ∀ X : C, IsInitial X → IsInitial (ι.obj X))
      (_hdense : ∃ adj : elementsColimit ι ⊣ restrictedYoneda ι, IsIso adj.counit),
      ∃ (M : MonoidalCategory D) (_ : @SymmetricCategory D instD M),
        ∀ A B : D, Nonempty
          (@MonoidalCategory.tensorObj D instD M.toMonoidalCategoryStruct A B ≅
            colimitCoprod ι A B) := by
  sorry

end

end OMA.S_mo_265924
