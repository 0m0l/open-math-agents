import Mathlib

/-!
# Homotopy (co)limit (co)cones

Source https://mathoverflow.net/questions/204690, asked by Marco Vergura.
Credit @evnsnclr.

Question (1), left Quillen direction. Given a left Quillen functor F and a
cofibrant replacement Q in its source, applying F after Q to any homotopy
colimit cocone of any small shape should again give a homotopy colimit cocone.

The opening sentence takes M to be a model category and I to be a small category.
We use Mathlib model structures with small limits, small colimits and
functorial factorizations as in Dwyer, Hirschhorn, Kan and Smith (DHKS), §9.1.
The indexing category is small in the universe of the hom-sets of both
model categories, which is also the universe used for these limits and
colimits. For the cofibrant
replacement in (1), we use the convention in DHKS, §3.3(v): a functor
with cofibrant values and a natural weak equivalence to the identity.
The left Quillen condition in (1) means a left adjoint preserving
cofibrations and trivial cofibrations, as in DHKS, §14.1.

The question explicitly takes a homotopy colimit functor to be a left
approximation of the ordinary colimit functor. We use the cited
Homotopy Limit Functors on Model Categories and Homotopical Categories,
§§38.2 and 41.1, with objectwise weak equivalences in the diagram and functor
categories. We fix Mathlib's choice of ordinary colimit. As in the
question's definition of a homotopy colimit cocone, the test map is the
comparison followed by the ordinary colimit map to the given cocone vertex.

Controls were computed in finite examples in Set with the discrete model
structure, identity Q and F given by product with a three-element set.
For the empty diagram, a discrete pair and a parallel pair, the source
and image composites were both bijective for the colimit cocones.
Collapsing the two colimit classes of the parallel pair to a singleton
gave non-bijective composites before and after applying F.

Not stated here: the right Quillen dual in (1), the question about
preservation in the opposite variance under a Quillen equivalence in (2),
and the general request about usefulness. These are separate questions.
-/

namespace OMA.S_mo_204690

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe w u₁ v₁ u₂ v₂

def WeakZigzag {C : Type u₁} [Category.{v₁} C] (W : MorphismProperty C)
    (X Y : C) : Prop :=
  Relation.EqvGen (fun A B : C => ∃ f : A ⟶ B, W f) X Y

def IsHomotopicallyTerminal {C : Type u₁} [Category.{v₁} C] (W : MorphismProperty C)
    (T : C) : Prop :=
  ∃ (U V : C ⥤ C) (t : U ⟶ V),
    WeakZigzag (W.functorCategory C) (𝟭 C) U ∧
    WeakZigzag (W.functorCategory C) V ((Functor.const C).obj T) ∧
    W (t.app T)

def HomotopicalOver {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (W : MorphismProperty C) (W' : MorphismProperty D) (F : C ⥤ D) :
    ObjectProperty (Over F) :=
  fun K => W ≤ W'.inverseImage K.left

def IsLeftApproximation {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (W : MorphismProperty C) (W' : MorphismProperty D) {H F : C ⥤ D} (a : H ⟶ F) : Prop :=
  ∃ h : W ≤ W'.inverseImage H,
    IsHomotopicallyTerminal
      ((W'.functorCategory C).inverseImage ((HomotopicalOver W W' F).ι ⋙ Over.forget F))
      (⟨Over.mk a, h⟩ : (HomotopicalOver W W' F).FullSubcategory)

structure HomotopyColimit (I : Type w) (C : Type u₁)
    [SmallCategory I] [Category.{v₁} C] [ModelCategory C] [HasColimitsOfShape I C] where
  functor : (I ⥤ C) ⥤ C
  comparison : functor ⟶ colim
  isLeftApproximation :
    IsLeftApproximation ((weakEquivalences C).functorCategory I) (weakEquivalences C) comparison

def IsHomotopyColimitCocone {I : Type w} {C : Type u₁}
    [SmallCategory I] [Category.{v₁} C] [ModelCategory C] [HasColimitsOfShape I C]
    (H : HomotopyColimit I C) {X : I ⥤ C} (s : Cocone X) : Prop :=
  WeakEquivalence (H.comparison.app X ≫ colimit.desc X s)

structure CofibrantReplacement (C : Type u₁) [Category.{v₁} C] [ModelCategory C] where
  functor : C ⥤ C
  comparison : functor ⟶ 𝟭 C
  cofibrant (X : C) : IsCofibrant (functor.obj X)
  weakEquivalence (X : C) : WeakEquivalence (comparison.app X)

def IsLeftQuillen {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) : Prop :=
  F.IsLeftAdjoint ∧
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F

theorem main : ∀
    {M : Type u₁} {N : Type u₂} [Category.{w} M] [Category.{w} N]
    [ModelCategory M] [ModelCategory N]
    [HasLimitsOfSize.{w, w} M] [HasColimitsOfSize.{w, w} M]
    [HasLimitsOfSize.{w, w} N] [HasColimitsOfSize.{w, w} N]
    [(cofibrations M).HasFunctorialFactorization (trivialFibrations M)]
    [(trivialCofibrations M).HasFunctorialFactorization (fibrations M)]
    [(cofibrations N).HasFunctorialFactorization (trivialFibrations N)]
    [(trivialCofibrations N).HasFunctorialFactorization (fibrations N)]
    (F : M ⥤ N) (hF : IsLeftQuillen F) (Q : CofibrantReplacement M)
    {I : Type w} [SmallCategory I] (HM : HomotopyColimit I M) (HN : HomotopyColimit I N)
    {X : I ⥤ M} (s : Cocone X) (hs : IsHomotopyColimitCocone HM s),
    IsHomotopyColimitCocone HN ((Q.functor ⋙ F).mapCocone s) := by sorry

end OMA.S_mo_204690
