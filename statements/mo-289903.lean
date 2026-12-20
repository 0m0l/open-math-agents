import Mathlib

/-!
# Reedy cofibrancy of the bar construction for algebras

Source: https://mathoverflow.net/questions/289903

The question asks whether, for an admissible colored operad O in a model
category M and an arbitrary O-algebra A, the simplicial bar construction of
the free-forgetful adjunction at A is Reedy cofibrant. There is no assumption
that the underlying object of A is cofibrant. We state the negative answer
by exhibiting a counterexample with one color, namely the identity operad
in the cartesian category of propositions.

In a thin cartesian category all parallel maps agree. Thus for one color
an operad consists of arity objects, a unit map, and substitution maps.
Symmetric group actions are necessarily identities, and all operad and
algebra equations hold by thinness. The identity operad has arity object
True in arity one and False in every other arity, including arity zero.
Every proposition has its unique algebra structure and all morphisms are
algebra morphisms. The underlying-object functor is therefore an equivalence
with Prop. Its inverse is the free functor. The model structure transfers
along this equivalence. The bar construction is constant because the
free-forgetful comonad acts as the identity on the subtype of algebras.
For a simplicial object the latching category at degree n
uses the proper surjections from [n], passing to the opposite category.
The theorem certifies the model structure and a failure of Reedy
cofibrancy at the algebra True.
-/

namespace OMA.S_mo_289903

open CategoryTheory Limits HomotopicalAlgebra Opposite

/-- An operad with one color in the cartesian category of propositions. -/
structure ThinOperad where
  operations : ℕ → Prop
  unit : operations 1
  substitute : ∀ (n : ℕ) (k : Fin n → ℕ),
    operations n → (∀ i : Fin n, operations (k i)) → operations (∑ i, k i)

/-- A proposition has an algebra structure when it admits the action maps. -/
def HasAction (O : ThinOperad) (X : Prop) : Prop :=
  ∀ n : ℕ, O.operations n → (Fin n → X) → X

def IsIdentityOperad (O : ThinOperad) : Prop :=
  ∀ n, O.operations n ↔ n = 1

abbrev cof : CategoryWithCofibrations Prop where
  cofibrations := MorphismProperty.isomorphisms Prop

abbrev fib : CategoryWithFibrations Prop where
  fibrations := ⊤

abbrev weq : CategoryWithWeakEquivalences Prop where
  weakEquivalences := ⊤

/-- All arrows of the ambient category between algebras preserve the action,
because the action squares have parallel arrows in a thin category. -/
abbrev Algebra (O : ThinOperad) := {X : Prop // HasAction O X}

/-- The inverse sends each proposition to its unique algebra structure. -/
def algebraOrderIso {O : ThinOperad} (h : IsIdentityOperad O) : Algebra O ≃o Prop where
  toFun := Subtype.val
  invFun X := ⟨X, by
    intro n hn xs
    have hn' := (h n).mp hn
    subst n
    exact xs 0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

abbrev algebraEquivalence {O : ThinOperad} (h : IsIdentityOperad O) : Algebra O ≌ Prop :=
  (algebraOrderIso h).equivalence

/-- The free algebra functor is left adjoint to the underlying-object functor. -/
def freeForgetAdjunction {O : ThinOperad} (h : IsIdentityOperad O) :
    (algebraEquivalence h).inverse ⊣ (algebraEquivalence h).functor :=
  (algebraEquivalence h).symm.toAdjunction

/-- The bar construction for this adjunction is constant at the algebra on X. -/
def bar {O : ThinOperad} (h : IsIdentityOperad O) (X : Prop) : SimplicialObject (Algebra O) :=
  (Functor.const SimplexCategoryᵒᵖ).obj ((algebraEquivalence h).inverse.obj X)

/-- The direct maps in the opposite of the simplex category. -/
abbrev direct : MorphismProperty SimplexCategoryᵒᵖ :=
  (MorphismProperty.epimorphisms SimplexCategory).op

/-- The proper direct maps in the opposite of the simplex category. -/
def properDirect : MorphismProperty SimplexCategoryᵒᵖ :=
  fun a b f => Epi f.unop ∧ a.unop.len < b.unop.len

abbrev LatchingIndex (n : ℕ) :=
  properDirect.Over direct (op (SimplexCategory.mk n))

def latchingForget (n : ℕ) : LatchingIndex n ⥤ SimplexCategoryᵒᵖ :=
  MorphismProperty.Over.forget properDirect direct _ ⋙ CategoryTheory.Over.forget _

def latchingCocone {D : Type*} [Category D] (X : SimplicialObject D) (n : ℕ) :
    Cocone (latchingForget n ⋙ X) where
  pt := X.obj (op (SimplexCategory.mk n))
  ι :=
    { app := fun f => X.map ((MorphismProperty.Over.forget properDirect direct _).obj f).hom
      naturality := by
        intro a b f
        dsimp [latchingForget]
        rw [Category.comp_id, ← X.map_comp]
        exact congrArg X.map (MorphismProperty.Over.w f) }

noncomputable def latchingMap {D : Type*} [Category D] (X : SimplicialObject D) (n : ℕ)
    [HasColimit (latchingForget n ⋙ X)] :
    colimit (latchingForget n ⋙ X) ⟶ X.obj (op (SimplexCategory.mk n)) :=
  colimit.desc _ (latchingCocone X n)

abbrev algebraCof {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithCofibrations (Algebra O) where
  cofibrations := cof.cofibrations.inverseImage (algebraEquivalence h).functor

abbrev algebraFib {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithFibrations (Algebra O) where
  fibrations := fib.fibrations.inverseImage (algebraEquivalence h).functor

abbrev algebraWeq {O : ThinOperad} (h : IsIdentityOperad O) :
    CategoryWithWeakEquivalences (Algebra O) where
  weakEquivalences := weq.weakEquivalences.inverseImage (algebraEquivalence h).functor

abbrev algebraColimits {O : ThinOperad} (h : IsIdentityOperad O) :
    HasColimitsOfSize.{0, 0} (Algebra O) :=
  ⟨fun _ _ => Adjunction.hasColimitsOfShape_of_equivalence (algebraEquivalence h).functor⟩

/-- Reedy cofibrancy in the transferred model structure. -/
def ReedyCofibrant {O : ThinOperad} (h : IsIdentityOperad O)
    (X : SimplicialObject (Algebra O)) : Prop :=
  letI := algebraColimits h
  ∀ n : ℕ, (algebraCof h).cofibrations (latchingMap X n)

/-- The identity operad is admissible in the model category with isomorphisms as
cofibrations and all maps as fibrations and weak equivalences. The bar construction
of its algebra on True fails to be Reedy cofibrant. -/
theorem main :
    ∃ (model : ModelCategory Prop) (O : ThinOperad) (h : IsIdentityOperad O)
      (algModel : ModelCategory (Algebra O)),
      model.categoryWithCofibrations = cof ∧
      model.categoryWithFibrations = fib ∧
      model.categoryWithWeakEquivalences = weq ∧
      algModel.categoryWithCofibrations = algebraCof h ∧
      algModel.categoryWithFibrations = algebraFib h ∧
      algModel.categoryWithWeakEquivalences = algebraWeq h ∧
      ¬ ReedyCofibrant h (bar h True) := by
  sorry

end OMA.S_mo_289903
