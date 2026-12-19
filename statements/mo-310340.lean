import Mathlib

/-!
# About a zig-zag of Quillen adjunctions

Source: https://mathoverflow.net/questions/310340/about-a-zig-zag-of-quillen-adjunctions

Let three combinatorial, tractable simplicial model categories have all objects fibrant (and
be right proper). Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be Quillen adjunctions with the common source
of the left adjoints the second category. Suppose the second adjunction is a Quillen equivalence
and its right adjoint is also a categorical left adjoint. Suppose both right adjoints reflect weak
equivalences and the third category is left proper. Suppose `F = R₁ ⋙ L₂` is neither a left nor
a right adjoint, and its composite with cofibrant replacement induces an equivalence of homotopy
categories. Does the first adjunction have to be a Quillen equivalence?

We use small categories, which suffice for a counterexample. We present homotopy categories by
localization and write the simplicial model category axiom using the tensor action and pushout
products with the boundary and horn generators.
-/

namespace OMA.S_mo_310340

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open scoped MonoidalLeftAction Simplicial

section

variable {C D : Type} [SmallCategory C] [SmallCategory D]
  [ModelCategory C] [ModelCategory D]

def RightQuillen (R : D ⥤ C) : Prop :=
  (∀ ⦃X Y : D⦄ (f : X ⟶ Y), Fibration f → Fibration (R.map f)) ∧
  (∀ ⦃X Y : D⦄ (f : X ⟶ Y), trivialFibrations D f → trivialFibrations C (R.map f))

def QuillenCriterion {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) : Prop :=
  ∀ ⦃X : C⦄ ⦃Y : D⦄, IsCofibrant X → IsFibrant Y →
    ∀ f : L.obj X ⟶ Y, WeakEquivalence f ↔ WeakEquivalence (adj.homEquiv X Y f)

def ReflectsWeak (R : D ⥤ C) : Prop :=
  ∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence (R.map f) → WeakEquivalence f

end

section

variable (C : Type) [SmallCategory C] [ModelCategory C]

def GeneratedByCofibrant (P : MorphismProperty C) : Prop :=
  ∃ (I : Type) (A B : I → C) (i : ∀ k, A k ⟶ B k),
    (∀ k, IsCofibrant (A k)) ∧ (MorphismProperty.ofHoms i).rlp = P

def tensorRight [MonoidalLeftAction SSet.{0} C] (K : SSet.{0}) : C ⥤ C where
  obj X := K ⊙ₗ X
  map f := K ⊴ₗ f
  map_id := MonoidalLeftAction.actionHomRight_id K
  map_comp := MonoidalLeftAction.actionHomRight_comp K

def tensorLeft [MonoidalLeftAction SSet.{0} C] (X : C) : SSet.{0} ⥤ C where
  obj K := K ⊙ₗ X
  map f := f ⊵ₗ X
  map_id _ := MonoidalLeftAction.id_actionHomLeft _ _
  map_comp f g := MonoidalLeftAction.comp_actionHomLeft f g X

noncomputable def tensorPush [MonoidalLeftAction SSet.{0} C]
    {K T : SSet.{0}} {X Y : C} (u : K ⟶ T) (f : X ⟶ Y) :
    pushout (u ⊵ₗ X) (K ⊴ₗ f) ⟶ T ⊙ₗ Y :=
  pushout.desc (T ⊴ₗ f) (u ⊵ₗ Y) (MonoidalLeftAction.action_exchange u f).symm

def SimplicialModel : Prop :=
  ∃ a : MonoidalLeftAction SSet.{0} C, letI := a
    (∀ K : SSet.{0}, (tensorRight C K).IsLeftAdjoint) ∧
    (∀ X : C, (tensorLeft C X).IsLeftAdjoint) ∧
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → ∀ n : ℕ,
      Cofibration (tensorPush C (SSet.boundary n).ι f) ∧
      (WeakEquivalence f → WeakEquivalence (tensorPush C (SSet.boundary n).ι f))) ∧
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → ∀ (n : ℕ) (i : Fin (n + 2)),
      trivialCofibrations C (tensorPush C (SSet.horn (n + 1) i).ι f))

structure Context : Prop where
  presentable : IsLocallyPresentable.{0} C
  cofGenerated : GeneratedByCofibrant C (trivialFibrations C)
  trivialCofGenerated : GeneratedByCofibrant C (fibrations C)
  simplicial : SimplicialModel C
  fibrant : ∀ X : C, IsFibrant X
  rightProper : (weakEquivalences C).IsStableUnderBaseChangeAgainst (fibrations C)

end

def InducesEquivalence {C D : Type} [SmallCategory C] [SmallCategory D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) : Prop :=
  ∃ (Q : C ⥤ C) (q : Q ⟶ 𝟭 C),
    (∀ X : C, IsCofibrant (Q.obj X) ∧ trivialFibrations C (q.app X)) ∧
    ∃ (H₁ H₃ : Type) (_ : SmallCategory H₁) (_ : SmallCategory H₃)
      (h₁ : C ⥤ H₁) (h₃ : D ⥤ H₃) (e : H₁ ≌ H₃),
      h₁.IsLocalization (weakEquivalences C) ∧ h₃.IsLocalization (weakEquivalences D) ∧
      Nonempty (h₁ ⋙ e.functor ≅ Q ⋙ F ⋙ h₃)

theorem main :
    ∀ (C₁ C₂ C₃ : Type) [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
      [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃],
      Context C₁ → Context C₂ → Context C₃ →
      (weakEquivalences C₃).IsStableUnderCobaseChangeAgainst (cofibrations C₃) →
      ∀ (L₁ : C₂ ⥤ C₁) (R₁ : C₁ ⥤ C₂) (L₂ : C₂ ⥤ C₃) (R₂ : C₃ ⥤ C₂)
        (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂),
        RightQuillen R₁ → RightQuillen R₂ → QuillenCriterion a₂ → R₂.IsLeftAdjoint →
        ReflectsWeak R₁ → ReflectsWeak R₂ →
        ∀ F : C₁ ⥤ C₃, F = R₁ ⋙ L₂ → ¬ F.IsLeftAdjoint → ¬ F.IsRightAdjoint →
          InducesEquivalence F → QuillenCriterion a₁ := by
  sorry

end OMA.S_mo_310340
