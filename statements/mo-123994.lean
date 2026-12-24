import Mathlib

namespace OMA.S_mo_123994

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe u v w v' w'

variable {k : Type u} [Field k]

/-- A right coaction on a finite-dimensional vector space. -/
structure Coaction (A : CommHopfAlgCat.{u} k) (V : FGModuleCat.{u} k) where
  map : V →ₗ[k] V ⊗[k] A
  counit : (TensorProduct.rid k V).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id Coalgebra.counit ∘ₗ map = LinearMap.id
  coassoc : (TensorProduct.assoc k V A A).toLinearMap ∘ₗ
    TensorProduct.map map LinearMap.id ∘ₗ map =
    TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ map

/-- The intertwining equation for a linear map. -/
def Intertwines {A : CommHopfAlgCat.{u} k} {V W : FGModuleCat.{u} k}
    (c : V →ₗ[k] V ⊗[k] A) (d : W →ₗ[k] W ⊗[k] A) (f : V ⟶ W) : Prop :=
  d ∘ₗ f.hom.hom = TensorProduct.map f.hom.hom LinearMap.id ∘ₗ c

/-- Finite-dimensional representations of the affine group scheme with coordinate algebra A. -/
structure Rep (A : CommHopfAlgCat.{u} k) where
  V : FGModuleCat.{u} k
  coaction : Coaction A V

instance (A : CommHopfAlgCat.{u} k) : Category (Rep A) where
  Hom V W := { f : V.V ⟶ W.V // Intertwines V.coaction.map W.coaction.map f }
  id V := ⟨𝟙 V.V, by simp [Intertwines]⟩
  comp {X Y Z} f g := ⟨f.val ≫ g.val, by
    have hf := f.property
    have hg := g.property
    dsimp [Intertwines] at hf hg ⊢
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf]
    have ht := TensorProduct.map_comp g.val.hom.hom (LinearMap.id : A →ₗ[k] A)
      f.val.hom.hom LinearMap.id
    rw [LinearMap.id_comp] at ht
    rw [ht, LinearMap.comp_assoc]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def fiber (A : CommHopfAlgCat.{u} k) : Rep A ⥤ FGModuleCat.{u} k where
  obj V := V.V
  map f := f.val

/-- A lift to representations with specified underlying vector spaces and linear maps. -/
structure FiberLift {C : Type v} [Category.{w} C] (A : CommHopfAlgCat.{u} k)
    (F : C ⥤ FGModuleCat.{u} k) where
  coaction (X : C) : Coaction A (F.obj X)
  naturality {X Y : C} (f : X ⟶ Y) :
    Intertwines (coaction X).map (coaction Y).map (F.map f)

def FiberLift.functor {C : Type v} [Category.{w} C] {A : CommHopfAlgCat.{u} k}
    {F : C ⥤ FGModuleCat.{u} k} (L : FiberLift A F) : C ⥤ Rep A where
  obj X := ⟨F.obj X, L.coaction X⟩
  map f := ⟨F.map f, L.naturality f⟩
  map_id X := Subtype.ext (F.map_id X)
  map_comp f g := Subtype.ext (F.map_comp f g)

def corestrict {A B : CommHopfAlgCat.{u} k} (m : A ⟶ B) {V : FGModuleCat.{u} k}
    (c : Coaction A V) : Coaction B V where
  map := TensorProduct.map LinearMap.id (m.hom : A →ₗ[k] B) ∘ₗ c.map
  counit := by
    have ht := TensorProduct.map_comp (LinearMap.id : V →ₗ[k] V)
      (Coalgebra.counit : B →ₗ[k] k) LinearMap.id (m.hom : A →ₗ[k] B)
    rw [LinearMap.id_comp, CoalgHomClass.counit_comp m.hom] at ht
    rw [← LinearMap.comp_assoc c.map (TensorProduct.map _ _) (TensorProduct.map _ _), ← ht]
    exact c.counit
  coassoc := by
    let f : A →ₗ[k] B := m.hom
    change (TensorProduct.assoc k V B B).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id f ∘ₗ c.map) LinearMap.id ∘ₗ
        (TensorProduct.map LinearMap.id f ∘ₗ c.map) =
      TensorProduct.map LinearMap.id Coalgebra.comul ∘ₗ
        (TensorProduct.map LinearMap.id f ∘ₗ c.map)
    have h : (TensorProduct.assoc k V B B).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map LinearMap.id f) f =
        TensorProduct.map LinearMap.id (TensorProduct.map f f) ∘ₗ
          (TensorProduct.assoc k V A A).toLinearMap := by
      ext x a a'
      simp
    have h₁ := TensorProduct.map_comp (TensorProduct.map (LinearMap.id : V →ₗ[k] V) f)
      f c.map (LinearMap.id : A →ₗ[k] A)
    have h₂ := TensorProduct.map_comp
      (TensorProduct.map (LinearMap.id : V →ₗ[k] V) f ∘ₗ c.map)
      (LinearMap.id : B →ₗ[k] B) LinearMap.id f
    simp only [LinearMap.comp_id, LinearMap.id_comp] at h₁ h₂
    have h₃ := TensorProduct.map_comp (LinearMap.id : V →ₗ[k] V)
      (TensorProduct.map f f) LinearMap.id (Coalgebra.comul : A →ₗ[k] A ⊗[k] A)
    have h₄ := TensorProduct.map_comp (LinearMap.id : V →ₗ[k] V)
      (Coalgebra.comul : B →ₗ[k] B ⊗[k] B) LinearMap.id f
    rw [LinearMap.id_comp, show TensorProduct.map f f ∘ₗ Coalgebra.comul =
      Coalgebra.comul ∘ₗ f from CoalgHomClass.map_comp_comul m.hom] at h₃
    rw [LinearMap.id_comp] at h₄
    rw [h₄] at h₃
    rw [← LinearMap.comp_assoc c.map (TensorProduct.map _ _) (TensorProduct.map _ _),
      ← h₂, h₁]
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (TensorProduct.assoc k V B B).toLinearMap,
      h, LinearMap.comp_assoc, c.coassoc, ← LinearMap.comp_assoc c.map, ← h₃,
      LinearMap.comp_assoc]

/-- Pullback of representations along the group map with coordinate map m. -/
def restrict {A B : CommHopfAlgCat.{u} k} (m : A ⟶ B) : Rep A ⥤ Rep B :=
  FiberLift.functor (F := fiber A) {
    coaction := fun V => corestrict m V.coaction
    naturality := by
      intro V W f
      have hf := f.property
      dsimp [Intertwines, corestrict, fiber] at hf ⊢
      simp only [LinearMap.comp_assoc, hf]
      have h₁ := TensorProduct.map_comp (LinearMap.id : W.V →ₗ[k] W.V)
        (m.hom : A →ₗ[k] B) f.val.hom.hom LinearMap.id
      have h₂ := TensorProduct.map_comp f.val.hom.hom (LinearMap.id : B →ₗ[k] B)
        LinearMap.id (m.hom : A →ₗ[k] B)
      simp only [LinearMap.id_comp, LinearMap.comp_id] at h₁ h₂
      rw [← LinearMap.comp_assoc V.coaction.map, ← LinearMap.comp_assoc V.coaction.map,
        ← h₁, ← h₂] }

noncomputable def unitCoaction (A : CommHopfAlgCat.{u} k) :
    (𝟙_ (FGModuleCat.{u} k) : FGModuleCat k) →ₗ[k]
      (𝟙_ (FGModuleCat.{u} k) : FGModuleCat k) ⊗[k] A :=
  (TensorProduct.mk k k A).flip 1

noncomputable def tensorCoaction {A : CommHopfAlgCat.{u} k} {V W : FGModuleCat.{u} k}
    (c : V →ₗ[k] V ⊗[k] A) (d : W →ₗ[k] W ⊗[k] A) :
    (V ⊗ W : FGModuleCat k) →ₗ[k] (V ⊗ W : FGModuleCat k) ⊗[k] A :=
  TensorProduct.map LinearMap.id (LinearMap.mul' k A) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V A W A).toLinearMap ∘ₗ TensorProduct.map c d

/-- The tensor constraints of the fiber functor intertwine the indicated coactions. -/
def FiberLift.IsTensor {C : Type v} [Category.{w} C] [MonoidalCategory C]
    {A : CommHopfAlgCat.{u} k} {F : C ⥤ FGModuleCat.{u} k}
    [F.Monoidal] (L : FiberLift A F) : Prop :=
  Intertwines (unitCoaction A) (L.coaction (𝟙_ C)).map (Functor.LaxMonoidal.ε F) ∧
  ∀ X Y : C,
    Intertwines (tensorCoaction (L.coaction X).map (L.coaction Y).map)
      (L.coaction (X ⊗ Y)).map (Functor.LaxMonoidal.μ F X Y)

/-- Preservation of the unit and tensor product, tested on their underlying linear maps. -/
def FiberLift.PreservesRepTensor {A B : CommHopfAlgCat.{u} k}
    (L : FiberLift B (fiber A)) : Prop :=
  (∀ (X : Rep A) (f : 𝟙_ (FGModuleCat.{u} k) ⟶ X.V),
    Intertwines (unitCoaction A) X.coaction.map f →
    Intertwines (unitCoaction B) (L.coaction X).map f) ∧
  ∀ (X Y Z : Rep A) (f : X.V ⊗ Y.V ⟶ Z.V),
    Intertwines (tensorCoaction X.coaction.map Y.coaction.map) Z.coaction.map f →
    Intertwines (tensorCoaction (L.coaction X).map (L.coaction Y).map)
      (L.coaction Z).map f

/-- A tensor functor that strictly commutes with the forgetful fiber functors. -/
def IsTensorOverFiber {A B : CommHopfAlgCat.{u} k} (T : Rep A ⥤ Rep B) : Prop :=
  ∃ L : FiberLift B (fiber A), L.functor = T ∧ L.PreservesRepTensor

/-- The correspondence in the question's theorem (1) for the two given affine group schemes. -/
def RestrictionCorrespondence (A B : CommHopfAlgCat.{u} k) : Prop :=
  (∀ m : A ⟶ B, IsTensorOverFiber (restrict m)) ∧
  Function.Injective (restrict (A := A) (B := B)) ∧
  ∀ T : Rep A ⥤ Rep B, IsTensorOverFiber T → ∃ m : A ⟶ B, restrict m = T

/--
Tannaka Duality, asked by stefan at https://mathoverflow.net/questions/123994.

Given the reconstruction equivalences for two neutral Tannakian categories with
fiber functors over a field k, and a k-linear tensor functor b between them
commuting with the fibers, there is exactly one homomorphism from the target
Tannaka group to the source Tannaka group whose pullback composed with the source
equivalence equals b followed by the target equivalence.

The phrase neutral Tannaka category uses the usual rigid abelian k-linear
symmetric monoidal category with an exact faithful k-linear tensor fiber functor.
Exactness is expressed by preservation of finite limits and colimits. Faithful
k-linear tensor fibers also give bilinearity of tensor and End(1) = k.
The reconstruction data in (2) are presented by A and B, the coordinate Hopf
algebras of the two Tannaka groups, and α and α', the forward functors of the
given reconstruction equivalences. Each lift uses the same underlying vector
spaces and linear maps as its fiber functor. The structure maps on the tensor
unit and product are the fiber functor's structure maps with equivariance.
Finite-dimensional representations in (1) and (2) are right comodules over the
commutative coordinate Hopf algebra. A group homomorphism acts on coordinate Hopf
algebras in the opposite direction, and its pullback corestricts the coaction.
The tensor product coaction multiplies the two coordinate factors.
The hypothesis RestrictionCorrespondence grants (1) for this pair of groups.
A lift over the forgetful functor is k-linear and its tensor compatibility is
expressed by preservation of the intertwiners from the unit and tensor products.

For b, commuting with the fibers is equality of the fiber composites, compatible
with their tensor structures via the equality-induced natural transformation.
This uses the strict reading in the paragraph discussing (1) and in stefan's reply
about restriction along the inner automorphism.
The question explicitly requires strict equality in the conclusion, which is Lean
equality of functors on the specified representation model. Their tensor
constraints are determined by the compatible constraints on their common fiber
composite, since the forgetful functor is faithful.

Controls: for the trivial constant group scheme and the constant group scheme S3
over the field with two elements, enumerated the group endomorphisms and compared
all pullback action matrices in the permutation representation with those for
conjugation by a transposition in S3 and by the identity in the trivial group.
Exactly one endomorphism matched in each case. In S3 the identity and conjugation
gave four different action matrices, and the transposition matrix intertwined
the two actions, as in the question's example.

Not stated here: the final paragraph's composition diagram is motivation for the
central existence and uniqueness question and is a separate assertion.
-/
theorem main :
    ∀ {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
      [Abelian C] [Abelian D] [Linear k C] [Linear k D]
      [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
      [RigidCategory C] [RigidCategory D]
      (ω : C ⥤ FGModuleCat.{u} k) (ω' : D ⥤ FGModuleCat.{u} k)
      [ω.Faithful] [ω'.Faithful] [ω.Linear k] [ω'.Linear k]
      [PreservesFiniteLimits ω] [PreservesFiniteLimits ω']
      [PreservesFiniteColimits ω] [PreservesFiniteColimits ω']
      [ω.Braided] [ω'.Braided]
      (A B : CommHopfAlgCat.{u} k)
      (α : FiberLift A ω) (α' : FiberLift B ω')
      [α.functor.IsEquivalence] [α'.functor.IsEquivalence],
      α.IsTensor → α'.IsTensor →
      RestrictionCorrespondence A B →
      ∀ (b : C ⥤ D) [b.Linear k] [b.Braided]
        (h : b ⋙ ω' = ω),
        NatTrans.IsMonoidal (eqToHom h) →
        ∃! m : A ⟶ B, b ⋙ α'.functor = α.functor ⋙ restrict m := by
  sorry

end OMA.S_mo_123994
