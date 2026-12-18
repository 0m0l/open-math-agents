import Mathlib

/-!
# Permutative Gray monoid that can not be strictified

Source — https://mathoverflow.net/questions/469619, asked by jonb25.

The permutative Gray monoid in Schommer-Pries’s Example 2.30 is not
symmetric monoidally biequivalent to any permutative 2-category.

The question identifies the source D by Example 2.30 of
https://arxiv.org/abs/1112.1000. We use its suspension presentation from
Lemma 2.30 and Example 2.31 of https://arxiv.org/abs/1606.07032.
There is one object, the tensor unit. The category `Parity` is its endomorphism
category. Its objects are the two 1-cells, its arrows are the 2-cells, and its
tensor is horizontal composition. Both compositions are addition mod 2 on
their respective labels. The Gray interchanger is multiplication mod 2 on the
1-cell labels, so only the pair of nonidentity 1-cells gives a nonidentity
interchanger. The symmetry at the sole object is the identity.

The question uses permutative 2-category in the sense of the cited Gurski,
Johnson and Osorno paper, Definition 3.45 of https://arxiv.org/abs/1503.07824.
Its tensor is a strict 2-functor from the cartesian product, with strict unit
and associativity and 2-natural symmetry. Mathlib represents strict coherence
using isomorphisms from equalities. The fields on 2-cells record functoriality
and naturality with the boundary 1-cells identified by the equations on 1-cells.

The question asks about categorical equivalence of these symmetric monoidal
objects. The local description of biequivalence uses the tensor unit because
the source has only that object. A symmetric monoidal biequivalence induces
a braided strong monoidal equivalence on unit endomorphisms, using its unit
constraint to identify the image of the source unit with the target unit.
Conversely, suspending that braided equivalence gives a symmetric monoidal
biequivalence onto the full one-object sub-2-category on the target unit
(Lemmas 2.30 and 2.33 of https://arxiv.org/abs/1606.07032 and the functor
construction preceding Theorem 2.15 of https://arxiv.org/abs/0706.2307).
The strong monoidal constraints give the pseudofunctor constraints, and the
braiding equation gives compatibility with the interchanger. The inclusion is
a symmetric monoidal biequivalence precisely when every target object is
equivalent to the target unit. The target interchanger there is the identity
after the strict interchange identification, expressed by `eqToHom`.
The target ranges over arbitrary object, 1-cell and 2-cell universes.

Not stated here: The comparison of weak equivalences and the edit about
realization functors are separate from the categorical non-strictification claim.

Controls — Enumerated the four interchanger labels and compared them with
the identity except at the pair (1, 1) from Example 2.30. Checked symmetry for
all four pairs, each hexagon on all eight triples, and tensor preservation
of vertical composition on all sixteen quadruples of 2-cell labels mod 2.
Lean also checked that the source coherence isomorphisms are induced by
equalities, that braiding with the unit has label zero, and that the
self-braiding of the nonunit 1-cell differs from the identity.
-/

namespace OMA.S_mo_469619

open CategoryTheory
open scoped MonoidalCategory

universe u v w

/-- The objects in the category suspended in Schommer-Pries's Example 2.30. -/
structure Parity where
  value : ZMod 2

/-- The two endomorphisms of each object, and no arrows between distinct objects. -/
structure ParityHom (X Y : Parity) where
  endpoints : X = Y
  value : ZMod 2

instance : Category Parity where
  Hom := ParityHom
  id X := ⟨rfl, 0⟩
  comp f g := ⟨f.endpoints.trans g.endpoints, f.value + g.value⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [add_assoc]

abbrev parityTensor (X Y : Parity) : Parity := ⟨X.value + Y.value⟩
abbrev parityUnit : Parity := ⟨0⟩

def parityTensorHom {X Y X' Y' : Parity} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ParityHom (parityTensor X X') (parityTensor Y Y') :=
  ⟨congrArg₂ parityTensor f.endpoints g.endpoints, f.value + g.value⟩

def parityCoherence {X Y : Parity} (h : X = Y) : X ≅ Y where
  hom := ⟨h, 0⟩
  inv := ⟨h.symm, 0⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

instance : MonoidalCategoryStruct Parity where
  tensorObj := parityTensor
  whiskerLeft X {_ _} f := parityTensorHom (𝟙 X) f
  whiskerRight {_ _} f X := parityTensorHom f (𝟙 X)
  tensorHom := parityTensorHom
  tensorUnit := parityUnit
  associator X Y Z := parityCoherence (by cases X; cases Y; cases Z; simp [add_assoc])
  leftUnitor X := parityCoherence (by cases X; simp)
  rightUnitor X := parityCoherence (by cases X; simp)

def parityHomExt {X Y : Parity} {f g : ParityHom X Y} (h : f.value = g.value) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

instance : MonoidalCategory Parity := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := by intros; apply parityHomExt; rfl)
  (id_tensorHom := by intros; rfl)
  (tensorHom_id := by intros; rfl)
  (tensorHom_comp_tensorHom := by
    intro X Y Z X' Y' Z' f g h i
    apply parityHomExt
    change (f.value + g.value) + (h.value + i.value) =
      (f.value + h.value) + (g.value + i.value)
    ac_rfl)
  (associator_naturality := by
    intro X X' X'' Y Y' Y'' f g h
    apply parityHomExt
    change ((f.value + g.value) + h.value) + 0 = 0 + (f.value + (g.value + h.value))
    simp [add_assoc])
  (leftUnitor_naturality := by
    intro X Y f
    apply parityHomExt
    change (0 + f.value) + 0 = 0 + f.value
    simp)
  (rightUnitor_naturality := by
    intro X Y f
    apply parityHomExt
    change (f.value + 0) + 0 = 0 + f.value
    simp)
  (pentagon := by
    intros
    apply parityHomExt
    rfl)
  (triangle := by
    intros
    apply parityHomExt
    rfl)

def parityBraiding (X Y : Parity) : parityTensor X Y ≅ parityTensor Y X where
  hom := ⟨by cases X; cases Y; simp [add_comm], X.value * Y.value⟩
  inv := ⟨by cases X; cases Y; simp [add_comm], -(X.value * Y.value)⟩
  hom_inv_id := by apply parityHomExt; exact add_neg_cancel _
  inv_hom_id := by apply parityHomExt; exact neg_add_cancel _

instance : SymmetricCategory Parity where
  braiding := parityBraiding
  braiding_naturality_right := by
    intro X Y Z f
    have h := f.endpoints
    subst Z
    apply parityHomExt
    change (0 + f.value) + X.value * Y.value = X.value * Y.value + (f.value + 0)
    simp [add_comm]
  braiding_naturality_left := by
    intro X Y f Z
    have h := f.endpoints
    subst Y
    apply parityHomExt
    change (f.value + 0) + X.value * Z.value = X.value * Z.value + (0 + f.value)
    simp [add_comm]
  hexagon_forward := by
    intro X Y Z
    apply parityHomExt
    change 0 + (X.value * (Y.value + Z.value) + 0) =
      (X.value * Y.value + 0) + (0 + (0 + X.value * Z.value))
    ring
  hexagon_reverse := by
    intro X Y Z
    apply parityHomExt
    change 0 + ((X.value + Y.value) * Z.value + 0) =
      (0 + Y.value * Z.value) + (0 + (X.value * Z.value + 0))
    ring
  symmetry := by
    intro X Y
    apply parityHomExt
    change X.value * Y.value + Y.value * X.value = 0
    rw [mul_comm Y.value X.value, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

open Bicategory

/-- Horizontal composition of two cells in a bicategory. -/
def horizontal {B : Type u} [Bicategory.{w, v} B] {X Y Z : B}
    {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (η : f ⟶ f') (θ : g ⟶ g') :
    f ≫ g ⟶ f' ≫ g' :=
  Bicategory.whiskerRight η g ≫ Bicategory.whiskerLeft f' θ

/-- The lift of the symmetric monoidal structure on the underlying category to a permutative
2-category. In each naturality equation for 2-cells, the equalities of the two boundary
1-cells are the corresponding naturality equations in the underlying category. -/
structure PermutativeTwoCategory (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [MonoidalCategory B] [SymmetricCategory B] where
  leftUnit (X : B) : (𝟙_ B) ⊗ X = X
  rightUnit (X : B) : X ⊗ (𝟙_ B) = X
  assoc (X Y Z : B) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  leftUnitor_eq (X : B) : λ_ X = eqToIso (leftUnit X)
  rightUnitor_eq (X : B) : ρ_ X = eqToIso (rightUnit X)
  associator_eq (X Y Z : B) : α_ X Y Z = eqToIso (assoc X Y Z)
  tensor₂ {X Y X' Y' : B} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} :
    (f ⟶ g) → (f' ⟶ g') → (f ⊗ₘ f' ⟶ g ⊗ₘ g')
  tensor₂_id {X Y X' Y' : B} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    tensor₂ (𝟙 f) (𝟙 f') = 𝟙 (f ⊗ₘ f')
  tensor₂_vertical {X Y X' Y' : B} {f g h : X ⟶ Y} {f' g' h' : X' ⟶ Y'}
      (η : f ⟶ g) (θ : g ⟶ h) (η' : f' ⟶ g') (θ' : g' ⟶ h') :
    tensor₂ (η ≫ θ) (η' ≫ θ') = tensor₂ η η' ≫ tensor₂ θ θ'
  tensor₂_horizontal {X Y Z X' Y' Z' : B} {f g : X ⟶ Y} {h i : Y ⟶ Z}
      {f' g' : X' ⟶ Y'} {h' i' : Y' ⟶ Z'}
      (η : f ⟶ g) (θ : h ⟶ i) (η' : f' ⟶ g') (θ' : h' ⟶ i') :
    HEq (tensor₂ (horizontal η θ) (horizontal η' θ'))
      (horizontal (tensor₂ η η') (tensor₂ θ θ'))
  leftUnitor_natural₂ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    HEq (Bicategory.whiskerRight (tensor₂ (𝟙 (𝟙 (𝟙_ B))) η) (λ_ Y).hom)
      (Bicategory.whiskerLeft (λ_ X).hom η)
  rightUnitor_natural₂ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g) :
    HEq (Bicategory.whiskerRight (tensor₂ η (𝟙 (𝟙 (𝟙_ B)))) (ρ_ Y).hom)
      (Bicategory.whiskerLeft (ρ_ X).hom η)
  associator_natural₂ {X Y X' Y' X'' Y'' : B}
      {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {f'' g'' : X'' ⟶ Y''}
      (η : f ⟶ g) (θ : f' ⟶ g') (ι : f'' ⟶ g'') :
    HEq (Bicategory.whiskerRight (tensor₂ (tensor₂ η θ) ι) (α_ Y Y' Y'').hom)
      (Bicategory.whiskerLeft (α_ X X' X'').hom (tensor₂ η (tensor₂ θ ι)))
  symmetry_natural₂ {X Y X' Y' : B} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
      (η : f ⟶ g) (θ : f' ⟶ g') :
    HEq (Bicategory.whiskerRight (tensor₂ η θ) (β_ Y Y').hom)
      (Bicategory.whiskerLeft (β_ X X').hom (tensor₂ θ η))

/-- At the tensor unit of a permutative 2-category, the two orders of composition
agree by strict interchange. -/
def unitEndComm {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [MonoidalCategory B] (f g : EndMonoidal (𝟙_ B)) : f ⊗ g = g ⊗ f := by
  change f ≫ g = g ≫ f
  have exchange := MonoidalCategory.whisker_exchange f g
  have conjugated := congrArg
    (fun k => (λ_ (𝟙_ B)).inv ≫ k ≫ (λ_ (𝟙_ B)).hom) exchange.symm
  have unitIso : (ρ_ (𝟙_ B)) = (λ_ (𝟙_ B)) :=
    Iso.ext MonoidalCategory.unitors_equal.symm
  simpa only [MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id,
    unitIso, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using conjugated

/-- For this suspension, a symmetric monoidal biequivalence into a permutative 2-category
can be specified by its functor on the endomorphism category of the unit. Essential
surjectivity on objects is expressed by adjoint equivalences to the unit. The strong
monoidal functor on the hom category must carry the source braiding to the target
braiding, which for a cartesian tensor is the equality from strict interchange. -/
def BiequivalentToParitySuspension (B : Type u) [Bicategory.{w, v} B]
    [Bicategory.Strict B] [MonoidalCategory B] [SymmetricCategory B]
    (_ : PermutativeTwoCategory B) : Prop :=
  (∀ X : B, Nonempty (Bicategory.Equivalence (𝟙_ B) X)) ∧
    ∃ (F : Parity ⥤ EndMonoidal (𝟙_ B)) (_ : F.Monoidal), F.IsEquivalence ∧
      ∀ X Y : Parity,
        Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
          eqToHom (unitEndComm (F.obj X) (F.obj Y)) ≫ Functor.LaxMonoidal.μ F Y X

theorem main : ∀ (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [MonoidalCategory B] [SymmetricCategory B] (T : PermutativeTwoCategory B),
    ¬ BiequivalentToParitySuspension B T := by
  sorry

end OMA.S_mo_469619
