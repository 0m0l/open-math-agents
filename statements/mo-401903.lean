import Mathlib

/-!
# Is there a fusion subcategory in sphericalization tensor equivalent to the original one?

Source: https://mathoverflow.net/questions/401903
Asked by Jingcheng Dong.
Credit: @evnsnclr

The first question asks whether every spherical fusion category has a fusion
subcategory of its sphericalization tensor equivalent to the original category.

Not stated here: the second question about the two spherical structures in the
integral Frobenius–Perron dimension case concerns a separate issue. The request
for a construction in the first question is addressed by the existence claim.

The opening sentence uses fusion category in the sense of the introduction of
Etingof, Nikshych and Ostrik, On fusion categories, cited in the question. The
base field is algebraically closed of characteristic zero. The tensor unit is
simple and nonzero, Hom spaces are finite dimensional, and objects are finite
direct sums from a finite list of simple isomorphism classes. Spherical means
that a monoidal pivotal isomorphism has equal left and right traces.

The question specifies the canonical fourth-dual isomorphism and says that its
square roots on each simple object carry the canonical spherical structure.
We specify that isomorphism by its monoidality and the resulting intrinsic
condition that each simple has a square root with equal left and right
dimensions. See ENO Remark 3.1 and Proposition 5.14. We use the right-dual
convention for the star in the question. Over the
base field, any two isomorphisms from a simple to its double dual differ by a
nonzero scalar. The two trace values for such an isomorphism and its inverse
are nonzero by semisimplicity and rigidity. Thus balanced isomorphisms differ
only by a sign, and their square is independent of the sign. Naturality and
semisimplicity then determine the isomorphism on all objects.

The tensor equivalence onto a fusion subcategory is expressed by a fully
faithful linear strong monoidal embedding. Its replete essential image is closed
under finite sums, summands and duals because the domain is a fusion category.
We write the embedding in terms of its composite with the forgetful functor,
with one lift for each object and the intertwining conditions for morphisms,
the unit comparison and the tensor comparison. Fullness is tested against all
intertwining maps in the sphericalization.

Controls: Enumerated all sign characters for vector spaces graded by cyclic
groups of orders 1 through 4. Checked the fourth-dual equation, dual signs and
tensor products on simples. Compared graded Hom dimensions with the dimensions
after keeping only intertwining maps between the lifts, for all pairs of
objects with each graded multiplicity at most 2.

Answer: https://mathoverflow.net/a/420690
-/

namespace OMA.S_mo_401903

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

abbrev dual (X : C) : C :=
  (RightRigidCategory.rightDual X).rightDual

abbrev dualMap {X Y : C} (f : X ⟶ Y) : dual Y ⟶ dual X :=
  @rightAdjointMate C _ _ X Y (RightRigidCategory.rightDual X)
    (RightRigidCategory.rightDual Y) f

abbrev dualPair (X : C) : ExactPairing X (dual X) :=
  (RightRigidCategory.rightDual X).exact

def dualIso {X Y : C} (f : X ≅ Y) : dual Y ≅ dual X where
  hom := dualMap f.hom
  inv := dualMap f.inv
  hom_inv_id := by
    simp only [dualMap, ← comp_rightAdjointMate, f.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by
    simp only [dualMap, ← comp_rightAdjointMate, f.hom_inv_id, rightAdjointMate_id]

def doubleDual (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] : C ⥤ C where
  obj X := dual (dual X)
  map f := dualMap (dualMap f)
  map_id X := by
    change dualMap (dualMap (𝟙 X)) = 𝟙 _
    simp only [dualMap, rightAdjointMate_id]
  map_comp f g := by
    change dualMap (dualMap (f ≫ g)) = dualMap (dualMap f) ≫ dualMap (dualMap g)
    simp only [dualMap, comp_rightAdjointMate]

abbrev rightDualTensor (X Y : C) : dual (X ⊗ Y) ≅ dual Y ⊗ dual X :=
  @rightDualTensorIso C _ _ X Y (RightRigidCategory.rightDual X)
    (RightRigidCategory.rightDual Y) (RightRigidCategory.rightDual (X ⊗ Y))

def doubleDualTensor (X Y : C) :
    (doubleDual C).obj X ⊗ (doubleDual C).obj Y ≅ (doubleDual C).obj (X ⊗ Y) :=
  (rightDualTensor (dual Y) (dual X)).symm ≪≫ dualIso (rightDualTensor X Y)

def doubleDualUnit : 𝟙_ C ≅ (doubleDual C).obj (𝟙_ C) :=
  let d : dual (𝟙_ C) ≅ 𝟙_ C :=
    rightDualIso (dualPair (𝟙_ C)) (exactPairingUnit (C := C))
  d.symm ≪≫ dualIso d

def traceToDoubleDual {X : C} (f : X ⟶ (doubleDual C).obj X) :
    𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ X (dual X) (dualPair X) ≫
    (f ▷ dual X) ≫ @ExactPairing.evaluation C _ _ (dual X) (dual (dual X)) (dualPair (dual X))

def traceFromDoubleDual {X : C} (f : (doubleDual C).obj X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ (dual X) (dual (dual X)) (dualPair (dual X)) ≫
    (dual X ◁ f) ≫ @ExactPairing.evaluation C _ _ X (dual X) (dualPair X)

def IsSpherical (j : 𝟭 C ≅ doubleDual C) : Prop :=
  j.hom.app (𝟙_ C) = (doubleDualUnit (C := C)).hom ∧
  (∀ X Y : C, j.hom.app (X ⊗ Y) =
    (j.hom.app X ⊗ₘ j.hom.app Y) ≫ (doubleDualTensor X Y).hom) ∧
  ∀ (X : C) (f : X ⟶ X),
    traceToDoubleDual (f ≫ j.hom.app X) = traceFromDoubleDual (j.inv.app X ≫ f)

structure CanonicalFourthDual (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Preadditive C] where
  iso : 𝟭 C ≅ doubleDual C ⋙ doubleDual C
  unit : iso.hom.app (𝟙_ C) =
    (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (doubleDualUnit (C := C)).hom
  tensor (X Y : C) : iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫
      (doubleDualTensor ((doubleDual C).obj X) ((doubleDual C).obj Y)).hom ≫
      (doubleDual C).map (doubleDualTensor X Y).hom
  balanced (X : C) (hX : Simple X) :
    ∃ a : X ≅ (doubleDual C).obj X,
      a.hom ≫ (doubleDual C).map a.hom = iso.hom.app X ∧
      traceToDoubleDual a.hom = traceFromDoubleDual a.inv

structure SphericalizationLift [Preadditive C] (γ : CanonicalFourthDual C) (X : C) where
  iso : X ≅ (doubleDual C).obj X
  square : iso.hom ≫ (doubleDual C).map iso.hom = γ.iso.hom.app X

def Intertwines {X Y : C} (a : X ⟶ (doubleDual C).obj X)
    (b : Y ⟶ (doubleDual C).obj Y) (f : X ⟶ Y) : Prop :=
  a ≫ (doubleDual C).map f = f ≫ b

end

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C]

noncomputable def IsFusion : Prop :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  Simple (𝟙_ C) ∧ (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 ∧
  (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
  ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i) ∧ 𝟙 (S i) ≠ 0) ∧
    ∀ X : C, ∃ (m : ℕ) (s : Fin m → Fin n), Nonempty (X ≅ ⨁ (S ∘ s))

def EmbedsInSphericalization (γ : CanonicalFourthDual C) : Prop :=
  ∃ (F : C ⥤ C) (monoidal : F.Monoidal)
      (L : ∀ X : C, SphericalizationLift γ (F.obj X)),
    letI : F.Monoidal := monoidal
    F.Additive ∧ F.Linear k ∧ F.Faithful ∧
    (∀ (X Y : C) (f : X ⟶ Y), Intertwines (L X).iso.hom (L Y).iso.hom (F.map f)) ∧
    (∀ (X Y : C) (g : F.obj X ⟶ F.obj Y), Intertwines (L X).iso.hom (L Y).iso.hom g →
      ∃ f : X ⟶ Y, F.map f = g) ∧
    Intertwines (doubleDualUnit (C := C)).hom (L (𝟙_ C)).iso.hom
      (Functor.Monoidal.εIso F).hom ∧
    ∀ X Y : C, Intertwines
      (((L X).iso.hom ⊗ₘ (L Y).iso.hom) ≫ (doubleDualTensor (F.obj X) (F.obj Y)).hom)
      (L (X ⊗ Y)).iso.hom (Functor.Monoidal.μIso F X Y).hom

end

theorem main :
    ∀ (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
      [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
      (γ : CanonicalFourthDual C),
      IsFusion (k := k) (C := C) →
        (∃ j : 𝟭 C ≅ doubleDual C, IsSpherical j) →
        EmbedsInSphericalization (k := k) γ := by
  sorry

end OMA.S_mo_401903
