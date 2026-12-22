import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
Formalization of MathOverflow 163397:
Pseudofunctors of 2-variables and Gray tensor product of bicategories.

A pseudofunctor of two variables between bicategories A, B, C consists of two
families of pseudofunctors hor a : B ⥤ᵖ C and ver b : A ⥤ᵖ C agreeing on
objects, together with invertible 2-cells swap α β witnessing pseudocommutativity
of horizontal and vertical 1-morphisms and satisfying the cubical coherence laws
(naturality in 2-cells and horizontal/vertical composition hexagons), without
requiring swap α β to be the identity when α or β is an identity 1-morphism.

The question asks whether there exists a tensor product bicategory A ⊗ B such
that pseudofunctors of two variables A, B → C correspond to single pseudofunctors
A ⊗ B → C. The answer is negative: even for A = B = ArrowBicat (the walking
arrow 1-category viewed as a locally discrete bicategory), no small bicategory T
represents TwoVarPseudofunctor ArrowBicat ArrowBicat C for all small bicategories C.
-/

namespace OMA.S_mo_163397

open CategoryTheory

/-- Transport a 1-morphism along equalities of its source and target objects. -/
def trHom {C : Type*} [Bicategory C] {x x' y y' : C}
    (hx : x = x') (hy : y = y') (f : x ⟶ y) : x' ⟶ y' :=
  hx ▸ hy ▸ f

/-- Transport a 2-morphism along equalities of its source and target objects. -/
def trHom₂ {C : Type*} [Bicategory C] {x x' y y' : C}
    (hx : x = x') (hy : y = y') {f g : x ⟶ y} (η : f ⟶ g) :
    trHom hx hy f ⟶ trHom hx hy g := by
  subst hx; subst hy; exact η

/-- Transport a 2-isomorphism along equalities of its source and target objects. -/
def trIso₂ {C : Type*} [Bicategory C] {x x' y y' : C}
    (hx : x = x') (hy : y = y') {f g : x ⟶ y} (e : f ≅ g) :
    trHom hx hy f ≅ trHom hx hy g := by
  subst hx; subst hy; exact e

/-- Canonical 2-isomorphism identifying transported composition with composed transports. -/
def trHomCompIso {C : Type*} [Bicategory C] {x x' y y' z z' : C}
    (hx : x = x') (hy : y = y') (hz : z = z') (f : x ⟶ y) (g : y ⟶ z) :
    trHom hx hz (f ≫ g) ≅ trHom hx hy f ≫ trHom hy hz g := by
  subst hx; subst hy; subst hz; exact Iso.refl _

/--
A pseudofunctor of two variables from bicategories A and B to a bicategory C,
following Gray's quasi-functor / Gordon-Power-Street's cubical pseudofunctor
without the normalization axiom on identity 1-morphisms.
-/
structure TwoVarPseudofunctor
    (A : Type*) [Bicategory A]
    (B : Type*) [Bicategory B]
    (C : Type*) [Bicategory C] where
  obj : A → B → C
  hor : (a : A) → Pseudofunctor B C
  ver : (b : B) → Pseudofunctor A C
  hor_obj : ∀ (a : A) (b : B), (hor a).obj b = obj a b
  ver_obj : ∀ (a : A) (b : B), (ver b).obj a = obj a b
  swap : ∀ {a a' : A} {b b' : B} (α : a ⟶ a') (β : b ⟶ b'),
    trHom (hor_obj a b) (hor_obj a b') ((hor a).map β) ≫
      trHom (ver_obj a b') (ver_obj a' b') ((ver b').map α) ≅
    trHom (ver_obj a b) (ver_obj a' b) ((ver b).map α) ≫
      trHom (hor_obj a' b) (hor_obj a' b') ((hor a').map β)
  swap_natural_left : ∀ {a a' : A} {b b' : B} {α₁ α₂ : a ⟶ a'} (η : α₁ ⟶ α₂) (β : b ⟶ b'),
    Bicategory.whiskerLeft (trHom (hor_obj a b) (hor_obj a b') ((hor a).map β))
      (trHom₂ (ver_obj a b') (ver_obj a' b') ((ver b').map₂ η)) ≫ (swap α₂ β).hom =
    (swap α₁ β).hom ≫
      Bicategory.whiskerRight (trHom₂ (ver_obj a b) (ver_obj a' b) ((ver b).map₂ η))
        (trHom (hor_obj a' b) (hor_obj a' b') ((hor a').map β))
  swap_natural_right : ∀ {a a' : A} {b b' : B} (α : a ⟶ a') {β₁ β₂ : b ⟶ b'} (θ : β₁ ⟶ β₂),
    Bicategory.whiskerRight (trHom₂ (hor_obj a b) (hor_obj a b') ((hor a).map₂ θ))
      (trHom (ver_obj a b') (ver_obj a' b') ((ver b').map α)) ≫ (swap α β₂).hom =
    (swap α β₁).hom ≫
      Bicategory.whiskerLeft (trHom (ver_obj a b) (ver_obj a' b) ((ver b).map α))
        (trHom₂ (hor_obj a' b) (hor_obj a' b') ((hor a').map₂ θ))
  swap_comp_left : ∀ {a₀ a₁ a₂ : A} {b b' : B}
      (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (β : b ⟶ b'),
    Bicategory.whiskerLeft (trHom (hor_obj a₀ b) (hor_obj a₀ b') ((hor a₀).map β))
      ((trIso₂ (ver_obj a₀ b') (ver_obj a₂ b') ((ver b').mapComp α₁ α₂)).hom ≫
        (trHomCompIso (ver_obj a₀ b') (ver_obj a₁ b') (ver_obj a₂ b')
          ((ver b').map α₁) ((ver b').map α₂)).hom) ≫
      (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight (swap α₁ β).hom _ ≫
      (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft _ (swap α₂ β).hom ≫
      (Bicategory.associator _ _ _).inv =
    (swap (α₁ ≫ α₂) β).hom ≫
      Bicategory.whiskerRight
        ((trIso₂ (ver_obj a₀ b) (ver_obj a₂ b) ((ver b).mapComp α₁ α₂)).hom ≫
          (trHomCompIso (ver_obj a₀ b) (ver_obj a₁ b) (ver_obj a₂ b)
            ((ver b).map α₁) ((ver b).map α₂)).hom)
        (trHom (hor_obj a₂ b) (hor_obj a₂ b') ((hor a₂).map β))
  swap_comp_right : ∀ {a a' : A} {b₀ b₁ b₂ : B}
      (α : a ⟶ a') (β₁ : b₀ ⟶ b₁) (β₂ : b₁ ⟶ b₂),
    Bicategory.whiskerRight
      ((trIso₂ (hor_obj a b₀) (hor_obj a b₂) ((hor a).mapComp β₁ β₂)).hom ≫
        (trHomCompIso (hor_obj a b₀) (hor_obj a b₁) (hor_obj a b₂)
          ((hor a).map β₁) ((hor a).map β₂)).hom)
      (trHom (ver_obj a b₂) (ver_obj a' b₂) ((ver b₂).map α)) ≫
      (Bicategory.associator _ _ _).hom ≫
      Bicategory.whiskerLeft _ (swap α β₂).hom ≫
      (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight (swap α β₁).hom _ ≫
      (Bicategory.associator _ _ _).hom =
    (swap α (β₁ ≫ β₂)).hom ≫
      Bicategory.whiskerLeft (trHom (ver_obj a b₀) (ver_obj a' b₀) ((ver b₀).map α))
        ((trIso₂ (hor_obj a' b₀) (hor_obj a' b₂) ((hor a').mapComp β₁ β₂)).hom ≫
          (trHomCompIso (hor_obj a' b₀) (hor_obj a' b₁) (hor_obj a' b₂)
            ((hor a').map β₁) ((hor a').map β₂)).hom)

/-- The walking arrow 1-category (false ≤ true) as a locally discrete bicategory. -/
def ArrowBicat : Type := Bool

/-- 1-morphisms in the walking arrow bicategory. -/
def ArrowHom : ArrowBicat → ArrowBicat → Type
  | false, false => PUnit
  | false, true  => PUnit
  | true,  true  => PUnit
  | true,  false => PEmpty

instance instCategoryArrowHom (a b : ArrowBicat) : Category.{0, 0} (ArrowHom a b) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance instBicategoryArrowBicat : Bicategory.{0, 0} ArrowBicat where
  Hom := ArrowHom
  id a := match a with | false => PUnit.unit | true => PUnit.unit
  comp {a b c} f g :=
    match a, b, c, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true,  _, _ => PUnit.unit
    | false, true,  true,  _, _ => PUnit.unit
    | true,  true,  true,  _, _ => PUnit.unit
  homCategory := instCategoryArrowHom
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

/--
Main theorem for MO 163397:
No small bicategory T represents pseudofunctors of two variables
ArrowBicat, ArrowBicat → C as single pseudofunctors T → C for all small bicategories C.
-/
theorem main :
    ¬ ∃ (T : Type) (_ : Bicategory.{0, 0} T),
      ∀ (C : Type) [Bicategory.{0, 0} C],
        Nonempty (Pseudofunctor T C ≃ TwoVarPseudofunctor ArrowBicat ArrowBicat C) := by
  sorry

end OMA.S_mo_163397
