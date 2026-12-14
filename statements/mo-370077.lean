import Mathlib

/-!
# Fibration on the category of Lie pseudoalgebras implementing comorphisms

Source: https://mathoverflow.net/questions/370077
Credit: @kent234535

Setup of the source. Given a base commutative ring `k`, a Lie pseudoalgebra
(Lie-Rinehart algebra) consists of a commutative `k`-algebra `A`, a `k`-Lie
algebra `g` equipped with an `A`-module structure, and an `A`-linear `k`-Lie
algebra morphism `ρ : g →ₗ[A] Derivation k A A` satisfying the Leibniz rule
`⁅ξ₁, a • ξ₂⁆ = a • ⁅ξ₁, ξ₂⁆ + ρ ξ₁ a • ξ₂`.

A morphism `(A, g) → (B, h)` consists of a `k`-algebra homomorphism `φ : A →ₐ[k] B`
and a `φ`-semilinear Lie algebra homomorphism `Φ : g →ₛₗ[φ] h` compatible with
the anchors: `φ (ρ_A ξ a) = ρ_B (Φ ξ) (φ a)`.

Question 1 asks whether the forgetful functor `LiePs → Alg` sending `(A, g) ↦ A`
and `(φ, Φ) ↦ φ` is a fibration or an opfibration of categories (and Question 2
asks about comorphisms in the dual fibration if so).

Formalization notes.
* Over any nontrivial commutative ring `k`, we define the category
  `LiePseudoalgebra k` and the forgetful functor `forget k : LiePseudoalgebra k ⥤ CommAlgCat k`.
* `IsFibration` and `IsOpfibration` encode Street/Grothendieck (op)fibrations
  (allowing base isomorphisms `e : F.obj X ≅ A`, which is weaker than strict
  equality on objects and hence stronger when negated).
* `main` asserts that for every nontrivial commutative ring `k`, `forget k` is
  neither a fibration nor an opfibration.
-/

namespace OMA.S_mo_370077

open CategoryTheory

/-- A Lie pseudoalgebra (Lie-Rinehart algebra) over a commutative ring `k`. -/
structure LiePseudoalgebra (k : Type) [CommRing k] where
  A : Type
  g : Type
  commRingA : CommRing A
  algebraA : Algebra k A
  lieRingG : LieRing g
  lieAlgebraG : LieAlgebra k g
  moduleAG : Module A g
  isScalarTower : IsScalarTower k A g
  anchor : g →ₗ[A] Derivation k A A
  anchor_lie : ∀ ξ₁ ξ₂ : g, anchor ⁅ξ₁, ξ₂⁆ = ⁅anchor ξ₁, anchor ξ₂⁆
  leibniz : ∀ (ξ₁ ξ₂ : g) (a : A),
    ⁅ξ₁, a • ξ₂⁆ = a • ⁅ξ₁, ξ₂⁆ + (anchor ξ₁ a) • ξ₂

instance instCommRingA {k : Type} [CommRing k] (P : LiePseudoalgebra k) : CommRing P.A :=
  P.commRingA

instance instAlgebraA {k : Type} [CommRing k] (P : LiePseudoalgebra k) : Algebra k P.A :=
  P.algebraA

instance instLieRingG {k : Type} [CommRing k] (P : LiePseudoalgebra k) : LieRing P.g :=
  P.lieRingG

instance instLieAlgebraG {k : Type} [CommRing k] (P : LiePseudoalgebra k) : LieAlgebra k P.g :=
  P.lieAlgebraG

instance instModuleAG {k : Type} [CommRing k] (P : LiePseudoalgebra k) : Module P.A P.g :=
  P.moduleAG

instance instIsScalarTower {k : Type} [CommRing k] (P : LiePseudoalgebra k) :
    IsScalarTower k P.A P.g :=
  P.isScalarTower

/-- Morphisms of Lie pseudoalgebras over `k`. -/
structure LiePseudoalgebraHom {k : Type} [CommRing k]
    (P Q : LiePseudoalgebra k) where
  base : P.A →ₐ[k] Q.A
  map : P.g →ₛₗ[base.toRingHom] Q.g
  map_lie : ∀ ξ₁ ξ₂ : P.g, map ⁅ξ₁, ξ₂⁆ = ⁅map ξ₁, map ξ₂⁆
  anchor_compat : ∀ (ξ : P.g) (a : P.A),
    base (P.anchor ξ a) = Q.anchor (map ξ) (base a)

instance instCategoryLiePseudoalgebra (k : Type) [CommRing k] :
    Category (LiePseudoalgebra k) where
  Hom P Q := LiePseudoalgebraHom P Q
  id P :=
    { base := AlgHom.id k P.A
      map := LinearMap.id
      map_lie := fun _ _ => rfl
      anchor_compat := fun _ _ => rfl }
  comp f g :=
    { base := g.base.comp f.base
      map := g.map.comp f.map
      map_lie := fun ξ₁ ξ₂ => by
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [f.map_lie, g.map_lie]
      anchor_compat := fun ξ a => by
        simp only [AlgHom.coe_comp, Function.comp_apply, LinearMap.coe_comp]
        rw [f.anchor_compat, g.anchor_compat] }
  id_comp f := by
    cases f with
    | mk b m ml ac =>
      suffices ∀ (b' : _ →ₐ[k] _) (_ : b' = b)
          (m' : _ →ₛₗ[b'.toRingHom] _) (_ : ∀ x, m' x = m x) ml' ac',
          LiePseudoalgebraHom.mk b' m' ml' ac' = LiePseudoalgebraHom.mk b m ml ac from
        this _ (AlgHom.ext fun _ => rfl) _ (fun _ => rfl) _ _
      rintro _ rfl m' hm _ _
      obtain rfl : m' = m := LinearMap.ext hm
      rfl
  comp_id f := by
    cases f with
    | mk b m ml ac =>
      suffices ∀ (b' : _ →ₐ[k] _) (_ : b' = b)
          (m' : _ →ₛₗ[b'.toRingHom] _) (_ : ∀ x, m' x = m x) ml' ac',
          LiePseudoalgebraHom.mk b' m' ml' ac' = LiePseudoalgebraHom.mk b m ml ac from
        this _ (AlgHom.ext fun _ => rfl) _ (fun _ => rfl) _ _
      rintro _ rfl m' hm _ _
      obtain rfl : m' = m := LinearMap.ext hm
      rfl
  assoc f g h := by
    cases f; cases g; cases h
    suffices ∀ (b' b : _ →ₐ[k] _) (_ : b' = b)
        (m' : _ →ₛₗ[b'.toRingHom] _) (m : _ →ₛₗ[b.toRingHom] _)
        (_ : ∀ x, m' x = m x) ml' ml ac' ac,
        LiePseudoalgebraHom.mk b' m' ml' ac' = LiePseudoalgebraHom.mk b m ml ac from
      this _ _ (AlgHom.ext fun _ => rfl) _ _ (fun _ => rfl) _ _ _ _
    rintro _ _ rfl m' m hm _ _ _ _
    obtain rfl : m' = m := LinearMap.ext hm
    rfl

/-- The forgetful functor from Lie pseudoalgebras to commutative `k`-algebras. -/
def forget (k : Type) [CommRing k] : LiePseudoalgebra k ⥤ CommAlgCat k where
  obj P := CommAlgCat.of k P.A
  map f := CommAlgCat.ofHom f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism `u : X ⟶ Y` is `F`-cartesian. -/
def IsCartesian {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (u : X ⟶ Y) : Prop :=
  ∀ {Z : C} (v : Z ⟶ Y) (g : F.obj Z ⟶ F.obj X),
    F.map v = g ≫ F.map u → ∃! w : Z ⟶ X, F.map w = g ∧ w ≫ u = v

/-- A morphism `u : X ⟶ Y` is `F`-cocartesian. -/
def IsCocartesian {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (u : X ⟶ Y) : Prop :=
  ∀ {Z : C} (v : X ⟶ Z) (g : F.obj Y ⟶ F.obj Z),
    F.map v = F.map u ≫ g → ∃! w : Y ⟶ Z, F.map w = g ∧ u ≫ w = v

/-- `F` is a (Street/Grothendieck) fibration. -/
def IsFibration {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {A : D} {Y : C} (φ : A ⟶ F.obj Y),
    ∃ (X : C) (e : F.obj X ≅ A) (u : X ⟶ Y),
      F.map u = e.hom ≫ φ ∧ IsCartesian F u

/-- `F` is a (Street/Grothendieck) opfibration. -/
def IsOpfibration {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∀ {X : C} {B : D} (φ : F.obj X ⟶ B),
    ∃ (Y : C) (e : B ≅ F.obj Y) (u : X ⟶ Y),
      F.map u = φ ≫ e.hom ∧ IsCocartesian F u

def statement : Prop :=
  ∀ (k : Type) [CommRing k] [Nontrivial k],
    ¬ IsFibration (forget k) ∧ ¬ IsOpfibration (forget k)

theorem main : statement := sorry

end OMA.S_mo_370077
