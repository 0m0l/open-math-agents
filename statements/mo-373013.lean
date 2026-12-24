import Mathlib

/-!
# Étale stack on Spec(k) and Galois descent 2-limit

Source: https://mathoverflow.net/questions/373013
Credit: MathOverflow 373013

Let `l / k` be a finite Galois extension with Galois group `G = (l ≃ₐ[k] l)`.
For an étale stack (2-functor) `F : Ét(Spec k)^op ⥤ Cat`, the descent 2-limit along
`Spec l → Spec k` is the 2-limit of `F(l) ⇉ F(l ⊗_k l) ⇛ F(l ⊗_k l ⊗_k l)`.

1. Over `l`, `l ⊗_k l ≃ₐ[l] (G → l)` and `(l ⊗_k l) ⊗_k l ≃ₐ[l] (G × G → l)`, intertwining
   the Čech/Amitsur face maps with the Galois evaluation and group multiplication maps.
2. In `Cat`, the 2-limit (`CechDescent`) satisfies the universal property of pseudo-cones
   (`(D ⥤ CechDescent) ≌ PseudoCone D`), is invariant under transport along equivalences of
   diagrams, and is equivalent to the category of homotopy fixed points / Galois descent data
   `HomotopyFixedPoints G (F l)` (pairs `(X, φ)` where `φ g : (act g).obj X ≅ X` satisfies
   the cocycle condition `φ (g * h) = (act g).map (φ h) ≫ φ g`, and morphisms commuting with `φ`).
3. Unlike 1-sheaves, this 2-limit is generally NOT a "Galois-invariant subcategory" of `F(l)`.
   For the concrete étale stack `BMu2(A)` (rank-1 trivialized square bundles / `μ₂`-torsors)
   along `ℂ / ℝ`, `BMu2` satisfies descent (`BMu2 ℝ ≌ HomotopyFixedPoints ≌ CechDescent`),
   every object of `BMu2 ℂ` is invariant under `Gal(ℂ/ℝ)` up to isomorphism (`⟨1⟩` strictly),
   yet the forgetful functor to `BMu2 ℂ` is neither full nor essentially injective and the
   2-limit has 2 non-isomorphic objects (hence is not equivalent to the invariant full
   subcategory). Moreover, for the trivial `Gal(ℂ/ℝ)`-action on `B(ℤ/2)` (1 object), the
   2-limit has 2 non-isomorphic objects and cannot embed as any subcategory at all.
-/

namespace OMA.S_mo_373013

open CategoryTheory
open scoped TensorProduct

section GaloisTensor

private noncomputable def galoisMapTwoAux (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k l l →ₐ[k] ((l ≃ₐ[k] l) → l) :=
  Algebra.TensorProduct.lift
    { toFun := fun a _ => a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    { toFun := fun b σ => σ b
      map_one' := by ext σ; exact map_one σ
      map_mul' := fun x y => by ext σ; exact map_mul σ x y
      map_zero' := by ext σ; exact map_zero σ
      map_add' := fun x y => by ext σ; exact map_add σ x y
      commutes' := fun r => by ext σ; exact σ.commutes r }
    (fun _ _ => Commute.all _ _)

/-- The canonical `l`-algebra homomorphism `l ⊗_k l →ₐ[l] (Gal(l/k) → l)` sending
`a ⊗ₜ b` to `σ ↦ a * σ b`. -/
noncomputable def galoisMapTwo (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k l l →ₐ[l] ((l ≃ₐ[k] l) → l) :=
  { toRingHom := (galoisMapTwoAux k l).toRingHom
    commutes' := fun a => by
      change (galoisMapTwoAux k l) (a ⊗ₜ[k] 1) = fun _ => a
      ext σ
      change a * σ 1 = a
      simp }

private noncomputable def galoisMapThreeAux (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k (TensorProduct k l l) l →ₐ[k] ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) :=
  Algebra.TensorProduct.lift
    { toFun := fun x p => galoisMapTwo k l x p.1
      map_one' := by ext p; exact congrFun (map_one (galoisMapTwo k l)) p.1
      map_mul' := fun x y => by
        ext p; exact congrFun (map_mul (galoisMapTwo k l) x y) p.1
      map_zero' := by ext p; exact congrFun (map_zero (galoisMapTwo k l)) p.1
      map_add' := fun x y => by
        ext p; exact congrFun (map_add (galoisMapTwo k l) x y) p.1
      commutes' := fun r => by
        ext p
        change galoisMapTwo k l (algebraMap k (TensorProduct k l l) r) p.1 = algebraMap k l r
        rw [IsScalarTower.algebraMap_apply k l (TensorProduct k l l), AlgHom.commutes]
        rfl }
    { toFun := fun c p => (p.1 * p.2) c
      map_one' := by ext p; exact map_one (p.1 * p.2)
      map_mul' := fun x y => by ext p; exact map_mul (p.1 * p.2) x y
      map_zero' := by ext p; exact map_zero (p.1 * p.2)
      map_add' := fun x y => by ext p; exact map_add (p.1 * p.2) x y
      commutes' := fun r => by ext p; exact (p.1 * p.2).commutes r }
    (fun _ _ => Commute.all _ _)

/-- The canonical `l`-algebra homomorphism `(l ⊗_k l) ⊗_k l →ₐ[l] (Gal(l/k) × Gal(l/k) → l)`
sending `(a ⊗ₜ b) ⊗ₜ c` to `(σ, τ) ↦ a * σ b * (σ * τ) c`. -/
noncomputable def galoisMapThree (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k (TensorProduct k l l) l →ₐ[l] ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) :=
  { toRingHom := (galoisMapThreeAux k l).toRingHom
    commutes' := fun a => by
      change (galoisMapThreeAux k l) ((a ⊗ₜ[k] 1) ⊗ₜ[k] 1) = fun _ => a
      ext p
      change (a * p.1 1) * (p.1 * p.2) 1 = a
      simp }

/-- First Čech face `l →ₐ[k] l ⊗_k l`, `x ↦ 1 ⊗ₜ x`. -/
noncomputable def cech0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    l →ₐ[k] TensorProduct k l l :=
  Algebra.TensorProduct.includeRight

/-- Second Čech face `l →ₐ[k] l ⊗_k l`, `x ↦ x ⊗ₜ 1`. -/
noncomputable def cech1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    l →ₐ[k] TensorProduct k l l :=
  Algebra.TensorProduct.includeLeft

/-- Degree-1 Čech face `e₀ : l ⊗_k l →ₐ[k] (l ⊗_k l) ⊗_k l`, `a ⊗ₜ b ↦ (1 ⊗ₜ a) ⊗ₜ b`. -/
noncomputable def cechThree0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k l l →ₐ[k] TensorProduct k (TensorProduct k l l) l :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
    Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)

/-- Degree-1 Čech face `e₁ : l ⊗_k l →ₐ[k] (l ⊗_k l) ⊗_k l`, `a ⊗ₜ b ↦ (a ⊗ₜ 1) ⊗ₜ b`. -/
noncomputable def cechThree1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k l l →ₐ[k] TensorProduct k (TensorProduct k l l) l :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
    Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)

/-- Degree-1 Čech face `e₂ : l ⊗_k l →ₐ[k] (l ⊗_k l) ⊗_k l`, `a ⊗ₜ b ↦ (a ⊗ₜ b) ⊗ₜ 1`. -/
noncomputable def cechThree2 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    TensorProduct k l l →ₐ[k] TensorProduct k (TensorProduct k l l) l :=
  Algebra.TensorProduct.includeLeft

/-- Galois side of `cech0`: `x ↦ (σ ↦ σ x)`. -/
def galoisFace0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    l →ₐ[k] ((l ≃ₐ[k] l) → l) where
  toFun x σ := σ x
  map_one' := by ext σ; exact map_one σ
  map_mul' x y := by ext σ; exact map_mul σ x y
  map_zero' := by ext σ; exact map_zero σ
  map_add' x y := by ext σ; exact map_add σ x y
  commutes' r := by ext σ; exact σ.commutes r

/-- Galois side of `cech1`: diagonal `x ↦ (σ ↦ x)`. -/
def galoisFace1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    l →ₐ[k] ((l ≃ₐ[k] l) → l) where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Galois side of `cechThree0`: `f ↦ ((σ, τ) ↦ σ (f τ))`. -/
def galoisFaceThree0 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((l ≃ₐ[k] l) → l) →ₐ[k] ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) where
  toFun f p := p.1 (f p.2)
  map_one' := by ext p; exact map_one p.1
  map_mul' f g := by ext p; exact map_mul p.1 (f p.2) (g p.2)
  map_zero' := by ext p; exact map_zero p.1
  map_add' f g := by ext p; exact map_add p.1 (f p.2) (g p.2)
  commutes' r := by ext p; exact p.1.commutes r

/-- Galois side of `cechThree1`: `f ↦ ((σ, τ) ↦ f (σ * τ))`. -/
def galoisFaceThree1 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((l ≃ₐ[k] l) → l) →ₐ[k] ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) where
  toFun f p := f (p.1 * p.2)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Galois side of `cechThree2`: `f ↦ ((σ, τ) ↦ f σ)`. -/
def galoisFaceThree2 (k l : Type*) [Field k] [Field l] [Algebra k l] :
    ((l ≃ₐ[k] l) → l) →ₐ[k] ((l ≃ₐ[k] l) × (l ≃ₐ[k] l) → l) where
  toFun f p := f p.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end GaloisTensor

section TwoLimit

universe u₀ u₁ u₂ v₀ v₁ v₂

/-- A cosimplicial 2-truncation of categories `C₀ ⇉ C₁ ⇛ C₂` with face coherence isomorphisms. -/
structure CechDiagram (C₀ : Type u₀) (C₁ : Type u₁) (C₂ : Type u₂)
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂] where
  d₀ : C₀ ⥤ C₁
  d₁ : C₀ ⥤ C₁
  e₀ : C₁ ⥤ C₂
  e₁ : C₁ ⥤ C₂
  e₂ : C₁ ⥤ C₂
  η01 : d₀ ⋙ e₀ ≅ d₀ ⋙ e₁
  η02 : d₀ ⋙ e₂ ≅ d₁ ⋙ e₀
  η12 : d₁ ⋙ e₁ ≅ d₁ ⋙ e₂

/-- Objects of the 2-limit (`CechDescent`) of a truncated cosimplicial diagram in `Cat`:
pairs `(X, α)` with `α : d₀.obj X ≅ d₁.obj X` satisfying the descent cocycle equation. -/
structure CechObj {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) where
  obj : C₀
  iso : D.d₀.obj obj ≅ D.d₁.obj obj
  cocycle :
    D.η01.hom.app obj ≫ D.e₁.map iso.hom ≫ D.η12.hom.app obj =
      D.e₀.map iso.hom ≫ D.η02.inv.app obj ≫ D.e₂.map iso.hom

/-- Morphisms in `CechDescent` are morphisms in `C₀` compatible with the descent isomorphisms. -/
structure CechHom {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) (X Y : CechObj D) where
  hom : X.obj ⟶ Y.obj
  comm : X.iso.hom ≫ D.d₁.map hom = D.d₀.map hom ≫ Y.iso.hom

instance {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) : Category (CechObj D) where
  Hom := CechHom D
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [Functor.map_comp]
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc]⟩
  id_comp f := by cases f; congr 1; simp
  comp_id f := by cases f; congr 1; simp
  assoc f g h := by cases f; cases g; cases h; congr 1; simp [Category.assoc]

/-- A pseudo-cone from a test category `T` to a truncated cosimplicial diagram `D`. -/
structure PseudoConeObj {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] where
  functor : T ⥤ C₀
  natIso : functor ⋙ D.d₀ ≅ functor ⋙ D.d₁
  cocycle : ∀ t : T,
    D.η01.hom.app (functor.obj t) ≫ D.e₁.map (natIso.hom.app t) ≫ D.η12.hom.app (functor.obj t) =
      D.e₀.map (natIso.hom.app t) ≫ D.η02.inv.app (functor.obj t) ≫ D.e₂.map (natIso.hom.app t)

/-- Morphisms of pseudo-cones from `T` to `D`. -/
structure PseudoConeHom {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T]
    (P Q : PseudoConeObj D T) where
  natTrans : P.functor ⟶ Q.functor
  comm : ∀ t : T, P.natIso.hom.app t ≫ D.d₁.map (natTrans.app t) =
    D.d₀.map (natTrans.app t) ≫ Q.natIso.hom.app t

instance {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] : Category (PseudoConeObj D T) where
  Hom := PseudoConeHom D T
  id P := ⟨𝟙 P.functor, fun t => by simp⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, fun t => by
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [← Category.assoc _ (D.d₁.map _), α.comm t, Category.assoc, β.comm t, ← Category.assoc]⟩
  id_comp f := by cases f; congr 1; simp
  comp_id f := by cases f; congr 1; simp
  assoc f g h := by cases f; cases g; cases h; congr 1; simp [Category.assoc]

/-- Universal pseudo-cone functor from `(T ⥤ CechObj D)` to `PseudoConeObj D T`. -/
def pseudoConeEquivFunctor {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
    [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
    (D : CechDiagram C₀ C₁ C₂) (T : Type*) [Category T] :
    (T ⥤ CechObj D) ⥤ PseudoConeObj D T where
  obj F :=
    { functor := F ⋙ { obj := CechObj.obj, map := fun f => f.hom }
      natIso := NatIso.ofComponents (fun t => (F.obj t).iso) (fun u => (F.map u).comm.symm)
      cocycle := fun t => (F.obj t).cocycle }
  map {F G} η :=
    { natTrans :=
        { app := fun t => (η.app t).hom
          naturality := fun _ _ u => congrArg CechHom.hom (η.naturality u) }
      comm := fun t => (η.app t).comm }

/-- A strict left action of a group `G` on a category `C` by endofunctors. -/
structure StrictCatAction (G : Type*) [Group G] (C : Type*) [Category C] where
  act : G → (C ⥤ C)
  act_one : act 1 = 𝟭 C
  act_mul : ∀ g h : G, act (g * h) = act h ⋙ act g

/-- Objects of the category of homotopy fixed points (Galois descent data) `C^{hG}`:
pairs `(X, φ)` with `φ g : (act g).obj X ≅ X` satisfying `φ (g * h) = (act g).map (φ h) ≫ φ g`. -/
structure HfpObj {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) where
  obj : C
  iso : ∀ g : G, (A.act g).obj obj ≅ obj
  cocycle : ∀ g h : G,
    (iso (g * h)).hom =
      (eqToIso (A.act_mul g h)).hom.app obj ≫ (A.act g).map (iso h).hom ≫ (iso g).hom

/-- Morphisms in `C^{hG}` are `G`-equivariant morphisms in `C`. -/
structure HfpHom {G C : Type*} [Group G] [Category C] {A : StrictCatAction G C}
    (X Y : HfpObj A) where
  hom : X.obj ⟶ Y.obj
  comm : ∀ g : G, (X.iso g).hom ≫ hom = (A.act g).map hom ≫ (Y.iso g).hom

instance {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) : Category (HfpObj A) where
  Hom := HfpHom
  id X := ⟨𝟙 X.obj, fun g => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x => by
    rw [← Category.assoc, f.comm x, Category.assoc, g.comm x, Functor.map_comp, Category.assoc]⟩
  id_comp f := by cases f; congr 1; simp
  comp_id f := by cases f; congr 1; simp
  assoc f g h := by cases f; cases g; cases h; congr 1; simp [Category.assoc]

/-- The canonical forgetful functor `C^{hG} ⥤ C`. -/
def hfpForget {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    HfpObj A ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- The cosimplicial diagram `C ⇉ (G → C) ⇛ (G × G → C)` attached to a `G`-action on `C`. -/
def galoisCechDiagram {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    CechDiagram C (G → C) (G × G → C) where
  d₀ :=
    { obj := fun X g => (A.act g).obj X
      map := fun f g => (A.act g).map f }
  d₁ :=
    { obj := fun X _ => X
      map := fun f _ => f }
  e₀ :=
    { obj := fun X p => (A.act p.1).obj (X p.2)
      map := fun f p => (A.act p.1).map (f p.2) }
  e₁ :=
    { obj := fun X p => X (p.1 * p.2)
      map := fun f p => f (p.1 * p.2) }
  e₂ :=
    { obj := fun X p => X p.1
      map := fun f p => f p.1 }
  η01 := NatIso.ofComponents
    (fun X => Pi.isoMk fun p => (eqToIso (A.act_mul p.1 p.2).symm).app X)
    (fun {X Y} f => by
      ext p
      exact (eqToIso (A.act_mul p.1 p.2).symm).hom.naturality f)
  η02 := Iso.refl _
  η12 := Iso.refl _

end TwoLimit

section Counterexamples

/-- The stack `Bμ₂(A)` of rank-1 trivialized square bundles (`μ₂`-torsors with trivial
underlying line bundle) over a commutative ring `A`: objects are `Aˣ`, and morphisms
`u ⟶ v` are `a : Aˣ` with `a^2 * u = v`. -/
structure BMu2 (A : Type*) [CommRing A] where
  val : Aˣ

/-- Morphisms in `BMu2 A`: units `a : Aˣ` with `a^2 * u.val = v.val`. -/
structure BMu2Hom {A : Type*} [CommRing A] (u v : BMu2 A) where
  val : Aˣ
  sq_mul : val ^ 2 * u.val = v.val

instance (A : Type*) [CommRing A] : Category (BMu2 A) where
  Hom := BMu2Hom
  id u := ⟨1, by simp⟩
  comp f g := ⟨g.val * f.val, by rw [mul_pow, mul_assoc, f.sq_mul, g.sq_mul]⟩
  id_comp f := by cases f; congr 1; simp
  comp_id f := by cases f; congr 1; simp
  assoc f g h := by cases f; cases g; cases h; congr 1; simp [mul_assoc]

/-- Functoriality of `BMu2` along ring homomorphisms `A →+* B`. -/
def bmu2Map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : BMu2 A ⥤ BMu2 B where
  obj u := ⟨Units.map f.toMonoidHom u.val⟩
  map a := ⟨Units.map f.toMonoidHom a.val, by
    ext
    simpa [Units.coe_map] using congrArg f (congrArg Units.val a.sq_mul)⟩
  map_id _ := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; apply Units.ext; exact map_one f
  map_comp a b := by
    change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
    congr 1
    apply Units.ext
    change ((Units.map f.toMonoidHom (b.val * a.val) : Bˣ) : B) =
      ((Units.map f.toMonoidHom b.val * Units.map f.toMonoidHom a.val : Bˣ) : B)
    simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Units.val_mul]
    exact map_mul f (b.val : A) (a.val : A)

/-- Strict `Gal(ℂ/ℝ)`-action on `BMu2 ℂ`. -/
noncomputable def bmu2Action : StrictCatAction (ℂ ≃ₐ[ℝ] ℂ) (BMu2 ℂ) where
  act σ := bmu2Map σ.toRingHom
  act_one := by
    apply CategoryTheory.Functor.ext
    · intro _ _ f
      have hcomp : ∀ {u v w : BMu2 ℂ} (a : u ⟶ v) (b : v ⟶ w), (a ≫ b).val = b.val * a.val :=
        fun _ _ => rfl
      have heq : ∀ {u v : BMu2 ℂ} (h : u = v), (eqToHom h).val = 1 := fun h => by subst h; rfl
      change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      simp only [hcomp, heq, mul_one, one_mul]
      apply Units.ext
      rfl
    · intro u; cases u; rfl
  act_mul σ τ := by
    apply CategoryTheory.Functor.ext
    · intro _ _ f
      have hcomp : ∀ {u v w : BMu2 ℂ} (a : u ⟶ v) (b : v ⟶ w), (a ≫ b).val = b.val * a.val :=
        fun _ _ => rfl
      have heq : ∀ {u v : BMu2 ℂ} (h : u = v), (eqToHom h).val = 1 := fun h => by subst h; rfl
      change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
      congr 1
      simp only [hcomp, heq, mul_one, one_mul]
      apply Units.ext
      rfl
    · intro u; cases u; rfl

/-- Canonical pullback functor `BMu2 ℝ ⥤ (BMu2 ℂ)^{hGal(ℂ/ℝ)}`. -/
noncomputable def bmu2Pullback : BMu2 ℝ ⥤ HfpObj bmu2Action where
  obj r :=
    { obj := (bmu2Map (algebraMap ℝ ℂ)).obj r
      iso := fun σ =>
        { hom := ⟨1, by
            ext
            change (1 : ℂ) ^ 2 * σ (algebraMap ℝ ℂ (r.val : ℝ)) = algebraMap ℝ ℂ (r.val : ℝ)
            rw [σ.commutes, one_pow, one_mul]⟩
          inv := ⟨1, by
            ext
            change (1 : ℂ) ^ 2 * algebraMap ℝ ℂ (r.val : ℝ) = σ (algebraMap ℝ ℂ (r.val : ℝ))
            rw [σ.commutes, one_pow, one_mul]⟩
          hom_inv_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp
          inv_hom_id := by change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1; simp }
      cocycle := fun σ τ => by
        have hcomp : ∀ {u v w : BMu2 ℂ} (a : u ⟶ v) (b : v ⟶ w), (a ≫ b).val = b.val * a.val :=
          fun _ _ => rfl
        have hnat : ∀ {F G : BMu2 ℂ ⥤ BMu2 ℂ} (h : F = G) (x : BMu2 ℂ),
            ((eqToIso h).hom.app x).val = 1 := fun h _ => by subst h; rfl
        change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
        congr 1
        simp only [hcomp]
        rw [hnat]
        simp [bmu2Action, bmu2Map] }
  map a :=
    { hom := (bmu2Map (algebraMap ℝ ℂ)).map a
      comm := fun σ => by
        change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
        congr 1
        ext
        change algebraMap ℝ ℂ (a.val : ℝ) * (1 : ℂ) = (1 : ℂ) * σ (algebraMap ℝ ℂ (a.val : ℝ))
        rw [σ.commutes, mul_one, one_mul] }
  map_id _ := by
    change HfpHom.mk _ _ = HfpHom.mk _ _
    congr 1
  map_comp a b := by
    change HfpHom.mk _ _ = HfpHom.mk _ _
    congr 1
    change BMu2Hom.mk _ _ = BMu2Hom.mk _ _
    congr 1
    apply Units.ext
    exact map_mul (algebraMap ℝ ℂ) (b.val : ℝ) (a.val : ℝ)

/-- Product compatibility functor `BMu2 (ι → A) ⥤ (ι → BMu2 A)`. -/
def bmu2PiFunctor (ι A : Type*) [CommRing A] : BMu2 (ι → A) ⥤ (ι → BMu2 A) where
  obj u i := ⟨Units.map (Pi.evalRingHom (fun _ => A) i).toMonoidHom u.val⟩
  map a i := ⟨Units.map (Pi.evalRingHom (fun _ => A) i).toMonoidHom a.val, by
    ext
    simpa using congrFun (congrArg Units.val a.sq_mul) i⟩
  map_id _ := by funext i; change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1
  map_comp _ _ := by funext i; change BMu2Hom.mk _ _ = BMu2Hom.mk _ _; congr 1

/-- Full subcategory of `C` spanned by strictly `G`-fixed objects. -/
def StrictFixedFullSub {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :=
  { X : C // ∀ g : G, (A.act g).obj X = X }

instance {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    Category (StrictFixedFullSub A) where
  Hom X Y := X.1 ⟶ Y.1
  id X := 𝟙 X.1
  comp f g := f ≫ g

/-- Full subcategory of `C` spanned by isomorphism-invariant objects. -/
def IsoInvariantFullSub {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :=
  { X : C // ∀ g : G, Nonempty ((A.act g).obj X ≅ X) }

instance {G C : Type*} [Group G] [Category C] (A : StrictCatAction G C) :
    Category (IsoInvariantFullSub A) where
  Hom X Y := X.1 ⟶ Y.1
  id X := 𝟙 X.1
  comp f g := f ≫ g

/-- Trivial action of a group `G` on any category `C`. -/
def trivialCatAction (G C : Type*) [Group G] [Category C] : StrictCatAction G C where
  act _ := 𝟭 C
  act_one := rfl
  act_mul _ _ := rfl

end Counterexamples

/-- Answer to MathOverflow 373013:
1. For any finite Galois extension `l / k`, `galoisMapTwo` and `galoisMapThree` are bijective
   and intertwine the Čech face maps with the Galois evaluation and multiplication maps.
2. In `Cat`, the 2-limit `CechObj D` classifies pseudo-cones (`(T ⥤ CechObj D) ≌ PseudoConeObj D T`),
   and for the Galois diagram `galoisCechDiagram A` it is equivalent to the category of
   homotopy fixed points (Galois descent data) `HfpObj A`.
3. For the étale stack `BMu2` along `Spec ℂ → Spec ℝ`, `BMu2` satisfies descent
   (`bmu2Pullback` and `bmu2PiFunctor` are equivalences), every object of `BMu2 ℂ` is
   `Gal(ℂ/ℝ)`-invariant up to isomorphism and `⟨1⟩` is strictly fixed, yet `hfpForget bmu2Action`
   is neither full nor essentially injective, and `HfpObj bmu2Action` is not equivalent to either
   the strictly fixed or isomorphism-invariant full subcategory of `BMu2 ℂ`.
4. For the trivial `Gal(ℂ/ℝ)`-action on `SingleObj (Multiplicative (ZMod 2))` (where every object
   and morphism is strictly invariant), `HfpObj` has two non-isomorphic objects and hence is not
   equivalent to any subcategory (full or non-full) of `SingleObj (Multiplicative (ZMod 2))`. -/
theorem main :
    (∀ (k l : Type) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l] [IsGalois k l],
      Function.Bijective (galoisMapTwo k l) ∧
      Function.Bijective (galoisMapThree k l) ∧
      ((galoisMapTwo k l).restrictScalars k).comp (cech0 k l) = galoisFace0 k l ∧
      ((galoisMapTwo k l).restrictScalars k).comp (cech1 k l) = galoisFace1 k l ∧
      ((galoisMapThree k l).restrictScalars k).comp (cechThree0 k l) =
        (galoisFaceThree0 k l).comp ((galoisMapTwo k l).restrictScalars k) ∧
      ((galoisMapThree k l).restrictScalars k).comp (cechThree1 k l) =
        (galoisFaceThree1 k l).comp ((galoisMapTwo k l).restrictScalars k) ∧
      ((galoisMapThree k l).restrictScalars k).comp (cechThree2 k l) =
        (galoisFaceThree2 k l).comp ((galoisMapTwo k l).restrictScalars k)) ∧
    (∀ (C₀ C₁ C₂ : Type) [Category C₀] [Category C₁] [Category C₂]
      (D : CechDiagram C₀ C₁ C₂) (T : Type) [Category T],
      (pseudoConeEquivFunctor D T).IsEquivalence) ∧
    (∀ (G C : Type) [Group G] [Category C] (A : StrictCatAction G C),
      Nonempty (CechObj (galoisCechDiagram A) ≌ HfpObj A)) ∧
    (bmu2Pullback.IsEquivalence ∧
      (∀ ι A : Type, [CommRing A] → (bmu2PiFunctor ι A).IsEquivalence) ∧
      (∀ u v : BMu2 ℂ, Nonempty (u ≅ v)) ∧
      (∀ σ : ℂ ≃ₐ[ℝ] ℂ, (bmu2Action.act σ).obj ⟨1⟩ = ⟨1⟩) ∧
      ¬ (hfpForget bmu2Action).Full ∧
      (∃ X Y : HfpObj bmu2Action,
        Nonempty ((hfpForget bmu2Action).obj X ≅ (hfpForget bmu2Action).obj Y) ∧ IsEmpty (X ≅ Y)) ∧
      IsEmpty (HfpObj bmu2Action ≌ StrictFixedFullSub bmu2Action) ∧
      IsEmpty (HfpObj bmu2Action ≌ IsoInvariantFullSub bmu2Action)) ∧
    (∀ (S : Type) [Category S] (ι : S ⥤ SingleObj (Multiplicative (ZMod 2))),
      Function.Injective ι.obj →
      IsEmpty (HfpObj (trivialCatAction (ℂ ≃ₐ[ℝ] ℂ) (SingleObj (Multiplicative (ZMod 2)))) ≌ S)) := by
  sorry

end OMA.S_mo_373013
