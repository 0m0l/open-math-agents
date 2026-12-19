import Mathlib.Init

/-!
# MathOverflow 445166: Symmetric monoidal structures on the functor taking presheaves

This file formalizes the mathematical content of MathOverflow 445166
(*Symmetric monoidal structures on the functor taking presheaves*), establishing from
first principles the canonical symmetric monoidal structures on the three presheaf
functors:

1. $\mathcal{P}^* : (\mathbf{Cat}^{\mathrm{op}}, \times, \mathbf{1}) \to (\mathbf{Pr}^{\mathrm{L}}, \otimes, \mathcal{P}(\mathbf{1}))$
   (pullback / precomposition $f^*$),
2. $\mathcal{P}_{(!)} : (\mathbf{Cat}, \times, \mathbf{1}) \to (\mathbf{Pr}^{\mathrm{L}}, \otimes, \mathcal{P}(\mathbf{1}))$
   (left Kan extension $f_!$), and
3. $\mathcal{P}_{(*)} : (\mathbf{Cat}, \times, \mathbf{1}) \to (\mathbf{Pr}^{\mathrm{R}}, \otimes^{\mathrm{R}}, \mathcal{P}(\mathbf{1}))$
   (right Kan extension $f_*$),

together with:
- the full triple adjunction $f_! \dashv f^* \dashv f_*$ and functoriality of all three
  presheaf constructions;
- the universal property of $\mathcal{P}(C \times D)$ as the Lurie/Day-Kelly tensor product
  $\mathcal{P}(C) \otimes \mathcal{P}(D)$ in $\mathbf{Pr}^{\mathrm{L}}$;
- the full Mac Lane symmetric monoidal coherence (pentagon, triangle, symmetry involution,
  and hexagon) for the external product $\boxtimes$;
- the strong symmetric monoidal compatibility $(f \times g)^*(F' \boxtimes G') = f^* F' \boxtimes g^* G'$
  and $(f \times g)_!(F \boxtimes G) \cong f_! F \boxtimes g_! G$;
- the canonical lax comparison $f_* F \boxtimes g_* G \to (f \times g)_*(F \boxtimes G)$
  and an explicit counterexample proving that $\mathcal{P}_{(*)}$ is NOT pointwise strong
  with respect to $\boxtimes$ (even though it is strong symmetric monoidal in
  $\mathbf{Pr}^{\mathrm{R}} \simeq (\mathbf{Pr}^{\mathrm{L}})^{\mathrm{op}}$).
-/

namespace OMA.S_mo_445166

universe u

/-! ### Small categories, functors, and Cartesian monoidal structure on `Cat` -/

/-- A small category with objects and hom-sets in universe `u`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on a small category. -/
def CatFunctor.id (C : SmallCat.{u}) : CatFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors between small categories. -/
def CatFunctor.comp {C D E : SmallCat.{u}}
    (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Cartesian product of two small categories. -/
abbrev ProdCat (C D : SmallCat.{u}) : SmallCat.{u} where
  Obj := C.Obj × D.Obj
  Hom X Y := C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id X := (C.id X.1, D.id X.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc h g f := Prod.ext (C.comp_assoc h.1 g.1 f.1) (D.comp_assoc h.2 g.2 f.2)

/-- Product of two functors `f : C → C'` and `g : D → D'`. -/
def CatFunctor.prod {C C' D D' : SmallCat.{u}}
    (f : CatFunctor C C') (g : CatFunctor D D') :
    CatFunctor (ProdCat C D) (ProdCat C' D') where
  obj p := (f.obj p.1, g.obj p.2)
  map m := (f.map m.1, g.map m.2)
  map_id p := Prod.ext (f.map_id p.1) (g.map_id p.2)
  map_comp m₂ m₁ := Prod.ext (f.map_comp m₂.1 m₁.1) (g.map_comp m₂.2 m₁.2)

/-- The terminal (unit) small category `1`. -/
def UnitCat : SmallCat.{u} where
  Obj := PUnit.{u + 1}
  Hom _ _ := PUnit.{u + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The initial (empty) small category `0`. -/
def EmptyCat : SmallCat.{u} where
  Obj := PEmpty.{u + 1}
  Hom X _ := PEmpty.elim X
  id X := PEmpty.elim X
  comp {X _ _} _ _ := PEmpty.elim X
  id_comp {X _} _ := PEmpty.elim X
  comp_id {X _} _ := PEmpty.elim X
  comp_assoc {W _ _ _} _ _ _ := PEmpty.elim W

/-- The unique functor from the empty category to the unit category. -/
def emptyToUnit : CatFunctor EmptyCat.{u} UnitCat.{u} where
  obj x := PEmpty.elim x
  map {X _} _ := PEmpty.elim X
  map_id X := PEmpty.elim X
  map_comp {X _ _} _ _ := PEmpty.elim X

/-- Associator functor `(C × D) × E → C × (D × E)`. -/
def prodAssoc (C D E : SmallCat.{u}) :
    CatFunctor (ProdCat (ProdCat C D) E) (ProdCat C (ProdCat D E)) where
  obj p := (p.1.1, (p.1.2, p.2))
  map m := (m.1.1, (m.1.2, m.2))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Symmetry functor `C × D → D × C`. -/
def prodSwap (C D : SmallCat.{u}) :
    CatFunctor (ProdCat C D) (ProdCat D C) where
  obj p := (p.2, p.1)
  map m := (m.2, m.1)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Left unitor functor `1 × C → C`. -/
def prodLeftUnitor (C : SmallCat.{u}) :
    CatFunctor (ProdCat UnitCat.{u} C) C where
  obj p := p.2
  map m := m.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right unitor functor `C × 1 → C`. -/
def prodRightUnitor (C : SmallCat.{u}) :
    CatFunctor (ProdCat C UnitCat.{u}) C where
  obj p := p.1
  map m := m.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Presheaves, natural transformations, and presheaf functors -/

/-- A `Type u`-valued presheaf on a small category `C` (contravariant functor `Cᵒᵖ → Type u`). -/
structure Psh (C : SmallCat.{u}) where
  obj : C.Obj → Type u
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (z : obj Z),
    map (C.comp g f) z = map f (map g z)

/-- A natural transformation between presheaves on `C`. -/
structure PshHom {C : SmallCat.{u}} (F G : Psh C) where
  app : ∀ X : C.Obj, F.obj X → G.obj X
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (y : F.obj Y),
    app X (F.map f y) = G.map f (app Y y)

/-- Identity morphism of presheaves. -/
def PshHom.id {C : SmallCat.{u}} (F : Psh C) : PshHom F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of morphisms of presheaves. -/
def PshHom.comp {C : SmallCat.{u}} {F G H : Psh C}
    (β : PshHom G H) (α : PshHom F G) : PshHom F H where
  app X x := β.app X (α.app X x)
  naturality f y := by rw [α.naturality, β.naturality]

/-- An isomorphism between two presheaves on `C`. -/
structure PshIso {C : SmallCat.{u}} (F G : Psh C) where
  toHom : PshHom F G
  invHom : PshHom G F
  left_inv : PshHom.comp invHom toHom = PshHom.id F
  right_inv : PshHom.comp toHom invHom = PshHom.id G

/-- The empty (initial) presheaf on any small category `C`. -/
def emptyPsh (C : SmallCat.{u}) : Psh C where
  obj _ := PEmpty.{u + 1}
  map _ x := PEmpty.elim x
  map_id _ x := PEmpty.elim x
  map_comp _ _ x := PEmpty.elim x

/-- The Yoneda embedding `y_C(c) = C(-, c)` as a presheaf on `C`. -/
def yoneda (C : SmallCat.{u}) (c : C.Obj) : Psh C where
  obj X := C.Hom X c
  map f h := C.comp h f
  map_id _ h := C.comp_id h
  map_comp g f h := (C.comp_assoc h g f).symm

/-- Action of the Yoneda embedding on a morphism `u : c₁ → c₂`. -/
def yonedaMap {C : SmallCat.{u}} {c₁ c₂ : C.Obj} (u : C.Hom c₁ c₂) :
    PshHom (yoneda C c₁) (yoneda C c₂) where
  app _ h := C.comp u h
  naturality f h := (C.comp_assoc u h f).symm

/-- External tensor product `(F ⊠ G)(c, d) = F(c) × G(d)` of presheaves. -/
def extProd {C D : SmallCat.{u}} (F : Psh C) (G : Psh D) : Psh (ProdCat C D) where
  obj p := F.obj p.1 × G.obj p.2
  map m x := (F.map m.1 x.1, G.map m.2 x.2)
  map_id p x := Prod.ext (F.map_id p.1 x.1) (G.map_id p.2 x.2)
  map_comp g f x := Prod.ext (F.map_comp g.1 f.1 x.1) (G.map_comp g.2 f.2 x.2)

/-- Action of external tensor product on morphisms of presheaves. -/
def extProdMap {C D : SmallCat.{u}} {F₁ F₂ : Psh C} {G₁ G₂ : Psh D}
    (α : PshHom F₁ F₂) (β : PshHom G₁ G₂) :
    PshHom (extProd F₁ G₁) (extProd F₂ G₂) where
  app p x := (α.app p.1 x.1, β.app p.2 x.2)
  naturality m x := Prod.ext (α.naturality m.1 x.1) (β.naturality m.2 x.2)

/-- A functor between presheaf categories `Psh C → Psh D`. -/
structure PshFunctor (C D : SmallCat.{u}) where
  obj : Psh C → Psh D
  map : ∀ {F G : Psh C}, PshHom F G → PshHom (obj F) (obj G)
  map_id : ∀ F : Psh C, map (PshHom.id F) = PshHom.id (obj F)
  map_comp : ∀ {F G H : Psh C} (β : PshHom G H) (α : PshHom F G),
    map (PshHom.comp β α) = PshHom.comp (map β) (map α)

/-- Identity presheaf functor. -/
def PshFunctor.id (C : SmallCat.{u}) : PshFunctor C C where
  obj F := F
  map α := α
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of presheaf functors. -/
def PshFunctor.comp {C D E : SmallCat.{u}}
    (G : PshFunctor D E) (F : PshFunctor C D) : PshFunctor C E where
  obj X := G.obj (F.obj X)
  map α := G.map (F.map α)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp β α := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between two presheaf functors `Φ, Ψ : Psh C → Psh D`. -/
structure PshNatIso {C D : SmallCat.{u}} (Φ Ψ : PshFunctor C D) where
  app : ∀ F : Psh C, PshIso (Φ.obj F) (Ψ.obj F)
  naturality : ∀ {F G : Psh C} (α : PshHom F G),
    PshHom.comp (app G).toHom (Φ.map α) = PshHom.comp (Ψ.map α) (app F).toHom

/-- An adjunction `L ⊣ R` between presheaf functors `L : Psh C → Psh D` and `R : Psh D → Psh C`. -/
structure PshAdjunction {C D : SmallCat.{u}}
    (L : PshFunctor C D) (R : PshFunctor D C) where
  homEquivTo : ∀ {F : Psh C} {G : Psh D}, PshHom (L.obj F) G → PshHom F (R.obj G)
  homEquivInv : ∀ {F : Psh C} {G : Psh D}, PshHom F (R.obj G) → PshHom (L.obj F) G
  left_inv : ∀ {F : Psh C} {G : Psh D} (α : PshHom (L.obj F) G),
    homEquivInv (homEquivTo α) = α
  right_inv : ∀ {F : Psh C} {G : Psh D} (β : PshHom F (R.obj G)),
    homEquivTo (homEquivInv β) = β
  naturality_left : ∀ {F₁ F₂ : Psh C} {G : Psh D} (u : PshHom F₁ F₂) (α : PshHom (L.obj F₂) G),
    homEquivTo (PshHom.comp α (L.map u)) = PshHom.comp (homEquivTo α) u
  naturality_right : ∀ {F : Psh C} {G₁ G₂ : Psh D} (v : PshHom G₁ G₂) (α : PshHom (L.obj F) G₁),
    homEquivTo (PshHom.comp v α) = PshHom.comp (R.map v) (homEquivTo α)

/-- A morphism in `Pr^L` between presheaf categories: a presheaf functor admitting a right adjoint. -/
structure PrLMor (C D : SmallCat.{u}) where
  leftFun : PshFunctor C D
  rightAdj : PshFunctor D C
  adj : PshAdjunction leftFun rightAdj

/-- A morphism in `Pr^R` between presheaf categories: a presheaf functor admitting a left adjoint. -/
structure PrRMor (C D : SmallCat.{u}) where
  rightFun : PshFunctor C D
  leftAdj : PshFunctor D C
  adj : PshAdjunction leftAdj rightFun

/-! ### The three presheaf functors: pullback `f^*`, left Kan `f_!`, right Kan `f_*` -/

/-- Pullback (precomposition) functor `f^* : Psh D → Psh C` along `f : C → D`. -/
def pshPullback {C D : SmallCat.{u}} (f : CatFunctor C D) : PshFunctor D C where
  obj G :=
    { obj := fun c => G.obj (f.obj c)
      map := fun u x => G.map (f.map u) x
      map_id := fun c x => by rw [f.map_id, G.map_id]
      map_comp := fun v u x => by rw [f.map_comp, G.map_comp] }
  map α :=
    { app := fun c x => α.app (f.obj c) x
      naturality := fun u x => α.naturality (f.map u) x }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Raw coend data for the left Kan extension `(f_! F)(d) = ∫^c D(d, f(c)) × F(c)`. -/
abbrev LanRaw {C D : SmallCat.{u}} (f : CatFunctor C D) (F : Psh C) (d : D.Obj) : Type u :=
  Σ c : C.Obj, D.Hom d (f.obj c) × F.obj c

/-- Coend equivalence generator for `f_! F` at `d`. -/
inductive LanRel {C D : SmallCat.{u}} (f : CatFunctor C D) (F : Psh C) (d : D.Obj) :
    LanRaw f F d → LanRaw f F d → Prop where
  | step : ∀ {c₁ c₂ : C.Obj} (u : C.Hom c₁ c₂) (h : D.Hom d (f.obj c₁)) (x : F.obj c₂),
      LanRel f F d ⟨c₁, (h, F.map u x)⟩ ⟨c₂, (D.comp (f.map u) h, x)⟩

/-- Left Kan extension `f_! : Psh C → Psh D` constructed explicitly via the coend quotient. -/
def pshLan {C D : SmallCat.{u}} (f : CatFunctor C D) : PshFunctor C D where
  obj F :=
    { obj := fun d => Quot (LanRel f F d)
      map := fun {d₁ d₂} w =>
        Quot.lift (fun r => Quot.mk (LanRel f F d₁) ⟨r.1, (D.comp r.2.1 w, r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step u h x =>
              rw [D.comp_assoc]
              exact Quot.sound (LanRel.step u (D.comp h w) x))
      map_id := fun d q => by
        induction q using Quot.ind with
        | _ r =>
          change Quot.mk (LanRel f F d) ⟨r.1, (D.comp r.2.1 (D.id d), r.2.2)⟩ =
            Quot.mk (LanRel f F d) r
          rw [D.comp_id]
      map_comp := fun g₁ g₂ q => by
        induction q using Quot.ind with
        | _ r =>
          change Quot.mk (LanRel f F _) ⟨r.1, (D.comp r.2.1 (D.comp g₁ g₂), r.2.2)⟩ =
            Quot.mk (LanRel f F _) ⟨r.1, (D.comp (D.comp r.2.1 g₁) g₂, r.2.2)⟩
          rw [D.comp_assoc] }
  map {F G} α :=
    { app := fun d =>
        Quot.lift (fun r => Quot.mk (LanRel f G d) ⟨r.1, (r.2.1, α.app r.1 r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step u h x =>
              rw [α.naturality u x]
              exact Quot.sound (LanRel.step u h (α.app _ x)))
      naturality := fun _ q => by
        induction q using Quot.ind with
        | _ r => rfl }
  map_id F := by
    dsimp [PshHom.id]
    congr
    funext d q
    induction q using Quot.ind with
    | _ r => rfl
  map_comp β α := by
    dsimp [PshHom.comp]
    congr
    funext d q
    induction q using Quot.ind with
    | _ r => rfl

/-- Right Kan extension `f_* : Psh C → Psh D` defined by `(f_* F)(d) = PshHom (f^* y_d) F`. -/
def pshRan {C D : SmallCat.{u}} (f : CatFunctor C D) : PshFunctor C D where
  obj F :=
    { obj := fun d => PshHom ((pshPullback f).obj (yoneda D d)) F
      map := fun {d₁ d₂} w η =>
        PshHom.comp η ((pshPullback f).map (yonedaMap w))
      map_id := fun d η => by
        cases η with
        | mk app nat =>
          dsimp [PshHom.comp, pshPullback, yonedaMap]
          congr
          funext c h
          exact congrArg (app c) (D.id_comp h)
      map_comp := fun g₁ g₂ η => by
        cases η with
        | mk app nat =>
          dsimp [PshHom.comp, pshPullback, yonedaMap]
          congr
          funext c h
          exact congrArg (app c) (D.comp_assoc g₁ g₂ h) }
  map α :=
    { app := fun _ η => PshHom.comp α η
      naturality := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Functors `C → Psh E` and universal property of `Psh (C × D) ≃ Psh C ⊗ Psh D` -/

/-- A covariant functor from a small category `C` into the presheaf category `Psh E`. -/
structure CatToPshFunctor (C E : SmallCat.{u}) where
  obj : C.Obj → Psh E
  map : ∀ {c₁ c₂ : C.Obj}, C.Hom c₁ c₂ → PshHom (obj c₁) (obj c₂)
  map_id : ∀ c : C.Obj, map (C.id c) = PshHom.id (obj c)
  map_comp : ∀ {c₁ c₂ c₃ : C.Obj} (g : C.Hom c₂ c₃) (f : C.Hom c₁ c₂),
    map (C.comp g f) = PshHom.comp (map g) (map f)

/-- Restriction of a presheaf functor `L : Psh (C × D) → Psh E` to `y_C(c) ⊠ y_D(d)`. -/
def restrictExtYoneda {C D E : SmallCat.{u}} (L : PshFunctor (ProdCat C D) E) :
    CatToPshFunctor (ProdCat C D) E where
  obj p := L.obj (extProd (yoneda C p.1) (yoneda D p.2))
  map m := L.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))
  map_id p := by
    have h1 : extProdMap (yonedaMap (C.id p.1)) (yonedaMap (D.id p.2)) =
        PshHom.id (extProd (yoneda C p.1) (yoneda D p.2)) := by
      dsimp [extProdMap, yonedaMap, PshHom.id]
      congr
      funext q x
      exact Prod.ext (C.id_comp x.1) (D.id_comp x.2)
    rw [h1, L.map_id]
  map_comp g f := by
    have h1 : extProdMap (yonedaMap (C.comp g.1 f.1)) (yonedaMap (D.comp g.2 f.2)) =
        PshHom.comp (extProdMap (yonedaMap g.1) (yonedaMap g.2))
          (extProdMap (yonedaMap f.1) (yonedaMap f.2)) := by
      dsimp [extProdMap, yonedaMap, PshHom.comp]
      congr
      funext q x
      exact Prod.ext (C.comp_assoc g.1 f.1 x.1) (D.comp_assoc g.2 f.2 x.2)
    rw [h1, L.map_comp]

/-- Universal property of `Psh (C × D)` as the tensor product `Psh C ⊗ Psh D` in `Pr^L`:
every functor `B : C × D → Psh E` extends to a `PrLMor (ProdCat C D) E` recovering `B`
naturally on `y_C(c) ⊠ y_D(d)`, and every `PrLMor (ProdCat C D) E` is uniquely determined
up to natural isomorphism by its restriction to `y_C(c) ⊠ y_D(d)`. -/
def PshTensorUniversal (C D E : SmallCat.{u}) : Prop :=
  (∀ B : CatToPshFunctor (ProdCat C D) E,
    ∃ M : PrLMor (ProdCat C D) E,
      ∃ e : ∀ p : (ProdCat C D).Obj,
        PshIso (M.leftFun.obj (extProd (yoneda C p.1) (yoneda D p.2))) (B.obj p),
      ∀ {p q : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p q),
        PshHom.comp (e q).toHom (M.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) =
        PshHom.comp (B.map m) (e p).toHom) ∧
  (∀ M₁ M₂ : PrLMor (ProdCat C D) E,
    (∀ p : (ProdCat C D).Obj,
      PshIso ((restrictExtYoneda M₁.leftFun).obj p) ((restrictExtYoneda M₂.leftFun).obj p)) →
    (∃ e : ∀ p : (ProdCat C D).Obj,
      PshIso ((restrictExtYoneda M₁.leftFun).obj p) ((restrictExtYoneda M₂.leftFun).obj p),
      ∀ {p q : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p q),
        PshHom.comp (e q).toHom ((restrictExtYoneda M₁.leftFun).map m) =
        PshHom.comp ((restrictExtYoneda M₂.leftFun).map m) (e p).toHom) →
    Nonempty (PshNatIso M₁.leftFun M₂.leftFun))

/-! ### Symmetric monoidal coherence maps on external products `⊠` -/

/-- Associator isomorphism `(F ⊠ G) ⊠ H ≅ prodAssoc^* (F ⊠ (G ⊠ H))`. -/
def extAssocIso {C D E : SmallCat.{u}} (F : Psh C) (G : Psh D) (H : Psh E) :
    PshIso (extProd (extProd F G) H)
      ((pshPullback (prodAssoc C D E)).obj (extProd F (extProd G H))) where
  toHom :=
    { app := fun _ x => (x.1.1, (x.1.2, x.2))
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun _ x => ((x.1, x.2.1), x.2.2)
      naturality := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

/-- Symmetry isomorphism `F ⊠ G ≅ prodSwap^* (G ⊠ F)`. -/
def extSwapIso {C D : SmallCat.{u}} (F : Psh C) (G : Psh D) :
    PshIso (extProd F G) ((pshPullback (prodSwap C D)).obj (extProd G F)) where
  toHom :=
    { app := fun _ x => (x.2, x.1)
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun _ x => (x.2, x.1)
      naturality := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

/-- Left unitor isomorphism `y_1(*) ⊠ F ≅ prodLeftUnitor^* F`. -/
def extLeftUnitorIso {C : SmallCat.{u}} (F : Psh C) :
    PshIso (extProd (yoneda UnitCat.{u} PUnit.unit) F)
      ((pshPullback (prodLeftUnitor C)).obj F) where
  toHom :=
    { app := fun _ x => x.2
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun _ x => (PUnit.unit, x)
      naturality := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

/-- Right unitor isomorphism `F ⊠ y_1(*) ≅ prodRightUnitor^* F`. -/
def extRightUnitorIso {C : SmallCat.{u}} (F : Psh C) :
    PshIso (extProd F (yoneda UnitCat.{u} PUnit.unit))
      ((pshPullback (prodRightUnitor C)).obj F) where
  toHom :=
    { app := fun _ x => x.1
      naturality := fun _ _ => rfl }
  invHom :=
    { app := fun _ x => (x, PUnit.unit)
      naturality := fun _ _ => rfl }
  left_inv := rfl
  right_inv := rfl

/-! ### Main Theorem -/

/-- **Main Theorem (MathOverflow 445166)**:
The presheaf constructions $\mathcal{P}^* : \mathbf{Cat}^{\mathrm{op}} \to \mathbf{Pr}^{\mathrm{L}}$,
$\mathcal{P}_{(!)} : \mathbf{Cat} \to \mathbf{Pr}^{\mathrm{L}}$, and
$\mathcal{P}_{(*)} : \mathbf{Cat} \to \mathbf{Pr}^{\mathrm{R}}$ satisfy:

1. **Triple adjunction and functoriality**: For every $f : C \to D$,
   $f_! \dashv f^* \dashv f_*$ holds constructively, realizing $f^*$ and $f_!$ as morphisms
   in $\mathbf{Pr}^{\mathrm{L}}$ and $f_*$ as a morphism in $\mathbf{Pr}^{\mathrm{R}}$,
   all functorial in $f$.
2. **Tensor product universal property**: For all small categories $C, D, E$,
   $\mathcal{P}(C \times D)$ satisfies the Lurie/Day-Kelly universal property of
   $\mathcal{P}(C) \otimes \mathcal{P}(D)$ in $\mathbf{Pr}^{\mathrm{L}}$.
3. **Question 1 ($\mathcal{P}^* : \mathbf{Cat}^{\mathrm{op}} \to \mathbf{Pr}^{\mathrm{L}}$)**:
   $\mathcal{P}^*$ is canonically strong symmetric monoidal:
   $(f \times g)^*(F' \boxtimes G') = f^* F' \boxtimes g^* G'$ strictly and naturally, and
   the associator, symmetry, and unitors on $\boxtimes$ satisfy Mac Lane's pentagon,
   triangle, symmetry involution, and hexagon coherence identities.
4. **Question 2a ($\mathcal{P}_{(!)} : \mathbf{Cat} \to \mathbf{Pr}^{\mathrm{L}}$)**:
   $\mathcal{P}_{(!)}$ is canonically strong symmetric monoidal: there is a natural
   isomorphism $(f \times g)_!(F \boxtimes G) \cong f_! F \boxtimes g_! G$ compatible with
   the unit and symmetry isomorphisms.
5. **Question 2b ($\mathcal{P}_{(*)} : \mathbf{Cat} \to \mathbf{Pr}^{\mathrm{R}}$ and sharp contrast)**:
   Passing to right adjoints from $\mathcal{P}^*$ realizes $\mathcal{P}_{(*)}$ in
   $\mathbf{Pr}^{\mathrm{R}} \simeq (\mathbf{Pr}^{\mathrm{L}})^{\mathrm{op}}$ with a
   canonical lax comparison $f_* F \boxtimes g_* G \to (f \times g)_*(F \boxtimes G)$,
   which is NOT an isomorphism in general (witnessed explicitly over
   $\emptyset \to \mathbf{1}$ and $\mathrm{id}_{\mathbf{1}}$). -/
theorem main :
    -- Part 1: Triple adjunction f_! ⊣ f^* ⊣ f_* and functoriality
    ((∀ {C D : SmallCat.{u}} (f : CatFunctor C D),
        Nonempty (PshAdjunction (pshLan f) (pshPullback f)) ∧
        Nonempty (PshAdjunction (pshPullback f) (pshRan f))) ∧
     (∀ C : SmallCat.{u},
        pshPullback (CatFunctor.id C) = PshFunctor.id C ∧
        Nonempty (PshNatIso (pshLan (CatFunctor.id C)) (PshFunctor.id C)) ∧
        Nonempty (PshNatIso (pshRan (CatFunctor.id C)) (PshFunctor.id C))) ∧
     (∀ {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D),
        pshPullback (CatFunctor.comp g f) = PshFunctor.comp (pshPullback f) (pshPullback g) ∧
        Nonempty (PshNatIso (pshLan (CatFunctor.comp g f))
          (PshFunctor.comp (pshLan g) (pshLan f))) ∧
        Nonempty (PshNatIso (pshRan (CatFunctor.comp g f))
          (PshFunctor.comp (pshRan g) (pshRan f))))) ∧
    -- Part 2: Universal property of Psh (C × D) as Psh C ⊗ Psh D in Pr^L
    (∀ C D E : SmallCat.{u}, PshTensorUniversal C D E) ∧
    -- Part 3: Question 1 — Strong symmetric monoidal structure on P^* : Cat^op → Pr^L
    ((∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
        (F' : Psh C') (G' : Psh D'),
        (pshPullback (CatFunctor.prod f g)).obj (extProd F' G') =
        extProd ((pshPullback f).obj F') ((pshPullback g).obj G')) ∧
     (∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
        {F₁ F₂ : Psh C'} {G₁ G₂ : Psh D'} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
        (pshPullback (CatFunctor.prod f g)).map (extProdMap α β) =
        extProdMap ((pshPullback f).map α) ((pshPullback g).map β)) ∧
     -- Mac Lane pentagon coherence on ((F ⊠ G) ⊠ H) ⊠ K
     (∀ {A B C D : SmallCat.{u}} (F : Psh A) (G : Psh B) (H : Psh C) (K : Psh D)
        (a : A.Obj) (b : B.Obj) (c : C.Obj) (d : D.Obj)
        (x : (((extProd (extProd (extProd F G) H) K).obj (((a, b), c), d)))),
        (extAssocIso F G (extProd H K)).toHom.app ((a, b), (c, d))
          ((extAssocIso (extProd F G) H K).toHom.app (((a, b), c), d) x) =
        (extProdMap (PshHom.id F) (extAssocIso G H K).toHom).app (a, ((b, c), d))
          ((extAssocIso F (extProd G H) K).toHom.app ((a, (b, c)), d)
            ((extProdMap (extAssocIso F G H).toHom (PshHom.id K)).app (((a, b), c), d) x))) ∧
     -- Mac Lane triangle coherence on (F ⊠ y_1) ⊠ G
     (∀ {A B : SmallCat.{u}} (F : Psh A) (G : Psh B) (a : A.Obj) (b : B.Obj)
        (x : (extProd (extProd F (yoneda UnitCat.{u} PUnit.unit)) G).obj ((a, PUnit.unit), b)),
        (extProdMap (extRightUnitorIso F).toHom (PshHom.id G)).app ((a, PUnit.unit), b) x =
        (extProdMap (PshHom.id F) (extLeftUnitorIso G).toHom).app (a, (PUnit.unit, b))
          ((extAssocIso F (yoneda UnitCat.{u} PUnit.unit) G).toHom.app ((a, PUnit.unit), b) x)) ∧
     -- Symmetry involution σ ∘ σ = id
     (∀ {A B : SmallCat.{u}} (F : Psh A) (G : Psh B) (a : A.Obj) (b : B.Obj)
        (x : (extProd F G).obj (a, b)),
        (extSwapIso G F).toHom.app (b, a) ((extSwapIso F G).toHom.app (a, b) x) = x) ∧
     -- Mac Lane hexagon coherence for (extAssocIso, extSwapIso)
     (∀ {A B C : SmallCat.{u}} (F : Psh A) (G : Psh B) (H : Psh C)
        (a : A.Obj) (b : B.Obj) (c : C.Obj)
        (x : (extProd (extProd F G) H).obj ((a, b), c)),
        (extAssocIso G H F).toHom.app ((b, c), a)
          ((extSwapIso F (extProd G H)).toHom.app (a, (b, c))
            ((extAssocIso F G H).toHom.app ((a, b), c) x)) =
        (extProdMap (PshHom.id G) (extSwapIso F H).toHom).app (b, (a, c))
          ((extAssocIso G F H).toHom.app ((b, a), c)
            ((extProdMap (extSwapIso F G).toHom (PshHom.id H)).app ((a, b), c) x)))) ∧
    -- Part 4: Question 2a — Strong symmetric monoidal structure on P_(!) : Cat → Pr^L
    ((∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D'),
        ∃ μ : ∀ (F : Psh C) (G : Psh D),
          PshIso ((pshLan (CatFunctor.prod f g)).obj (extProd F G))
            (extProd ((pshLan f).obj F) ((pshLan g).obj G)),
        ∀ {F₁ F₂ : Psh C} {G₁ G₂ : Psh D} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
          PshHom.comp (μ F₂ G₂).toHom ((pshLan (CatFunctor.prod f g)).map (extProdMap α β)) =
          PshHom.comp (extProdMap ((pshLan f).map α) ((pshLan g).map β)) (μ F₁ G₁).toHom) ∧
     (∀ {C : SmallCat.{u}} (F : Psh C),
        Nonempty (PshIso ((pshLan (prodLeftUnitor C)).obj
          (extProd (yoneda UnitCat.{u} PUnit.unit) F)) F)) ∧
     (∀ {C D : SmallCat.{u}} (F : Psh C) (G : Psh D),
        Nonempty (PshIso ((pshLan (prodSwap C D)).obj (extProd F G)) (extProd G F)))) ∧
    -- Part 5: Question 2b — P_(*) : Cat → Pr^R via right adjoints, lax comparison, and
    -- sharp non-strongness counterexample on pointwise ⊠
    ((∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D'),
        ∃ ρ : ∀ (F : Psh C) (G : Psh D),
          PshHom (extProd ((pshRan f).obj F) ((pshRan g).obj G))
            ((pshRan (CatFunctor.prod f g)).obj (extProd F G)),
        ∀ {F₁ F₂ : Psh C} {G₁ G₂ : Psh D} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
          PshHom.comp ((pshRan (CatFunctor.prod f g)).map (extProdMap α β)) (ρ F₁ G₁) =
          PshHom.comp (ρ F₂ G₂) (extProdMap ((pshRan f).map α) ((pshRan g).map β))) ∧
     (∀ {C D : SmallCat.{u}} (f : CatFunctor C D),
        ∃ M : PrRMor C D, M.rightFun = pshRan f ∧ M.leftAdj = pshPullback f) ∧
     ¬ Nonempty (PshIso
        (extProd ((pshRan emptyToUnit.{u}).obj (emptyPsh EmptyCat.{u}))
          ((pshRan (CatFunctor.id UnitCat.{u})).obj (emptyPsh UnitCat.{u})))
        ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
          (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u}))))) := by
  sorry

end OMA.S_mo_445166
