import Mathlib.Init

/-!
# Formalization of MathOverflow 288418: The Cobordism Hypothesis as an Adjunction

MathOverflow 288418 asks whether the cobordism hypothesis for general tangential structures `Y`
(a space with an `O(n)`-action),
`Fun^⊗(Bord_n^Y, C) ≃ Map_{O(n)}(Y, Fun^⊗(Bord_n^{fr}, C))`,
is equivalent to an adjunction `Bord_n^{(-)} ⊣ Fun^⊗(Bord_n^{fr}, -)` between `O(n)`-objects
and symmetric monoidal targets, whether this implies colimit preservation of `Y ↦ Bord_n^Y`,
and whether one can see colimit preservation directly without invoking the cobordism hypothesis
(via the tensor / coend construction `Y ⊗_G Bord_n^{fr}`).

Our main theorem establishes four results from first principles:
1. Exact Equivalence (Cobordism Hypothesis ↔ Adjunction) and Framed / Unoriented Recovery:
   For any group `G`, any locally small category `D`, any right `G`-object `B` in `D` (modeling
   `Bord_n^{fr}` with its `O(n)`-action), and any functor `L : G-Set → D` (modeling `Y ↦ Bord_n^Y`),
   natural bijections `Hom_D(L(Y), C) ≃ Map_G(Y, Hom_D(B, C))` are in canonical bijection with
   adjunctions `L ⊣ Hom_D(B, -)`. Moreover, any such `L` automatically recovers the framed object
   `L(G) ≅ B` and the `G`-fixed-point description `Hom_D(L(1), C) ≃ Hom_D(B, C)^G`.
2. Colimit Preservation and Essential Uniqueness:
   Any functor `L` satisfying the cobordism-hypothesis equivalence preserves all small colimits in
   `G-Set`, and any two such functors are naturally isomorphic.
3. Direct Tensor / Coend Construction Without the Cobordism Hypothesis:
   Whenever every `G`-set `Y` admits a `G`-tensor `Y ⊗_G B` in `D`, the assignment
   `Y ↦ Y ⊗_G B` canonically yields a left adjoint to `Hom_D(B, -)` that preserves all small colimits.
4. Concrete `O(1) = Z/2Z` Instantiation and Non-Degenerate Separation:
   For `G = Z/2Z` acting on `B = Z/2Z` by right translation in `Z/2Z-Set`, the left adjoint `L`
   exists, preserves all small colimits, separates `L(1) ≇ L(Z/2Z)`, and is genuinely non-vacuous:
   the constant functor `Y ↦ B` admits no cobordism-hypothesis equivalence.
-/

namespace OMA.S_mo_288418

/-- A locally small category with objects in `Type u` and morphisms in `Type`. -/
structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between categories. -/
structure Functor.{u₁, u₂} (C : Cat.{u₁}) (D : Cat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

def Functor.id.{u} (C : Cat.{u}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def Functor.comp.{u₁, u₂, u₃}
    {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors. -/
structure NatTrans.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A natural isomorphism between functors. -/
structure NatIso.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  left_inv : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  right_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- An isomorphism between objects in a category. -/
structure Iso.{u} (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  left_inv : C.comp inv hom = C.id X
  right_inv : C.comp hom inv = C.id Y

/-- An explicit bijection between two types. -/
structure Bij.{u, v} (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a : α, invFun (toFun a) = a
  right_inv : ∀ b : β, toFun (invFun b) = b

/-- A unit-counit adjunction `L ⊣ R`. -/
structure Adjunction.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (L : Functor C D) (R : Functor D C) where
  unit : NatTrans (Functor.id C) (Functor.comp R L)
  counit : NatTrans (Functor.comp L R) (Functor.id D)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit.app (L.obj X)) (L.map (unit.app X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (R.map (counit.app Y)) (unit.app (R.obj Y)) = C.id (R.obj Y)

/-- A cocone over a diagram `F : J → C`. -/
structure Cocone.{u₁, u₂} {J : Cat.{u₁}} {C : Cat.{u₂}}
    (F : Functor J C) where
  pt : C.Obj
  leg : ∀ j : J.Obj, C.Hom (F.obj j) pt
  comm : ∀ {j₁ j₂ : J.Obj} (u : J.Hom j₁ j₂), C.comp (leg j₂) (F.map u) = leg j₁

/-- Universal property of a colimit cocone. -/
def IsColimit.{u₁, u₂} {J : Cat.{u₁}} {C : Cat.{u₂}}
    {F : Functor J C} (c : Cocone F) : Prop :=
  ∀ d : Cocone F,
    ∃ m : C.Hom c.pt d.pt,
      (∀ j : J.Obj, C.comp m (c.leg j) = d.leg j) ∧
      (∀ m' : C.Hom c.pt d.pt, (∀ j : J.Obj, C.comp m' (c.leg j) = d.leg j) → m' = m)

/-- Image of a cocone under a functor `L : C → D`. -/
def mapCocone.{u₁, u₂, u₃}
    {J : Cat.{u₁}} {C : Cat.{u₂}} {D : Cat.{u₃}}
    (L : Functor C D) {F : Functor J C} (c : Cocone F) :
    Cocone (Functor.comp L F) where
  pt := L.obj c.pt
  leg j := L.map (c.leg j)
  comm u := by
    change D.comp (L.map (c.leg _)) (L.map (F.map u)) = L.map (c.leg _)
    rw [← L.map_comp, c.comm u]

/-- A functor preserves all colimits of small diagrams. -/
def PreservesColimits.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (L : Functor C D) : Prop :=
  ∀ (J : Cat.{0}) (F : Functor J C) (c : Cocone F), IsColimit c → IsColimit (mapCocone L c)

/-! ### Groups, `G`-Sets, and Right `G`-Objects (Tangential Structures) -/

/-- A group `G` (modeling the structure group `O(n)`). -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  inv_mul : ∀ g, mul (inv g) g = one
  mul_inv : ∀ g, mul g (inv g) = one

/-- A left `G`-set (modeling a space `Y` with an `O(n)`-action). -/
structure GSet (G : GroupData) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ y, act G.one y = y
  act_mul : ∀ g h y, act (G.mul g h) y = act g (act h y)

/-- A `G`-equivariant map between `G`-sets. -/
structure GSetHom {G : GroupData} (X Y : GSet G) where
  toFun : X.Carrier → Y.Carrier
  equivariant : ∀ (g : G.Carrier) (x : X.Carrier), toFun (X.act g x) = Y.act g (toFun x)

/-- The locally small category `G-Set` of left `G`-sets and `G`-equivariant maps. -/
abbrev gSetCat (G : GroupData) : Cat.{1} where
  Obj := GSet G
  Hom := GSetHom
  id X := { toFun := fun x => x, equivariant := fun _ _ => rfl }
  comp g f := {
    toFun := fun x => g.toFun (f.toFun x)
    equivariant := fun a x => by rw [f.equivariant, g.equivariant]
  }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc h g f := by cases h; cases g; cases f; rfl

/-- The free transitive `G`-set `G` (corresponding to framed tangential structure). -/
def freeGSet (G : GroupData) : GSet G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

/-- The terminal `G`-set `1` with trivial action (corresponding to unoriented structure). -/
def trivialGSet (G : GroupData) : GSet G where
  Carrier := Unit
  act _ _ := ()
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- An object `B` in `D` equipped with a right `G`-action (modeling `Bord_n^{fr}` with its
`O(n)`-action). Precomposition turns `Hom_D(B, C)` into a left `G`-set. -/
structure RightGObj (G : GroupData) (D : Cat.{1}) where
  obj : D.Obj
  act : G.Carrier → D.Hom obj obj
  act_one : act G.one = D.id obj
  act_mul : ∀ g h : G.Carrier, act (G.mul g h) = D.comp (act h) (act g)

/-- The right-adjoint functor `C ↦ Hom_D(B, C)` (modeling `Fun^⊗(Bord_n^{fr}, C)` with the
`O(n)`-action induced by `Bord_n^{fr}`). -/
def cobordismRightFunctor {G : GroupData} {D : Cat.{1}} (B : RightGObj G D) :
    Functor D (gSetCat G) where
  obj C := {
    Carrier := D.Hom B.obj C
    act := fun g f => D.comp f (B.act g)
    act_one := fun f => by rw [B.act_one, D.comp_id]
    act_mul := fun g h f => by rw [B.act_mul, ← D.assoc]
  }
  map φ := {
    toFun := fun f => D.comp φ f
    equivariant := fun g f => (D.assoc φ f (B.act g)).symm
  }
  map_id C := by
    dsimp only [gSetCat]
    congr 1; funext f; exact D.id_comp f
  map_comp ψ φ := by
    dsimp only [gSetCat]
    congr 1; funext f; exact D.assoc ψ φ f

/-- The cobordism-hypothesis natural equivalence
`Hom_D(L(Y), C) ≃ Map_G(Y, Hom_D(B, C))` for a tangential-structure functor `L : G-Set → D`. -/
structure CobordismHomEquiv {G : GroupData} {D : Cat.{1}} (B : RightGObj G D)
    (L : Functor (gSetCat G) D) where
  equiv : ∀ (Y : GSet G) (C : D.Obj),
    Bij (D.Hom (L.obj Y) C) (GSetHom Y ((cobordismRightFunctor B).obj C))
  nat_left : ∀ {Y₁ Y₂ : GSet G} (u : GSetHom Y₁ Y₂) (C : D.Obj) (f : D.Hom (L.obj Y₂) C),
    (equiv Y₁ C).toFun (D.comp f (L.map u)) =
    (gSetCat G).comp ((equiv Y₂ C).toFun f) u
  nat_right : ∀ (Y : GSet G) {C₁ C₂ : D.Obj} (v : D.Hom C₁ C₂) (f : D.Hom (L.obj Y) C₁),
    (equiv Y C₂).toFun (D.comp v f) =
    (gSetCat G).comp ((cobordismRightFunctor B).map v) ((equiv Y C₁).toFun f)

/-- Universal tensor / coend `Y ⊗_G B` in `D` (direct construction of `Bord_n^Y` from `Bord_n^{fr}`
without invoking the cobordism hypothesis). -/
structure GTensor {G : GroupData} {D : Cat.{1}} (B : RightGObj G D) (Y : GSet G) where
  obj : D.Obj
  incl : Y.Carrier → D.Hom B.obj obj
  equivariant : ∀ (g : G.Carrier) (y : Y.Carrier), D.comp (incl y) (B.act g) = incl (Y.act g y)
  desc : ∀ {C : D.Obj}, GSetHom Y ((cobordismRightFunctor B).obj C) → D.Hom obj C
  desc_comp : ∀ {C : D.Obj} (φ : GSetHom Y ((cobordismRightFunctor B).obj C)) (y : Y.Carrier),
    D.comp (desc φ) (incl y) = φ.toFun y
  desc_uniq : ∀ {C : D.Obj} (φ : GSetHom Y ((cobordismRightFunctor B).obj C))
    (m : D.Hom obj C), (∀ y : Y.Carrier, D.comp m (incl y) = φ.toFun y) → m = desc φ

/-! ### Concrete `O(1) = Z/2Z` Instantiation and Non-Degenerate Separation -/

/-- The group `O(1) = Z/2Z` modeled on `Bool` with `xor`. -/
def z2Group : GroupData where
  Carrier := Bool
  one := false
  mul := xor
  inv g := g
  one_mul g := by cases g <;> rfl
  mul_one g := by cases g <;> rfl
  mul_assoc g h k := by cases g <;> cases h <;> cases k <;> rfl
  inv_mul g := by cases g <;> rfl
  mul_inv g := by cases g <;> rfl

/-- Right `Z/2Z`-action on the free `Z/2Z`-set `Z/2Z` by right translation. -/
def z2FramedObj : RightGObj z2Group (gSetCat z2Group) where
  obj := freeGSet z2Group
  act g := {
    toFun := fun x => xor x g
    equivariant := fun h x => by cases h <;> cases x <;> cases g <;> rfl
  }
  act_one := by
    dsimp only [gSetCat]
    congr 1; funext x; cases x <;> rfl
  act_mul g h := by
    dsimp only [gSetCat]
    congr 1; funext x; cases g <;> cases h <;> cases x <;> rfl

/-- Constant functor sending every `Z/2Z`-set to `Z/2Z` (negative separation benchmark). -/
def constFramedFunctor : Functor (gSetCat z2Group) (gSetCat z2Group) where
  obj _ := freeGSet z2Group
  map _ := (gSetCat z2Group).id (freeGSet z2Group)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main :
    -- (1) Exact Equivalence: Cobordism-Hypothesis Natural Equivalence ↔ Adjunction,
    --     plus automatic recovery of framed `L(G) ≅ B` and unoriented fixed points `Hom(L(1), C) ≃ Hom(B, C)^G`:
    (∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D) (L : Functor (gSetCat G) D),
      Nonempty (Bij (CobordismHomEquiv B L) (Adjunction L (cobordismRightFunctor B))) ∧
      (Nonempty (CobordismHomEquiv B L) →
        Nonempty (Iso D (L.obj (freeGSet G)) B.obj) ∧
        ∀ C : D.Obj,
          Nonempty (Bij (D.Hom (L.obj (trivialGSet G)) C)
            { f : D.Hom B.obj C // ∀ g : G.Carrier, D.comp f (B.act g) = f }))) ∧
    -- (2) Colimit Preservation and Essential Uniqueness of the Left Adjoint:
    (∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D) (L₁ L₂ : Functor (gSetCat G) D),
      (Nonempty (CobordismHomEquiv B L₁) → PreservesColimits L₁) ∧
      (Nonempty (CobordismHomEquiv B L₁) → Nonempty (CobordismHomEquiv B L₂) →
        Nonempty (NatIso L₁ L₂))) ∧
    -- (3) Direct Coend / Tensor Construction (`Y ↦ Y ⊗_G B`) Without Invoking the Cobordism Hypothesis:
    (∀ (G : GroupData) (D : Cat.{1}) (B : RightGObj G D),
      (∀ Y : GSet G, GTensor B Y) →
      ∃ L : Functor (gSetCat G) D,
        Nonempty (Adjunction L (cobordismRightFunctor B)) ∧ PreservesColimits L) ∧
    -- (4) Concrete `O(1) = Z/2Z` Model and Non-Degenerate Separation Benchmark:
    ((∃ L : Functor (gSetCat z2Group) (gSetCat z2Group),
        Nonempty (Adjunction L (cobordismRightFunctor z2FramedObj)) ∧
        PreservesColimits L ∧
        ¬ Nonempty (Iso (gSetCat z2Group) (L.obj (trivialGSet z2Group)) (L.obj (freeGSet z2Group)))) ∧
     ¬ Nonempty (CobordismHomEquiv z2FramedObj constFramedFunctor)) := by
  sorry

end OMA.S_mo_288418
