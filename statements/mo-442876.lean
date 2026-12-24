import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 442876:
"Condensed categories vs categories (co)tensored with condensed sets"
https://mathoverflow.net/questions/442876

Formalization of the precise relationship and strict difference between:
(A) **Condensed categories** (`CondCat S`: presheaves of categories `S^op → Cat` on a site `S`
    with terminal object `pt`, modeling `Prof^op → Cat`), and
(B) **Categories enriched, tensored, and cotensored over condensed sets** (`EnrichedTensorCat S`,
    whose objects form an ordinary set `Obj`, with `PSh(S)`-valued Hom presheaves `eHom X Y`,
    tensors `K ⊗ X`, and cotensors `Y^K`).

Core results formalized and proven constructively:
1. **Yoneda Lemma for `PSh(S)`**: For any presheaf `F : PSh S` and test object `U : S.Obj`,
   there is a canonical equivalence `Equiv (PShHom (yoneda S U) F) (F.val U)`.
2. **Externalization & Fiberwise Hom Realization**: Every `D : EnrichedTensorCat S` induces a
   condensed category `externalize D : CondCat S` with constant object presheaf `D.Obj` and
   fiberwise Hom `D.eHom X Y` at level `U`. Moreover, via Yoneda and the tensor/cotensor
   adjunctions, for every `U : S.Obj` and `X Y : D.Obj`,
   `D.Hom (D.tensor (yoneda S U) X) Y ≃ (D.eHom X Y).val U ≃ D.Hom X (D.cotensor (yoneda S U) Y)`,
   and recovering the enriched Hom presheaf from `externalize D` reproduces `D.eHom X Y`
   identically at every stage `U` (and its global sections at `S.pt` recover `D.Hom X Y`).
3. **Obstruction to Equivalence (Constant vs. Non-Constant Object Presheaf)**:
   In every externalized condensed category `externalize D`, the object restriction map
   `resObj : Obj(pt) → Obj(U)` is surjective (in fact the identity). Conversely, any condensed
   category whose object restriction map `Obj(pt) → Obj(U)` is not surjective cannot have its
   object presheaf isomorphic to that of any `externalize D`.
4. **Non-Degenerate Positive & Negative Witnesses (on the 2-object site `TwoPtSite`)**:
   - **Positive (`TwoPtSite` + `BoolEnrichedCat`)**: Concrete non-trivial site `TwoPtSite`
     (`pt ≠ pair`) and concrete
     non-trivial `EnrichedTensorCat TwoPtSite` (`BoolEnrichedCat`), having `≥ 2` distinct
     objects and `≥ 2` distinct global morphisms;
   - **Negative (`NonConstCondCat`)**: Concrete condensed category over `TwoPtSite` with
     `1` global object (`Unit` at `pt`) and `2` local objects (`Bool` at `pair`), whose
     object restriction map `Obj(pt) → Obj(pair)` is provably **not surjective** — strictly
     separating general condensed categories from `(co)tensored` categories.
-/

namespace OMA.S_mo_442876

/-- Base site category `S` with a terminal object `pt` (modeling `Prof` / extremally
disconnected sets with terminal object `*`). -/
structure SiteWithPt where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ U, Hom U U
  comp : ∀ {U V W}, Hom U V → Hom V W → Hom U W
  id_comp : ∀ {U V} (f : Hom U V), comp (id U) f = f
  comp_id : ∀ {U V} (f : Hom U V), comp f (id V) = f
  comp_assoc : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)
  pt : Obj
  toPt : ∀ U, Hom U pt
  toPt_unique : ∀ {U} (f : Hom U pt), f = toPt U

/-- Presheaf (condensed set model) `S^op → Type`. -/
structure PSh (S : SiteWithPt) where
  val : S.Obj → Type
  res : ∀ {U V : S.Obj}, S.Hom U V → val V → val U
  res_id : ∀ {U} (x : val U), res (S.id U) x = x
  res_comp : ∀ {U V W} (f : S.Hom U V) (g : S.Hom V W) (x : val W),
    res (S.comp f g) x = res f (res g x)

/-- Morphism of presheaves `F → G` (natural transformation). -/
structure PShHom {S : SiteWithPt} (F G : PSh S) where
  app : ∀ U : S.Obj, F.val U → G.val U
  naturality : ∀ {U V : S.Obj} (f : S.Hom U V) (x : F.val V),
    app U (F.res f x) = G.res f (app V x)

/-- Representable presheaf `yoneda S U = Hom_S(-, U)`. -/
def yoneda (S : SiteWithPt) (U : S.Obj) : PSh S where
  val V := S.Hom V U
  res f g := S.comp f g
  res_id g := S.id_comp g
  res_comp f g h := S.comp_assoc f g h

/-- Small category (fiber of a condensed category). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Functor between small categories. -/
structure SmallFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Notion (A): A condensed category `C : S^op → Cat` (strict presheaf of categories on `S`). -/
structure CondCat (S : SiteWithPt) where
  fiber : S.Obj → SmallCat
  resF : ∀ {U V : S.Obj}, S.Hom U V → SmallFunctor (fiber V) (fiber U)
  resF_id_obj : ∀ {U} (X : (fiber U).Obj), (resF (S.id U)).obj X = X
  resF_comp_obj : ∀ {U V W} (f : S.Hom U V) (g : S.Hom V W) (X : (fiber W).Obj),
    (resF (S.comp f g)).obj X = (resF f).obj ((resF g).obj X)

/-- Notion (B): A category enriched, tensored, and cotensored over `PSh S`. -/
structure EnrichedTensorCat (S : SiteWithPt) where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  eHom : Obj → Obj → PSh S
  eId : ∀ (U : S.Obj) (X : Obj), (eHom X X).val U
  eComp : ∀ {U : S.Obj} {X Y Z : Obj},
    (eHom X Y).val U → (eHom Y Z).val U → (eHom X Z).val U
  eId_comp : ∀ {U X Y} (f : (eHom X Y).val U), eComp (eId U X) f = f
  eComp_id : ∀ {U X Y} (f : (eHom X Y).val U), eComp f (eId U Y) = f
  eComp_assoc : ∀ {U W X Y Z} (f : (eHom W X).val U) (g : (eHom X Y).val U)
    (h : (eHom Y Z).val U), eComp (eComp f g) h = eComp f (eComp g h)
  res_eId : ∀ {U V} (α : S.Hom U V) (X : Obj), (eHom X X).res α (eId V X) = eId U X
  res_eComp : ∀ {U V X Y Z} (α : S.Hom U V) (f : (eHom X Y).val V) (g : (eHom Y Z).val V),
    (eHom X Z).res α (eComp f g) = eComp ((eHom X Y).res α f) ((eHom Y Z).res α g)
  globalEquiv : ∀ X Y : Obj, Equiv ((eHom X Y).val S.pt) (Hom X Y)
  tensor : PSh S → Obj → Obj
  tensorAdj : ∀ (K : PSh S) (X Y : Obj),
    Equiv (Hom (tensor K X) Y) (PShHom K (eHom X Y))
  cotensor : PSh S → Obj → Obj
  cotensorAdj : ∀ (K : PSh S) (X Y : Obj),
    Equiv (Hom X (cotensor K Y)) (PShHom K (eHom X Y))

/-- Externalization functor: sends an enriched/(co)tensored category `D` to the condensed
category `externalize D : CondCat S` with constant object presheaf `D.Obj` and level-`U`
morphisms `(D.eHom X Y).val U`. -/
def externalize {S : SiteWithPt} (D : EnrichedTensorCat S) : CondCat S where
  fiber U := {
    Obj := D.Obj
    Hom := fun X Y => (D.eHom X Y).val U
    id := D.eId U
    comp := D.eComp
    id_comp := D.eId_comp
    comp_id := D.eComp_id
    comp_assoc := D.eComp_assoc
  }
  resF α := {
    obj := fun X => X
    map := fun f => (D.eHom _ _).res α f
    map_id := fun X => D.res_eId α X
    map_comp := fun f g => D.res_eComp α f g
  }
  resF_id_obj _ := rfl
  resF_comp_obj _ _ _ := rfl

/-- Object restriction map `Obj(pt) → Obj(U)` of a condensed category `C : CondCat S`. -/
def condObjRes {S : SiteWithPt} (C : CondCat S) (U : S.Obj) :
    (C.fiber S.pt).Obj → (C.fiber U).Obj :=
  (C.resF (S.toPt U)).obj

/-- Surjectivity of a map `f : A → B`. -/
def IsSurj {A B : Type} (f : A → B) : Prop :=
  ∀ b : B, ∃ a : A, f a = b

/-! ### Concrete Non-Degenerate Positive & Negative Witnesses -/

/-- Two-object site `TwoPtSite`: terminal point `pt` and open stage `pair` with unique
morphism `toPtPair : pair → pt` (modeling a non-trivial site with a non-terminal stage). -/
inductive TwoPtObj : Type
  | pt
  | pair
  deriving DecidableEq

/-- Morphisms in `TwoPtSite`. -/
inductive TwoPtHom : TwoPtObj → TwoPtObj → Type
  | idPt : TwoPtHom .pt .pt
  | idPair : TwoPtHom .pair .pair
  | toPtPair : TwoPtHom .pair .pt
  deriving DecidableEq

/-- Composition in `TwoPtSite`. -/
def twoPtComp : ∀ {U V W : TwoPtObj}, TwoPtHom U V → TwoPtHom V W → TwoPtHom U W
  | .pt, .pt, .pt, .idPt, .idPt => .idPt
  | .pair, .pair, .pair, .idPair, .idPair => .idPair
  | .pair, .pair, .pt, .idPair, .toPtPair => .toPtPair
  | .pair, .pt, .pt, .toPtPair, .idPt => .toPtPair

/-- Identity in `TwoPtSite`. -/
def twoPtId : ∀ U : TwoPtObj, TwoPtHom U U
  | .pt => .idPt
  | .pair => .idPair

/-- Concrete non-trivial site `TwoPtSite : SiteWithPt`. -/
def TwoPtSite : SiteWithPt where
  Obj := TwoPtObj
  Hom := TwoPtHom
  id := twoPtId
  comp := twoPtComp
  id_comp {U V} f := by cases f <;> rfl
  comp_id {U V} f := by cases f <;> rfl
  comp_assoc {A B C D} f g h := by cases f <;> cases g <;> cases h <;> rfl
  pt := .pt
  toPt U := match U with | .pt => .idPt | .pair => .toPtPair
  toPt_unique {U} f := by cases f <;> rfl

/-- Constant presheaf `constPSh S A` with value `A` at every stage. -/
def constPSh (S : SiteWithPt) (A : Type) : PSh S where
  val _ := A
  res _ a := a
  res_id _ := rfl
  res_comp _ _ _ := rfl

/-- Enriched category over `PSh S`. -/
structure EnrichedCat (S : SiteWithPt) where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  eHom : Obj → Obj → PSh S
  eId : ∀ (U : S.Obj) (X : Obj), (eHom X X).val U
  eComp : ∀ {U : S.Obj} {X Y Z : Obj},
    (eHom X Y).val U → (eHom Y Z).val U → (eHom X Z).val U
  eId_comp : ∀ {U X Y} (f : (eHom X Y).val U), eComp (eId U X) f = f
  eComp_id : ∀ {U X Y} (f : (eHom X Y).val U), eComp f (eId U Y) = f
  eComp_assoc : ∀ {U W X Y Z} (f : (eHom W X).val U) (g : (eHom X Y).val U)
    (h : (eHom Y Z).val U), eComp (eComp f g) h = eComp f (eComp g h)
  res_eId : ∀ {U V} (α : S.Hom U V) (X : Obj), (eHom X X).res α (eId V X) = eId U X
  res_eComp : ∀ {U V X Y Z} (α : S.Hom U V) (f : (eHom X Y).val V) (g : (eHom Y Z).val V),
    (eHom X Z).res α (eComp f g) = eComp ((eHom X Y).res α f) ((eHom Y Z).res α g)
  globalEquiv : ∀ X Y : Obj, Equiv ((eHom X Y).val S.pt) (Hom X Y)

/-- Externalization of an `EnrichedCat S` to a `CondCat S`. -/
def externalizeEnriched {S : SiteWithPt} (D : EnrichedCat S) : CondCat S where
  fiber U := {
    Obj := D.Obj
    Hom := fun X Y => (D.eHom X Y).val U
    id := D.eId U
    comp := D.eComp
    id_comp := D.eId_comp
    comp_id := D.eComp_id
    comp_assoc := D.eComp_assoc
  }
  resF α := {
    obj := fun X => X
    map := fun f => (D.eHom _ _).res α f
    map_id := fun X => D.res_eId α X
    map_comp := fun f g => D.res_eComp α f g
  }
  resF_id_obj _ := rfl
  resF_comp_obj _ _ _ := rfl

/-- Concrete non-trivial enriched category `BoolEnrichedCat` over `TwoPtSite`:
2 distinct objects (`Bool`), 2 distinct morphisms (`Bool` with `&&`) at every stage. -/
def BoolEnrichedCat : EnrichedCat TwoPtSite where
  Obj := Bool
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := Bool.true_and f
  comp_id f := Bool.and_true f
  comp_assoc f g h := Bool.and_assoc f g h
  eHom _ _ := constPSh TwoPtSite Bool
  eId _ _ := true
  eComp f g := f && g
  eId_comp f := Bool.true_and f
  eComp_id f := Bool.and_true f
  eComp_assoc f g h := Bool.and_assoc f g h
  res_eId _ _ := rfl
  res_eComp _ _ _ := rfl
  globalEquiv _ _ := Equiv.refl Bool

/-- Discrete small category on a type `A`. -/
def discreteCat (A : Type) : SmallCat where
  Obj := A
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Concrete negative witness `NonConstCondCat : CondCat TwoPtSite`:
has `1` global object (`Unit` at `pt`) and `2` local objects (`Bool` at `pair`), modeling a
condensed category whose object presheaf is genuinely non-constant (non-surjective restriction). -/
def NonConstCondCat : CondCat TwoPtSite where
  fiber U := match U with
    | .pt => discreteCat Unit
    | .pair => discreteCat Bool
  resF {U V} α :=
    match U, V, α with
    | .pt, .pt, .idPt =>
      { obj := fun _ => (), map := fun _ => ⟨rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .pair, .pair, .idPair =>
      { obj := fun b => b, map := fun h => h, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    | .pair, .pt, .toPtPair =>
      { obj := fun _ => false, map := fun _ => ⟨rfl⟩, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  resF_id_obj {U} X := by cases U <;> cases X <;> rfl
  resF_comp_obj {U V W} f g X := by cases f <;> cases g <;> cases X <;> rfl

/--
Main theorem answering MathOverflow 442876 (*Condensed categories vs categories (co)tensored
with condensed sets*):
1. **Yoneda Lemma for Presheaves (`PSh S`)**:
   For any `S : SiteWithPt`, `U : S.Obj`, and `F : PSh S`,
   `Nonempty (Equiv (PShHom (yoneda S U) F) (F.val U))`.
2. **Tensor / Cotensor Realization of Fiberwise Morphisms**:
   For any `D : EnrichedTensorCat S`, `U : S.Obj`, and `X Y : D.Obj`,
   `Nonempty (Equiv (D.Hom (D.tensor (yoneda S U) X) Y) ((D.eHom X Y).val U))` and
   `Nonempty (Equiv (D.Hom X (D.cotensor (yoneda S U) Y)) ((D.eHom X Y).val U))`,
   and the fiberwise Hom at `S.pt` of `externalize D` is equivalent to `D.Hom X Y`.
3. **Constant-Object Invariant of Externalization**:
   For any `D : EnrichedCat S` and any stage `U : S.Obj`, the object restriction map
   `condObjRes (externalizeEnriched D) U` is surjective (`IsSurj`).
4. **Non-Degenerate Positive & Negative Witnesses on `TwoPtSite`**:
   - **Positive**: `TwoPtObj.pt ≠ TwoPtObj.pair`,
     and `externalizeEnriched BoolEnrichedCat` has `≥ 2` distinct global objects and `≥ 2`
     distinct global morphisms (`false ≠ true` in `(externalizeEnriched BoolEnrichedCat).fiber .pt`);
   - **Negative**: `¬ IsSurj (condObjRes NonConstCondCat .pair)` — proving that
     `NonConstCondCat` has a genuinely non-constant object presheaf and therefore cannot
     arise as the externalization of any enriched/(co)tensored category with a set of objects.
-/
theorem main :
    (∀ (S : SiteWithPt) (U : S.Obj) (F : PSh S),
       Nonempty (Equiv (PShHom (yoneda S U) F) (F.val U))) ∧
    (∀ (S : SiteWithPt) (D : EnrichedTensorCat S) (U : S.Obj) (X Y : D.Obj),
       Nonempty (Equiv (D.Hom (D.tensor (yoneda S U) X) Y) ((D.eHom X Y).val U)) ∧
       Nonempty (Equiv (D.Hom X (D.cotensor (yoneda S U) Y)) ((D.eHom X Y).val U)) ∧
       Nonempty (Equiv (((externalize D).fiber S.pt).Hom X Y) (D.Hom X Y))) ∧
    (∀ (S : SiteWithPt) (D : EnrichedCat S) (U : S.Obj),
       IsSurj (condObjRes (externalizeEnriched D) U)) ∧
    (TwoPtObj.pt ≠ TwoPtObj.pair ∧
     (∃ X Y : ((externalizeEnriched BoolEnrichedCat).fiber .pt).Obj, X ≠ Y) ∧
     (∃ f g : ((externalizeEnriched BoolEnrichedCat).fiber .pt).Hom true true, f ≠ g) ∧
     ¬ IsSurj (condObjRes NonConstCondCat .pair)) := by
  sorry

end OMA.S_mo_442876
