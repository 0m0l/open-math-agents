import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_285730

/-- A small category with objects and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Canonical isomorphism induced by an equality of objects. -/
def eqToHom {C : SmallCat} {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

/-- An isomorphism in a small category `C`. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors (`F` followed by `G`). -/
def functorComp {C D E : SmallCat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- Product of two small categories `C × D`. -/
def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom p q := C.Hom p.1 q.1 × D.Hom p.2 q.2
  id p := (C.id p.1, D.id p.2)
  comp f g := (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc f g h := Prod.ext (C.comp_assoc f.1 g.1 h.1) (D.comp_assoc f.2 g.2 h.2)

/-- A strict monoidal structure `(⊗, I)` on a small category `S`. -/
structure StrictMonOn (S : SmallCat) where
  tensorObj : S.Obj → S.Obj → S.Obj
  tensorHom : ∀ {X1 Y1 X2 Y2 : S.Obj}, S.Hom X1 Y1 → S.Hom X2 Y2 →
    S.Hom (tensorObj X1 X2) (tensorObj Y1 Y2)
  unit : S.Obj
  tensor_id : ∀ X Y : S.Obj, tensorHom (S.id X) (S.id Y) = S.id (tensorObj X Y)
  tensor_comp : ∀ {X1 Y1 Z1 X2 Y2 Z2 : S.Obj}
    (f1 : S.Hom X1 Y1) (g1 : S.Hom Y1 Z1) (f2 : S.Hom X2 Y2) (g2 : S.Hom Y2 Z2),
    tensorHom (S.comp f1 g1) (S.comp f2 g2) = S.comp (tensorHom f1 f2) (tensorHom g1 g2)
  tensor_assoc : ∀ X Y Z : S.Obj, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  unit_left : ∀ X : S.Obj, tensorObj unit X = X
  unit_right : ∀ X : S.Obj, tensorObj X unit = X
  tensorHom_assoc : ∀ {X1 Y1 X2 Y2 X3 Y3 : S.Obj}
    (f1 : S.Hom X1 Y1) (f2 : S.Hom X2 Y2) (f3 : S.Hom X3 Y3),
    S.comp (tensorHom (tensorHom f1 f2) f3) (eqToHom (tensor_assoc Y1 Y2 Y3)) =
      S.comp (eqToHom (tensor_assoc X1 X2 X3)) (tensorHom f1 (tensorHom f2 f3))
  tensorHom_unit_left : ∀ {X Y : S.Obj} (f : S.Hom X Y),
    S.comp (tensorHom (S.id unit) f) (eqToHom (unit_left Y)) =
      S.comp (eqToHom (unit_left X)) f
  tensorHom_unit_right : ∀ {X Y : S.Obj} (f : S.Hom X Y),
    S.comp (tensorHom f (S.id unit)) (eqToHom (unit_right Y)) =
      S.comp (eqToHom (unit_right X)) f

/-- A strict `(C, C)`-bimodule structure on a small category `MS` over `(CS, C)`. -/
structure BimodOn {CS : SmallCat} (C : StrictMonOn CS) (MS : SmallCat) where
  actL : CS.Obj → MS.Obj → MS.Obj
  actR : MS.Obj → CS.Obj → MS.Obj
  actLHom : ∀ {A B : CS.Obj} {M N : MS.Obj},
    CS.Hom A B → MS.Hom M N → MS.Hom (actL A M) (actL B N)
  actRHom : ∀ {M N : MS.Obj} {A B : CS.Obj},
    MS.Hom M N → CS.Hom A B → MS.Hom (actR M A) (actR N B)
  actL_id : ∀ (A : CS.Obj) (M : MS.Obj), actLHom (CS.id A) (MS.id M) = MS.id (actL A M)
  actR_id : ∀ (M : MS.Obj) (A : CS.Obj), actRHom (MS.id M) (CS.id A) = MS.id (actR M A)
  actL_comp : ∀ {A1 A2 A3 : CS.Obj} {M1 M2 M3 : MS.Obj}
    (f1 : CS.Hom A1 A2) (f2 : CS.Hom A2 A3) (g1 : MS.Hom M1 M2) (g2 : MS.Hom M2 M3),
    actLHom (CS.comp f1 f2) (MS.comp g1 g2) = MS.comp (actLHom f1 g1) (actLHom f2 g2)
  actR_comp : ∀ {M1 M2 M3 : MS.Obj} {A1 A2 A3 : CS.Obj}
    (g1 : MS.Hom M1 M2) (g2 : MS.Hom M2 M3) (f1 : CS.Hom A1 A2) (f2 : CS.Hom A2 A3),
    actRHom (MS.comp g1 g2) (CS.comp f1 f2) = MS.comp (actRHom g1 f1) (actRHom g2 f2)
  actL_unit : ∀ M : MS.Obj, actL C.unit M = M
  actR_unit : ∀ M : MS.Obj, actR M C.unit = M
  actL_assoc : ∀ (A B : CS.Obj) (M : MS.Obj), actL (C.tensorObj A B) M = actL A (actL B M)
  actR_assoc : ∀ (M : MS.Obj) (A B : CS.Obj), actR M (C.tensorObj A B) = actR (actR M A) B
  act_mid : ∀ (A : CS.Obj) (M : MS.Obj) (B : CS.Obj), actR (actL A M) B = actL A (actR M B)
  actLHom_unit : ∀ {M N : MS.Obj} (g : MS.Hom M N),
    MS.comp (actLHom (CS.id C.unit) g) (eqToHom (actL_unit N)) =
      MS.comp (eqToHom (actL_unit M)) g
  actRHom_unit : ∀ {M N : MS.Obj} (g : MS.Hom M N),
    MS.comp (actRHom g (CS.id C.unit)) (eqToHom (actR_unit N)) =
      MS.comp (eqToHom (actR_unit M)) g
  actLHom_assoc : ∀ {A1 A2 B1 B2 : CS.Obj} {M N : MS.Obj}
    (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) (g : MS.Hom M N),
    MS.comp (actLHom (C.tensorHom f1 f2) g) (eqToHom (actL_assoc A2 B2 N)) =
      MS.comp (eqToHom (actL_assoc A1 B1 M)) (actLHom f1 (actLHom f2 g))
  actRHom_assoc : ∀ {M N : MS.Obj} {A1 A2 B1 B2 : CS.Obj}
    (g : MS.Hom M N) (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2),
    MS.comp (actRHom g (C.tensorHom f1 f2)) (eqToHom (actR_assoc N A2 B2)) =
      MS.comp (eqToHom (actR_assoc M A1 B1)) (actRHom (actRHom g f1) f2)
  act_mid_hom : ∀ {A1 A2 B1 B2 : CS.Obj} {M N : MS.Obj}
    (f1 : CS.Hom A1 A2) (g : MS.Hom M N) (f2 : CS.Hom B1 B2),
    MS.comp (actRHom (actLHom f1 g) f2) (eqToHom (act_mid A2 N B2)) =
      MS.comp (eqToHom (act_mid A1 M B1)) (actLHom f1 (actRHom g f2))

/-- Regular `(C, C)`-bimodule structure on `CS` itself. -/
def regBimod {CS : SmallCat} (C : StrictMonOn CS) : BimodOn C CS where
  actL := C.tensorObj
  actR := C.tensorObj
  actLHom := C.tensorHom
  actRHom := C.tensorHom
  actL_id := C.tensor_id
  actR_id := C.tensor_id
  actL_comp := C.tensor_comp
  actR_comp := C.tensor_comp
  actL_unit := C.unit_left
  actR_unit := C.unit_right
  actL_assoc := C.tensor_assoc
  actR_assoc M A B := (C.tensor_assoc M A B).symm
  act_mid := C.tensor_assoc
  actLHom_unit := C.tensorHom_unit_left
  actRHom_unit := C.tensorHom_unit_right
  actLHom_assoc := C.tensorHom_assoc
  actRHom_assoc {M N A1 A2 B1 B2} g f1 f2 := by
    have h := C.tensorHom_assoc g f1 f2
    have hinv : ∀ {X Y : CS.Obj} (p : X = Y), CS.comp (eqToHom p) (eqToHom p.symm) = CS.id X := by
      intro X Y p
      subst p
      exact CS.id_comp _
    have hinv1 := hinv (C.tensor_assoc M A1 B1).symm
    have hinv2 := hinv (C.tensor_assoc N A2 B2)
    calc
      CS.comp (C.tensorHom g (C.tensorHom f1 f2)) (eqToHom (C.tensor_assoc N A2 B2).symm)
          = CS.comp (CS.comp (eqToHom (C.tensor_assoc M A1 B1).symm) (eqToHom (C.tensor_assoc M A1 B1)))
              (CS.comp (C.tensorHom g (C.tensorHom f1 f2)) (eqToHom (C.tensor_assoc N A2 B2).symm)) := by
            rw [hinv1, CS.id_comp]
      _ = CS.comp (eqToHom (C.tensor_assoc M A1 B1).symm)
            (CS.comp (CS.comp (eqToHom (C.tensor_assoc M A1 B1)) (C.tensorHom g (C.tensorHom f1 f2)))
              (eqToHom (C.tensor_assoc N A2 B2).symm)) := by
            rw [CS.comp_assoc, CS.comp_assoc]
      _ = CS.comp (eqToHom (C.tensor_assoc M A1 B1).symm)
            (CS.comp (CS.comp (C.tensorHom (C.tensorHom g f1) f2) (eqToHom (C.tensor_assoc N A2 B2)))
              (eqToHom (C.tensor_assoc N A2 B2).symm)) := by
            rw [← h]
      _ = CS.comp (eqToHom (C.tensor_assoc M A1 B1).symm) (C.tensorHom (C.tensorHom g f1) f2) := by
            rw [CS.comp_assoc, hinv2, CS.comp_id]
  act_mid_hom := C.tensorHom_assoc

/-- A relative half-braiding on an object `m ∈ MS` is a natural isomorphism
    `γ_A : A ▷ m → m ◁ A` satisfying the unit and hexagon equations. -/
structure RelHalfBraiding {CS MS : SmallCat} {C : StrictMonOn CS}
    (M : BimodOn C MS) (m : MS.Obj) where
  iso : ∀ A : CS.Obj, CatIso MS (M.actL A m) (M.actR m A)
  naturality : ∀ {A B : CS.Obj} (f : CS.Hom A B),
    MS.comp (M.actLHom f (MS.id m)) (iso B).hom =
      MS.comp (iso A).hom (M.actRHom (MS.id m) f)
  unit_eq :
    MS.comp (iso C.unit).hom (eqToHom (M.actR_unit m)) = eqToHom (M.actL_unit m)
  hexagon : ∀ (A B : CS.Obj),
    MS.comp (iso (C.tensorObj A B)).hom (eqToHom (M.actR_assoc m A B)) =
      MS.comp (eqToHom (M.actL_assoc A B m))
        (MS.comp (M.actLHom (CS.id A) (iso B).hom)
          (MS.comp (eqToHom (M.act_mid A m B).symm)
            (M.actRHom (iso A).hom (CS.id B))))

/-- Objects of the relative Drinfeld center `Z_C(M)`. -/
structure RelCenterObj {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS) where
  obj : MS.Obj
  braid : RelHalfBraiding M obj

/-- Morphisms in the relative Drinfeld center `Z_C(M)`. -/
structure RelCenterHom {CS MS : SmallCat} {C : StrictMonOn CS} {M : BimodOn C MS}
    (X Y : RelCenterObj M) where
  mor : MS.Hom X.obj Y.obj
  comm : ∀ A : CS.Obj,
    MS.comp (M.actLHom (CS.id A) mor) (Y.braid.iso A).hom =
      MS.comp (X.braid.iso A).hom (M.actRHom mor (CS.id A))

/-- The relative Drinfeld center category `Z_C(M)`. -/
def relCenterCat {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS) : SmallCat where
  Obj := RelCenterObj M
  Hom := RelCenterHom
  id X :=
    { mor := MS.id X.obj
      comm := fun A => by
        rw [M.actL_id, M.actR_id, MS.id_comp, MS.comp_id] }
  comp f g :=
    { mor := MS.comp f.mor g.mor
      comm := fun A => by
        have hL : M.actLHom (CS.id A) (MS.comp f.mor g.mor) =
            MS.comp (M.actLHom (CS.id A) f.mor) (M.actLHom (CS.id A) g.mor) := by
          rw [← M.actL_comp, CS.id_comp]
        have hR : M.actRHom (MS.comp f.mor g.mor) (CS.id A) =
            MS.comp (M.actRHom f.mor (CS.id A)) (M.actRHom g.mor (CS.id A)) := by
          rw [← M.actR_comp, CS.id_comp]
        rw [hL, hR, MS.comp_assoc, g.comm A, ← MS.comp_assoc, f.comm A, MS.comp_assoc] }
  id_comp f := by
    cases f with
    | mk fm fc =>
      dsimp only
      have h : MS.comp (MS.id _) fm = fm := MS.id_comp fm
      congr 1
  comp_id f := by
    cases f with
    | mk fm fc =>
      dsimp only
      have h : MS.comp fm (MS.id _) = fm := MS.comp_id fm
      congr 1
  comp_assoc f g h := by
    cases f with
    | mk fm _ =>
      cases g with
      | mk gm _ =>
        cases h with
        | mk hm _ =>
          dsimp only
          congr 1
          exact MS.comp_assoc fm gm hm

/-- A `C`-balanced `(C, C)`-bimodule functor `F : M1 × M2 → N` equipped with
    a balancing natural isomorphism `β_{m1, A, m2} : F(m1 ◁ A, m2) ≅ F(m1, A ▷ m2)`. -/
structure BalancedBimodFunctor {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    (M1 : BimodOn C M1S) (M2 : BimodOn C M2S) (N : BimodOn C NS) where
  functor : Functor (prodCat M1S M2S) NS
  bal : ∀ (m1 : M1S.Obj) (A : CS.Obj) (m2 : M2S.Obj),
    CatIso NS (functor.obj (M1.actR m1 A, m2)) (functor.obj (m1, M2.actL A m2))
  bal_nat : ∀ {m1 m1' : M1S.Obj} {A B : CS.Obj} {m2 m2' : M2S.Obj}
    (f1 : M1S.Hom m1 m1') (g : CS.Hom A B) (f2 : M2S.Hom m2 m2'),
    NS.comp (functor.map (M1.actRHom f1 g, f2)) (bal m1' B m2').hom =
      NS.comp (bal m1 A m2).hom (functor.map (f1, M2.actLHom g f2))
  bal_unit : ∀ (m1 : M1S.Obj) (m2 : M2S.Obj),
    NS.comp (bal m1 C.unit m2).hom
      (eqToHom (congrArg (fun y => functor.obj (m1, y)) (M2.actL_unit m2))) =
      eqToHom (congrArg (fun x => functor.obj (x, m2)) (M1.actR_unit m1))
  bal_pentagon : ∀ (m1 : M1S.Obj) (A B : CS.Obj) (m2 : M2S.Obj),
    NS.comp (bal m1 (C.tensorObj A B) m2).hom
      (eqToHom (congrArg (fun y => functor.obj (m1, y)) (M2.actL_assoc A B m2))) =
      NS.comp (eqToHom (congrArg (fun x => functor.obj (x, m2)) (M1.actR_assoc m1 A B)))
        (NS.comp (bal (M1.actR m1 A) B m2).hom (bal m1 A (M2.actL B m2)).hom)
  actL_obj : ∀ (A : CS.Obj) (m1 : M1S.Obj) (m2 : M2S.Obj),
    N.actL A (functor.obj (m1, m2)) = functor.obj (M1.actL A m1, m2)
  actR_obj : ∀ (m1 : M1S.Obj) (m2 : M2S.Obj) (A : CS.Obj),
    N.actR (functor.obj (m1, m2)) A = functor.obj (m1, M2.actR m2 A)
  actL_hom : ∀ {A B : CS.Obj} {m1 m1' : M1S.Obj} {m2 m2' : M2S.Obj}
    (g : CS.Hom A B) (f1 : M1S.Hom m1 m1') (f2 : M2S.Hom m2 m2'),
    NS.comp (N.actLHom g (functor.map (f1, f2))) (eqToHom (actL_obj B m1' m2')) =
      NS.comp (eqToHom (actL_obj A m1 m2)) (functor.map (M1.actLHom g f1, f2))
  actR_hom : ∀ {m1 m1' : M1S.Obj} {m2 m2' : M2S.Obj} {A B : CS.Obj}
    (f1 : M1S.Hom m1 m1') (f2 : M2S.Hom m2 m2') (g : CS.Hom A B),
    NS.comp (N.actRHom (functor.map (f1, f2)) g) (eqToHom (actR_obj m1' m2' B)) =
      NS.comp (eqToHom (actR_obj m1 m2 A)) (functor.map (f1, M2.actRHom f2 g))
  bal_actL : ∀ (A : CS.Obj) (m1 : M1S.Obj) (B : CS.Obj) (m2 : M2S.Obj),
    NS.comp (N.actLHom (CS.id A) (bal m1 B m2).hom)
      (eqToHom (actL_obj A m1 (M2.actL B m2))) =
      NS.comp (eqToHom (actL_obj A (M1.actR m1 B) m2))
        (NS.comp (eqToHom (congrArg (fun x => functor.obj (x, m2)) (M1.act_mid A m1 B)).symm)
          (bal (M1.actL A m1) B m2).hom)
  bal_actR : ∀ (m1 : M1S.Obj) (A : CS.Obj) (m2 : M2S.Obj) (B : CS.Obj),
    NS.comp (N.actRHom (bal m1 A m2).hom (CS.id B))
      (eqToHom (actR_obj m1 (M2.actL A m2) B)) =
      NS.comp (eqToHom (actR_obj (M1.actR m1 A) m2 B))
        (NS.comp (bal m1 A (M2.actR m2 B)).hom
          (eqToHom (congrArg (fun y => functor.obj (m1, y)) (M2.act_mid A m2 B)).symm))

/-- Standard categorical universal property of a relative Deligne tensor product
    `B : M1 × M2 → D` over `C`: every `C`-balanced bimodule functor `F : M1 × M2 → N`
    factors uniquely through `B` via a functor `D → N`. -/
def IsRelDeligneProd {CS M1S M2S DS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {D : BimodOn C DS}
    (B : BalancedBimodFunctor M1 M2 D) : Prop :=
  ∀ (NS : SmallCat) (N : BimodOn C NS) (F : BalancedBimodFunctor M1 M2 N),
    ∃ G : Functor DS NS,
      functorComp B.functor G = F.functor ∧
      ∀ G' : Functor DS NS,
        functorComp B.functor G' = F.functor → G' = G

/-- The symmetric group `S3` of order 6 (smallest non-abelian group). -/
inductive S3 where
  | e
  | r
  | r2
  | s
  | sr
  | sr2
deriving DecidableEq

/-- Group multiplication on `S3` with presentation `r^3 = s^2 = e`, `r * s = s * r^2`. -/
def S3.mul : S3 → S3 → S3
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr2
  | .r, .sr => .s
  | .r, .sr2 => .sr
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr
  | .r2, .sr => .sr2
  | .r2, .sr2 => .s
  | .s, .r => .sr
  | .s, .r2 => .sr2
  | .s, .s => .e
  | .s, .sr => .r
  | .s, .sr2 => .r2
  | .sr, .r => .sr2
  | .sr, .r2 => .s
  | .sr, .s => .r2
  | .sr, .sr => .e
  | .sr, .sr2 => .r
  | .sr2, .r => .s
  | .sr2, .r2 => .sr
  | .sr2, .s => .r
  | .sr2, .sr => .r2
  | .sr2, .sr2 => .e

/-- Discrete category on `S3`. -/
def discS3Cat : SmallCat where
  Obj := S3
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Strict monoidal structure on `Disc(S3)`. -/
def discS3 : StrictMonOn discS3Cat where
  tensorObj := S3.mul
  tensorHom f g := ⟨congrArg₂ S3.mul f.down g.down⟩
  unit := .e
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  tensor_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  unit_left x := by cases x <;> rfl
  unit_right x := by cases x <;> rfl
  tensorHom_assoc _ _ _ := rfl
  tensorHom_unit_left _ := rfl
  tensorHom_unit_right _ := rfl

/-- Discrete category on `Z/2Z` (`Bool`). -/
def discZ2Cat : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Strict monoidal structure on `Disc(Z/2Z)` with `xor`. -/
def discZ2 : StrictMonOn discZ2Cat where
  tensorObj := Bool.xor
  tensorHom f g := ⟨congrArg₂ Bool.xor f.down g.down⟩
  unit := false
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  tensor_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  unit_left x := by cases x <;> rfl
  unit_right x := by cases x <;> rfl
  tensorHom_assoc _ _ _ := rfl
  tensorHom_unit_left _ := rfl
  tensorHom_unit_right _ := rfl

/-- Regular multiplication balanced functor `S3 × S3 → S3` on `regBimod discS3`. -/
def s3MulBalanced : BalancedBimodFunctor (regBimod discS3) (regBimod discS3) (regBimod discS3) where
  functor :=
    { obj := fun p => S3.mul p.1 p.2
      map := fun f => ⟨congrArg₂ S3.mul f.1.down f.2.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  bal m1 A m2 :=
    { hom := ⟨discS3.tensor_assoc m1 A m2⟩
      inv := ⟨(discS3.tensor_assoc m1 A m2).symm⟩
      hom_inv := rfl
      inv_hom := rfl }
  bal_nat _ _ _ := rfl
  bal_unit _ _ := rfl
  bal_pentagon _ _ _ _ := rfl
  actL_obj A m1 m2 := (discS3.tensor_assoc A m1 m2).symm
  actR_obj m1 m2 A := discS3.tensor_assoc m1 m2 A
  actL_hom _ _ _ := rfl
  actR_hom _ _ _ := rfl
  bal_actL _ _ _ _ := rfl
  bal_actR _ _ _ _ := rfl

/-- Predicate: `F : M1 × M2 → N` admits a `C`-balancing isomorphism `F(m1 ◁ A, m2) ≅ F(m1, A ▷ m2)`. -/
def HasBalancingIso {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    (M1 : BimodOn C M1S) (M2 : BimodOn C M2S)
    (F : Functor (prodCat M1S M2S) NS) : Prop :=
  ∀ (m1 : M1S.Obj) (A : CS.Obj) (m2 : M2S.Obj),
    Nonempty (CatIso NS (F.obj (M1.actR m1 A, m2)) (F.obj (m1, M2.actL A m2)))

/-- Reversed multiplication functor `(x, y) ↦ y * x` on `discS3Cat`. -/
def s3RevMulFunctor : Functor (prodCat discS3Cat discS3Cat) discS3Cat where
  obj p := S3.mul p.2 p.1
  map f := ⟨congrArg₂ S3.mul f.2.down f.1.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/--
Main theorem for `mo-285730` (*How does the relative Drinfeld center interact with the relative Deligne tensor product?*):
1. **Drinfeld center & relative center bimodule structure**: For every strict monoidal category
   `(CS, C)`, `relCenterCat (regBimod C)` carries a strict monoidal structure `ZC` whose tensor
   on underlying objects/morphisms is `C.tensorObj` / `C.tensorHom` and unit is `C.unit`; and
   for every `(C, C)`-bimodule `(MS, M)`, `relCenterCat M` carries a `(ZC, ZC)`-bimodule structure
   `ZM` whose left/right actions on underlying objects are `M.actL` / `M.actR`.
2. **Canonical lift of `C`-balanced functors to `Z(C)`-balanced functors**:
   For every `C`-balanced `(C, C)`-bimodule functor `(F, β) : M1 × M2 → N`, there is a `ZC`-balanced
   `(ZC, ZC)`-bimodule functor `FZ : Z_C(M1) × Z_C(M2) → Z_C(N)` whose underlying object map is
   `(x1, x2) ↦ F(x1.obj, x2.obj)`, whose underlying morphism map is `(f1, f2) ↦ F(f1.mor, f2.mor)`,
   and whose balancing isomorphism has underlying morphism `β_{x1.obj, X.obj, x2.obj}`.
3. **Universal-property factorization through relative Deligne tensor products**:
   For any relative Deligne tensor product `BZ : Z_C(M1) × Z_C(M2) → D` over `ZC`
   (`IsRelDeligneProd BZ`), `FZ` factors uniquely through `BZ` via a functor `D → Z_C(N)`.
4. **Non-degenerate positive & negative witnesses on `Disc(S3)` and `Disc(Z/2Z)`**:
   - On `Disc(S3)`: `e` admits a relative half-braiding and `s3MulBalanced` is a valid balanced
     bimodule functor, while `s` admits NO relative half-braiding and `s3RevMulFunctor` admits NO
     balancing isomorphism (`¬ HasBalancingIso (regBimod discS3) (regBimod discS3) s3RevMulFunctor`).
   - On `Disc(Z/2Z)`: BOTH `false` and `true` admit relative half-braidings (`false ≠ true`).
-/
theorem main :
    (∀ (CS : SmallCat) (C : StrictMonOn CS),
      ∃ (ZC : StrictMonOn (relCenterCat (regBimod C)))
        (mkZM : ∀ {MS : SmallCat} (M : BimodOn C MS), BimodOn ZC (relCenterCat M)),
        (ZC.unit.obj = C.unit ∧
         (∀ X Y, (ZC.tensorObj X Y).obj = C.tensorObj X.obj Y.obj) ∧
         (∀ {X1 Y1 X2 Y2} (f : (relCenterCat (regBimod C)).Hom X1 Y1)
            (g : (relCenterCat (regBimod C)).Hom X2 Y2),
            HEq (ZC.tensorHom f g).mor (C.tensorHom f.mor g.mor))) ∧
        (∀ {MS : SmallCat} (M : BimodOn C MS) (X : RelCenterObj (regBimod C)) (m : RelCenterObj M),
          ((mkZM M).actL X m).obj = M.actL X.obj m.obj ∧
          ((mkZM M).actR m X).obj = M.actR m.obj X.obj) ∧
        (∀ {M1S M2S NS : SmallCat} (M1 : BimodOn C M1S) (M2 : BimodOn C M2S) (N : BimodOn C NS)
           (F : BalancedBimodFunctor M1 M2 N),
          ∃ FZ : BalancedBimodFunctor (mkZM M1) (mkZM M2) (mkZM N),
            (∀ x1 x2, (FZ.functor.obj (x1, x2)).obj = F.functor.obj (x1.obj, x2.obj)) ∧
            (∀ {x1 y1 x2 y2} (f1 : (relCenterCat M1).Hom x1 y1) (f2 : (relCenterCat M2).Hom x2 y2),
              HEq (FZ.functor.map ((f1, f2) : (prodCat (relCenterCat M1) (relCenterCat M2)).Hom (x1, x2) (y1, y2))).mor (F.functor.map ((f1.mor, f2.mor) : (prodCat M1S M2S).Hom (x1.obj, x2.obj) (y1.obj, y2.obj)))) ∧
            (∀ x1 X x2, HEq (FZ.bal x1 X x2).hom.mor (F.bal x1.obj X.obj x2.obj).hom) ∧
            (∀ {DS : SmallCat} (D : BimodOn ZC DS)
               (BZ : BalancedBimodFunctor (mkZM M1) (mkZM M2) D),
              IsRelDeligneProd BZ →
              ∃ G : Functor DS (relCenterCat N),
                functorComp BZ.functor G = FZ.functor ∧
                ∀ G' : Functor DS (relCenterCat N),
                  functorComp BZ.functor G' = FZ.functor → G' = G))) ∧
    ((∃ _ : RelHalfBraiding (regBimod discS3) S3.e, True) ∧
      (¬ ∃ _ : RelHalfBraiding (regBimod discS3) S3.s, True) ∧
      ¬ HasBalancingIso (regBimod discS3) (regBimod discS3) s3RevMulFunctor ∧
      (∃ _ : RelHalfBraiding (regBimod discZ2) false, True) ∧
      (∃ _ : RelHalfBraiding (regBimod discZ2) true, True)) := by
  sorry

end OMA.S_mo_285730
