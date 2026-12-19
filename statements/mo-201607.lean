import Mathlib.Logic.Basic

/-
MathOverflow 201607: A construction with homotopy colimits and homotopy pullbacks for descent.

We formalize from first principles:
1. Homotopical categories (categories with 2-out-of-3 weak equivalences), diagram categories,
   cospan diagrams, and the Gabriel-Zisman homotopy category Ho(M) = M[W^{-1}] via zig-zags.
2. DHKS left and right deformations (Q, q) and (R, r), their induced total left and right
   derived functors, and the universal Kan extension property implying canonical choice-independence.
3. The functorial descent comparison morphism t_{Q, R} : hocolim_I(X(-) x^h_{hocolim X} Ybar) -> Ybar
   in Ho(M) for Rezk's descent property (P1), constructed via a left colim_I-deformation Q and a
   right lim_J-deformation R on cospans.
4. Full independence of the descent map and property (P1) from the choices of deformations Q and R
   (independently and jointly under comparison weak equivalences), plus a concrete non-vacuity
   witness showing that (P1) holds for all small diagrams in the homotopical category of types
   with bijections as weak equivalences.
-/

namespace OMA.S_mo_201607

universe u u₁ u₂

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure Ftr (C : Cat.{u₁}) (D : Cat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

def idFtr (C : Cat.{u}) : Ftr C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def compFtr {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u}}
    (F : Ftr C D) (G : Ftr D E) : Ftr C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

structure NatTrans {C : Cat.{u₁}} {D : Cat.{u₂}} (F G : Ftr C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

def idNat {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Ftr C D) : NatTrans F F where
  app X := D.id (F.obj X)
  naturality f := by rw [D.comp_id, D.id_comp]

def vcomp {C : Cat.{u₁}} {D : Cat.{u₂}} {F G H : Ftr C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app X := D.comp (α.app X) (β.app X)
  naturality f := by
    rw [← D.assoc, α.naturality, D.assoc, β.naturality, ← D.assoc]

def whiskerLeft {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u}}
    (H : Ftr C D) {F G : Ftr D E} (α : NatTrans F G) :
    NatTrans (compFtr H F) (compFtr H G) where
  app X := α.app (H.obj X)
  naturality f := α.naturality (H.map f)

def IsIso (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

def IsNatIso {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Ftr C D}
    (α : NatTrans F G) : Prop :=
  ∀ X : C.Obj, IsIso D (α.app X)

def DiagCat (I : Cat.{0}) (M : Cat.{u}) : Cat.{u} where
  Obj := Ftr I M
  Hom F G := NatTrans F G
  id := idNat
  comp := vcomp
  id_comp α := by
    cases α; simp only [vcomp, idNat]; congr; funext X; exact M.id_comp _
  comp_id α := by
    cases α; simp only [vcomp, idNat]; congr; funext X; exact M.comp_id _
  assoc α β γ := by
    cases α; cases β; cases γ; simp only [vcomp]; congr; funext X; exact M.assoc _ _ _

def constDiag (I : Cat.{0}) {M : Cat.{u}} (Y : M.Obj) : Ftr I M where
  obj _ := Y
  map _ := M.id Y
  map_id _ := rfl
  map_comp _ _ := (M.id_comp (M.id Y)).symm

structure HomotopicalCat extends Cat.{u} where
  W : ∀ {X Y : Obj}, Hom X Y → Prop
  W_id : ∀ X : Obj, W (id X)
  W_comp : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z}, W f → W g → W (comp f g)
  W_left_cancel : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z}, W f → W (comp f g) → W g
  W_right_cancel : ∀ {X Y Z : Obj} {f : Hom X Y} {g : Hom Y Z}, W g → W (comp f g) → W f

def HomotopicalDiagCat (I : Cat.{0}) (M : HomotopicalCat.{u}) : HomotopicalCat.{u} where
  toCat := DiagCat I M.toCat
  W := fun {X Y} (α : NatTrans X Y) => ∀ i : I.Obj, M.W (α.app i)
  W_id := fun (X : Ftr I M.toCat) i => M.W_id (X.obj i)
  W_comp hα hβ i := M.W_comp (hα i) (hβ i)
  W_left_cancel hα hαβ i := M.W_left_cancel (hα i) (hαβ i)
  W_right_cancel hβ hαβ i := M.W_right_cancel (hβ i) (hαβ i)

inductive ZigZag (M : HomotopicalCat.{u}) : M.Obj → M.Obj → Type u
  | nil : ∀ X : M.Obj, ZigZag M X X
  | fwd : ∀ {X Y Z : M.Obj}, M.Hom X Y → ZigZag M Y Z → ZigZag M X Z
  | bwd : ∀ {X Y Z : M.Obj}, (w : M.Hom Y X) → M.W w → ZigZag M Y Z → ZigZag M X Z

def ZigZag.append {M : HomotopicalCat.{u}} {X Y Z : M.Obj} :
    ZigZag M X Y → ZigZag M Y Z → ZigZag M X Z
  | .nil _, q => q
  | .fwd f p, q => .fwd f (p.append q)
  | .bwd w hw p, q => .bwd w hw (p.append q)

inductive HoRel (M : HomotopicalCat.{u}) : ∀ {X Y : M.Obj}, ZigZag M X Y → ZigZag M X Y → Prop
  | id_fwd : ∀ {X Y : M.Obj} (p : ZigZag M X Y), HoRel M (.fwd (M.id X) p) p
  | comp_fwd : ∀ {W X Y Z : M.Obj} (f : M.Hom W X) (g : M.Hom X Y) (p : ZigZag M Y Z),
      HoRel M (.fwd f (.fwd g p)) (.fwd (M.comp f g) p)
  | bwd_fwd : ∀ {X Y Z : M.Obj} (w : M.Hom Y X) (hw : M.W w) (p : ZigZag M X Z),
      HoRel M (.bwd w hw (.fwd w p)) p
  | fwd_bwd : ∀ {X Y Z : M.Obj} (w : M.Hom X Y) (hw : M.W w) (p : ZigZag M X Z),
      HoRel M (.fwd w (.bwd w hw p)) p
  | cong_fwd : ∀ {X Y Z : M.Obj} (f : M.Hom X Y) {p q : ZigZag M Y Z},
      HoRel M p q → HoRel M (.fwd f p) (.fwd f q)
  | cong_bwd : ∀ {X Y Z : M.Obj} (w : M.Hom Y X) (hw : M.W w) {p q : ZigZag M Y Z},
      HoRel M p q → HoRel M (.bwd w hw p) (.bwd w hw q)

def HoHom (M : HomotopicalCat.{u}) (X Y : M.Obj) : Type u :=
  Quot (HoRel M (X := X) (Y := Y))

def hoComp {M : HomotopicalCat.{u}} {X Y Z : M.Obj} :
    HoHom M X Y → HoHom M Y Z → HoHom M X Z :=
  have hRight : ∀ {A B C : M.Obj} (p : ZigZag M A B) {q₁ q₂ : ZigZag M B C},
      HoRel M q₁ q₂ → HoRel M (p.append q₁) (p.append q₂) := by
    intro A B C p q₁ q₂ h
    induction p with
    | nil _ => exact h
    | fwd f _ ih => exact HoRel.cong_fwd f (ih h)
    | bwd w hw _ ih => exact HoRel.cong_bwd w hw (ih h)
  have hLeft : ∀ {A B C : M.Obj} {p₁ p₂ : ZigZag M A B},
      HoRel M p₁ p₂ → ∀ (q : ZigZag M B C), HoRel M (p₁.append q) (p₂.append q) := by
    intro A B C p₁ p₂ h
    induction h with
    | id_fwd p => intro q; exact HoRel.id_fwd (p.append q)
    | comp_fwd f g p => intro q; exact HoRel.comp_fwd f g (p.append q)
    | bwd_fwd w hw p => intro q; exact HoRel.bwd_fwd w hw (p.append q)
    | fwd_bwd w hw p => intro q; exact HoRel.fwd_bwd w hw (p.append q)
    | cong_fwd f _ ih => intro q; exact HoRel.cong_fwd f (ih q)
    | cong_bwd w hw _ ih => intro q; exact HoRel.cong_bwd w hw (ih q)
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (p.append q))
      (fun _ _ h => Quot.sound (hRight p h)))
    (fun _ _ h => by
      funext q
      induction q using Quot.ind with
      | _ q => exact Quot.sound (hLeft h q))

def Ho (M : HomotopicalCat.{u}) : Cat.{u} where
  Obj := M.Obj
  Hom := HoHom M
  id X := Quot.mk _ (.nil X)
  comp := hoComp
  id_comp f := by
    induction f using Quot.ind with
    | _ p => rfl
  comp_id f := by
    induction f using Quot.ind with
    | _ p =>
      have hnil : ∀ {A B : M.Obj} (r : ZigZag M A B), r.append (.nil B) = r := by
        intro A B r
        induction r with
        | nil _ => rfl
        | fwd f _ ih => exact congrArg (ZigZag.fwd f) ih
        | bwd w hw _ ih => exact congrArg (ZigZag.bwd w hw) ih
      exact congrArg (Quot.mk _) (hnil p)
  assoc f g h := by
    induction f using Quot.ind with
    | _ p =>
      induction g using Quot.ind with
      | _ q =>
        induction h using Quot.ind with
        | _ r =>
          have hassoc : ∀ {A B C D : M.Obj} (a : ZigZag M A B) (b : ZigZag M B C)
              (c : ZigZag M C D), (a.append b).append c = a.append (b.append c) := by
            intro A B C D a
            induction a with
            | nil _ => intro _ _; rfl
            | fwd f _ ih => intro b c; exact congrArg (ZigZag.fwd f) (ih b c)
            | bwd w hw _ ih => intro b c; exact congrArg (ZigZag.bwd w hw) (ih b c)
          exact congrArg (Quot.mk _) (hassoc p q r)

def locFtr (M : HomotopicalCat.{u}) : Ftr M.toCat (Ho M) where
  obj X := X
  map f := Quot.mk _ (.fwd f (.nil _))
  map_id X := Quot.sound (HoRel.id_fwd (.nil X))
  map_comp f g := (Quot.sound (HoRel.comp_fwd f g (.nil _))).symm

def hoInv (M : HomotopicalCat.{u}) {X Y : M.Obj} (w : M.Hom X Y) (hw : M.W w) :
    (Ho M).Hom Y X :=
  Quot.mk _ (.bwd w hw (.nil X))

structure LeftDeformation (M : HomotopicalCat.{u₁}) (N : HomotopicalCat.{u₂})
    (F : Ftr M.toCat N.toCat) where
  Q : Ftr M.toCat M.toCat
  q : NatTrans Q (idFtr M.toCat)
  q_weq : ∀ X : M.Obj, M.W (q.app X)
  Sub : M.Obj → Prop
  Q_mem : ∀ X : M.Obj, Sub (Q.obj X)
  F_homotopical_on_Sub : ∀ {X Y : M.Obj} (f : M.Hom X Y),
    Sub X → Sub Y → M.W f → N.W (F.map f)

structure RightDeformation (M : HomotopicalCat.{u₁}) (N : HomotopicalCat.{u₂})
    (G : Ftr M.toCat N.toCat) where
  R : Ftr M.toCat M.toCat
  r : NatTrans (idFtr M.toCat) R
  r_weq : ∀ X : M.Obj, M.W (r.app X)
  Sub : M.Obj → Prop
  R_mem : ∀ X : M.Obj, Sub (R.obj X)
  G_homotopical_on_Sub : ∀ {X Y : M.Obj} (f : M.Hom X Y),
    Sub X → Sub Y → M.W f → N.W (G.map f)

def IsTotalLeftDerived {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (F : Ftr M.toCat N.toCat) (LF : Ftr (Ho M) (Ho N))
    (ε : NatTrans (compFtr (locFtr M) LF) (compFtr F (locFtr N))) : Prop :=
  ∀ (G : Ftr (Ho M) (Ho N))
    (α : NatTrans (compFtr (locFtr M) G) (compFtr F (locFtr N))),
    (∃ β : NatTrans G LF, vcomp (whiskerLeft (locFtr M) β) ε = α) ∧
    (∀ β₁ β₂ : NatTrans G LF,
      vcomp (whiskerLeft (locFtr M) β₁) ε = α →
      vcomp (whiskerLeft (locFtr M) β₂) ε = α →
      β₁ = β₂)

def IsTotalRightDerived {M : HomotopicalCat.{u₁}} {N : HomotopicalCat.{u₂}}
    (G : Ftr M.toCat N.toCat) (RG : Ftr (Ho M) (Ho N))
    (η : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG)) : Prop :=
  ∀ (H : Ftr (Ho M) (Ho N))
    (α : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) H)),
    (∃ β : NatTrans RG H, vcomp η (whiskerLeft (locFtr M) β) = α) ∧
    (∀ β₁ β₂ : NatTrans RG H,
      vcomp η (whiskerLeft (locFtr M) β₁) = α →
      vcomp η (whiskerLeft (locFtr M) β₂) = α →
      β₁ = β₂)

structure HasColimits (M : Cat.{u}) (I : Cat.{0}) where
  colim : Ftr (DiagCat I M) M
  ι : ∀ (X : Ftr I M) (i : I.Obj), M.Hom (X.obj i) (colim.obj X)
  ι_natural : ∀ (X : Ftr I M) {i j : I.Obj} (u : I.Hom i j),
    M.comp (X.map u) (ι X j) = ι X i
  colim_map_ι : ∀ {X Y : Ftr I M} (α : NatTrans X Y) (i : I.Obj),
    M.comp (ι X i) (colim.map α) = M.comp (α.app i) (ι Y i)
  desc : ∀ (X : Ftr I M) (Z : M.Obj)
    (c : ∀ i : I.Obj, M.Hom (X.obj i) Z),
    (∀ {i j : I.Obj} (u : I.Hom i j), M.comp (X.map u) (c j) = c i) →
    M.Hom (colim.obj X) Z
  desc_ι : ∀ (X : Ftr I M) (Z : M.Obj)
    (c : ∀ i : I.Obj, M.Hom (X.obj i) Z)
    (hc : ∀ {i j : I.Obj} (u : I.Hom i j), M.comp (X.map u) (c j) = c i)
    (i : I.Obj),
    M.comp (ι X i) (desc X Z c hc) = c i
  desc_uniq : ∀ (X : Ftr I M) (Z : M.Obj)
    (c : ∀ i : I.Obj, M.Hom (X.obj i) Z)
    (hc : ∀ {i j : I.Obj} (u : I.Hom i j), M.comp (X.map u) (c j) = c i)
    (h : M.Hom (colim.obj X) Z),
    (∀ i : I.Obj, M.comp (ι X i) h = c i) → h = desc X Z c hc

inductive CospanObj : Type
  | left
  | mid
  | right

inductive CospanHom : CospanObj → CospanObj → Type
  | id : ∀ x : CospanObj, CospanHom x x
  | toMidL : CospanHom .left .mid
  | toMidR : CospanHom .right .mid

def cospanComp : ∀ {x y z : CospanObj}, CospanHom x y → CospanHom y z → CospanHom x z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f

def CospanShape : Cat.{0} where
  Obj := CospanObj
  Hom := CospanHom
  id := CospanHom.id
  comp := cospanComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

structure HasPullbacks (M : Cat.{u}) where
  pb : Ftr (DiagCat CospanShape M) M
  fst : ∀ C : Ftr CospanShape M, M.Hom (pb.obj C) (C.obj .left)
  snd : ∀ C : Ftr CospanShape M, M.Hom (pb.obj C) (C.obj .right)
  pb_comm : ∀ C : Ftr CospanShape M,
    M.comp (fst C) (C.map .toMidL) = M.comp (snd C) (C.map .toMidR)
  pb_map_fst : ∀ {C₁ C₂ : Ftr CospanShape M} (α : NatTrans C₁ C₂),
    M.comp (pb.map α) (fst C₂) = M.comp (fst C₁) (α.app .left)
  pb_map_snd : ∀ {C₁ C₂ : Ftr CospanShape M} (α : NatTrans C₁ C₂),
    M.comp (pb.map α) (snd C₂) = M.comp (snd C₁) (α.app .right)
  lift : ∀ (C : Ftr CospanShape M) (Z : M.Obj)
    (a : M.Hom Z (C.obj .left)) (b : M.Hom Z (C.obj .right)),
    M.comp a (C.map .toMidL) = M.comp b (C.map .toMidR) →
    M.Hom Z (pb.obj C)
  lift_fst : ∀ (C : Ftr CospanShape M) (Z : M.Obj)
    (a : M.Hom Z (C.obj .left)) (b : M.Hom Z (C.obj .right))
    (hab : M.comp a (C.map .toMidL) = M.comp b (C.map .toMidR)),
    M.comp (lift C Z a b hab) (fst C) = a
  lift_snd : ∀ (C : Ftr CospanShape M) (Z : M.Obj)
    (a : M.Hom Z (C.obj .left)) (b : M.Hom Z (C.obj .right))
    (hab : M.comp a (C.map .toMidL) = M.comp b (C.map .toMidR)),
    M.comp (lift C Z a b hab) (snd C) = b
  lift_uniq : ∀ (C : Ftr CospanShape M) (Z : M.Obj)
    (a : M.Hom Z (C.obj .left)) (b : M.Hom Z (C.obj .right))
    (hab : M.comp a (C.map .toMidL) = M.comp b (C.map .toMidR))
    (h : M.Hom Z (pb.obj C)),
    M.comp h (fst C) = a → M.comp h (snd C) = b → h = lift C Z a b hab

def mkCospan {M : Cat.{u}} {A B C : M.Obj} (f : M.Hom A B) (g : M.Hom C B) :
    Ftr CospanShape M where
  obj
    | .left => A
    | .mid => B
    | .right => C
  map {x y} u := match x, y, u with
    | _, _, CospanHom.id .left => M.id A
    | _, _, CospanHom.id .mid => M.id B
    | _, _, CospanHom.id .right => M.id C
    | _, _, CospanHom.toMidL => f
    | _, _, CospanHom.toMidR => g
  map_id x := by cases x <;> rfl
  map_comp {x _ _} u v := by
    cases u with
    | id => cases x <;> cases v <;> exact (M.id_comp _).symm
    | toMidL => cases v; exact (M.comp_id _).symm
    | toMidR => cases v; exact (M.comp_id _).symm

def mkCospanHom {M : Cat.{u}} {A₁ B₁ C₁ A₂ B₂ C₂ : M.Obj}
    {f₁ : M.Hom A₁ B₁} {g₁ : M.Hom C₁ B₁}
    {f₂ : M.Hom A₂ B₂} {g₂ : M.Hom C₂ B₂}
    (a : M.Hom A₁ A₂) (b : M.Hom B₁ B₂) (c : M.Hom C₁ C₂)
    (hl : M.comp f₁ b = M.comp a f₂) (hr : M.comp g₁ b = M.comp c g₂) :
    NatTrans (mkCospan f₁ g₁) (mkCospan f₂ g₂) where
  app
    | .left => a
    | .mid => b
    | .right => c
  naturality {x _} u := by
    cases u with
    | id => cases x <;> (dsimp only [mkCospan]; rw [M.id_comp, M.comp_id])
    | toMidL => exact hl
    | toMidR => exact hr

def descentCospanDiagram {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    Ftr I (DiagCat CospanShape M.toCat) where
  obj i := mkCospan (hColim.ι (dQ.Q.obj X) i) f
  map u := mkCospanHom ((dQ.Q.obj X).map u) (M.id _) (M.id _)
    (by rw [M.comp_id]; exact (hColim.ι_natural (dQ.Q.obj X) u).symm)
    (by rw [M.comp_id, M.id_comp])
  map_id i := by
    change mkCospanHom _ _ _ _ _ = idNat _
    simp only [mkCospanHom, idNat]; congr; funext x; cases x
    · exact (dQ.Q.obj X).map_id i
    · rfl
    · rfl
  map_comp u v := by
    change mkCospanHom _ _ _ _ _ = vcomp _ _
    simp only [mkCospanHom, vcomp]; congr; funext x; cases x
    · exact (dQ.Q.obj X).map_comp u v
    · exact (M.id_comp _).symm
    · exact (M.id_comp _).symm

def descentPullbackDiagram {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    Ftr I M.toCat :=
  compFtr (descentCospanDiagram hColim dQ X Ybar f) (compFtr dR.R hPB.pb)

def evalRight (M : Cat.{u}) : Ftr (DiagCat CospanShape M) M where
  obj := fun (C : Ftr CospanShape M) => C.obj .right
  map := fun {C₁ C₂ : Ftr CospanShape M} (α : NatTrans C₁ C₂) => α.app .right
  map_id _ := rfl
  map_comp _ _ := rfl

def descentRightLegDiagram {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    Ftr I M.toCat :=
  compFtr (descentCospanDiagram hColim dQ X Ybar f) (compFtr dR.R (evalRight M.toCat))

def descentProj {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    NatTrans
      (descentPullbackDiagram hColim hPB dQ dR X Ybar f)
      (descentRightLegDiagram hColim hPB dQ dR X Ybar f) where
  app i := hPB.snd (dR.R.obj ((descentCospanDiagram hColim dQ X Ybar f).obj i))
  naturality u := hPB.pb_map_snd (dR.R.map ((descentCospanDiagram hColim dQ X Ybar f).map u))

def descentRightWeq {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    NatTrans
      (constDiag I Ybar)
      (descentRightLegDiagram hColim hPB dQ dR X Ybar f) where
  app i := (dR.r.app ((descentCospanDiagram hColim dQ X Ybar f).obj i)).app .right
  naturality u :=
    congrArg (fun (α : NatTrans _ _) => α.app CospanObj.right)
      (dR.r.naturality ((descentCospanDiagram hColim dQ X Ybar f).map u))

def colimFold {M : Cat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M I) (Ybar : M.Obj) :
    M.Hom (hColim.colim.obj (constDiag I Ybar)) Ybar :=
  hColim.desc (constDiag I Ybar) Ybar (fun _ => M.id Ybar) (fun _ => M.id_comp (M.id Ybar))

def descentMapSplit {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ_in dQ_out : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ_in.Q.obj X))) :
    (Ho M).Hom
      (hColim.colim.obj (dQ_out.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))
      Ybar :=
  let π := descentProj hColim hPB dQ_in dR X Ybar f
  let ρ := descentRightWeq hColim hPB dQ_in dR X Ybar f
  let hρ : (HomotopicalDiagCat I M).W ρ := fun i =>
    dR.r_weq ((descentCospanDiagram hColim dQ_in X Ybar f).obj i) .right
  let hQρ_diag : (HomotopicalDiagCat I M).W (dQ_out.Q.map ρ) := by
    have hnat := dQ_out.q.naturality ρ
    have hrhs : (HomotopicalDiagCat I M).W
        ((HomotopicalDiagCat I M).comp (dQ_out.q.app (constDiag I Ybar)) ρ) :=
      (HomotopicalDiagCat I M).W_comp (dQ_out.q_weq (constDiag I Ybar)) hρ
    change (HomotopicalDiagCat I M).comp (dQ_out.Q.map ρ) (dQ_out.q.app _) =
      (HomotopicalDiagCat I M).comp (dQ_out.q.app (constDiag I Ybar)) ρ at hnat
    rw [← hnat] at hrhs
    exact (HomotopicalDiagCat I M).W_right_cancel (dQ_out.q_weq _) hrhs
  let hQρ : M.W (hColim.colim.map (dQ_out.Q.map ρ)) :=
    dQ_out.F_homotopical_on_Sub (dQ_out.Q.map ρ) (dQ_out.Q_mem _) (dQ_out.Q_mem _) hQρ_diag
  (Ho M).comp
    ((Ho M).comp
      ((locFtr M).map (hColim.colim.map (dQ_out.Q.map π)))
      (hoInv M (hColim.colim.map (dQ_out.Q.map ρ)) hQρ))
    ((locFtr M).map (M.comp (hColim.colim.map (dQ_out.q.app (constDiag I Ybar))) (colimFold hColim Ybar)))

def descentMap {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) :
    (Ho M).Hom
      (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR X Ybar f)))
      Ybar :=
  descentMapSplit hColim hPB dQ dQ dR X Ybar f

def SatisfiesDescentP1At {M : HomotopicalCat.{u}} {I : Cat.{0}}
    (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
    (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
    (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
    (X : Ftr I M.toCat) (Ybar : M.Obj)
    (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))) : Prop :=
  IsIso (Ho M) (descentMap hColim hPB dQ dR X Ybar f)

def SetHomotopicalCat : HomotopicalCat.{1} where
  Obj := Type
  Hom A B := ULift.{1} (A → B)
  id _ := ⟨fun x => x⟩
  comp f g := ⟨fun x => g.down (f.down x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  W := fun {A B} f => ∃ g : B → A, (∀ a, g (f.down a) = a) ∧ (∀ b, f.down (g b) = b)
  W_id _ := ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  W_comp := by
    rintro _ _ _ f g ⟨f', hf'1, hf'2⟩ ⟨g', hg'1, hg'2⟩
    refine ⟨fun c => f' (g' c), fun a => ?_, fun c => ?_⟩
    · dsimp only; rw [hg'1, hf'1]
    · dsimp only; rw [hf'2, hg'2]
  W_left_cancel := by
    rintro _ _ _ f g ⟨f', hf'1, hf'2⟩ ⟨h, hh1, hh2⟩
    refine ⟨fun c => f.down (h c), fun b => ?_, fun c => ?_⟩
    · have h1 := hh1 (f' b)
      dsimp only at h1 ⊢
      rw [hf'2] at h1
      rw [h1, hf'2]
    · exact hh2 c
  W_right_cancel := by
    rintro _ _ _ f g ⟨g', hg'1, hg'2⟩ ⟨h, hh1, hh2⟩
    refine ⟨fun b => h (g.down b), fun a => hh1 a, fun b => ?_⟩
    have h1 := congrArg g' (hh2 (g.down b))
    dsimp at h1
    rw [hg'1, hg'1] at h1
    exact h1

theorem main :
    -- Part 1a: DHKS universal property and canonical choice-independence for left deformations.
    (∀ (M : HomotopicalCat.{u₁}) (N : HomotopicalCat.{u₂})
      (F : Ftr M.toCat N.toCat) (dQ : LeftDeformation M N F),
      ∃ (LF : Ftr (Ho M) (Ho N))
        (ε : NatTrans (compFtr (locFtr M) LF) (compFtr F (locFtr N))),
        IsTotalLeftDerived F LF ε ∧
        (∀ (LF' : Ftr (Ho M) (Ho N))
          (ε' : NatTrans (compFtr (locFtr M) LF') (compFtr F (locFtr N))),
          IsTotalLeftDerived F LF' ε' →
          ∃ (α : NatTrans LF LF'),
            IsNatIso α ∧ vcomp (whiskerLeft (locFtr M) α) ε' = ε ∧
            ∀ (α' : NatTrans LF LF'), vcomp (whiskerLeft (locFtr M) α') ε' = ε → α' = α)) ∧
    -- Part 1b: DHKS universal property and canonical choice-independence for right deformations.
    (∀ (M : HomotopicalCat.{u₁}) (N : HomotopicalCat.{u₂})
      (G : Ftr M.toCat N.toCat) (dR : RightDeformation M N G),
      ∃ (RG : Ftr (Ho M) (Ho N))
        (η : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG)),
        IsTotalRightDerived G RG η ∧
        (∀ (RG' : Ftr (Ho M) (Ho N))
          (η' : NatTrans (compFtr G (locFtr N)) (compFtr (locFtr M) RG')),
          IsTotalRightDerived G RG' η' →
          ∃ (β : NatTrans RG RG'),
            IsNatIso β ∧ vcomp η (whiskerLeft (locFtr M) β) = η' ∧
            ∀ (β' : NatTrans RG RG'), vcomp η (whiskerLeft (locFtr M) β') = η' → β' = β)) ∧
    -- Part 2a: Independence of the descent map and (P1) from the choice of pullback deformation R.
    (∀ (M : HomotopicalCat.{u}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (f : M.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))),
      ∃ (α : (Ho M).Hom
          (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₁ X Ybar f)))
          (hColim.colim.obj (dQ.Q.obj (descentPullbackDiagram hColim hPB dQ dR₂ X Ybar f)))),
        IsIso (Ho M) α ∧
        (Ho M).comp α (descentMap hColim hPB dQ dR₂ X Ybar f) =
          descentMap hColim hPB dQ dR₁ X Ybar f ∧
        (SatisfiesDescentP1At hColim hPB dQ dR₁ X Ybar f ↔
          SatisfiesDescentP1At hColim hPB dQ dR₂ X Ybar f)) ∧
    -- Part 2b: Independence of the descent map from the choice of outer colimit deformation Q_out.
    (∀ (M : HomotopicalCat.{u}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ_in dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (f : M.Hom Ybar (hColim.colim.obj (dQ_in.Q.obj X))),
      ∃ (β : (Ho M).Hom
          (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))
          (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ_in dR X Ybar f)))),
        IsIso (Ho M) β ∧
        (Ho M).comp β (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f) =
          descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f ∧
        (IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₁ dR X Ybar f) ↔
          IsIso (Ho M) (descentMapSplit hColim hPB dQ_in dQ₂ dR X Ybar f))) ∧
    -- Part 3: Joint independence of (P1) under simultaneous change of (Q_1, R_1) and (Q_2, R_2)
    -- along any levelwise weak equivalence u : Q_1 X -> Q_2 X.
    (∀ (M : HomotopicalCat.{u}) (I : Cat.{0})
      (hColim : HasColimits M.toCat I) (hPB : HasPullbacks M.toCat)
      (dQ₁ dQ₂ : LeftDeformation (HomotopicalDiagCat I M) M hColim.colim)
      (dR₁ dR₂ : RightDeformation (HomotopicalDiagCat CospanShape M) M hPB.pb)
      (X : Ftr I M.toCat) (Ybar : M.Obj)
      (u : NatTrans (dQ₁.Q.obj X) (dQ₂.Q.obj X)),
      (HomotopicalDiagCat I M).W u →
      IsIso (Ho M) ((locFtr M).map (hColim.colim.map u)) ∧
      (M.W (hColim.colim.map u) →
        ∀ (f₁ : M.Hom Ybar (hColim.colim.obj (dQ₁.Q.obj X))),
          let f₂ : M.Hom Ybar (hColim.colim.obj (dQ₂.Q.obj X)) := M.comp f₁ (hColim.colim.map u)
          ∃ (Θ : (Ho M).Hom
              (hColim.colim.obj (dQ₁.Q.obj (descentPullbackDiagram hColim hPB dQ₁ dR₁ X Ybar f₁)))
              (hColim.colim.obj (dQ₂.Q.obj (descentPullbackDiagram hColim hPB dQ₂ dR₂ X Ybar f₂)))),
            IsIso (Ho M) Θ ∧
            (Ho M).comp Θ (descentMap hColim hPB dQ₂ dR₂ X Ybar f₂) =
              descentMap hColim hPB dQ₁ dR₁ X Ybar f₁ ∧
            (SatisfiesDescentP1At hColim hPB dQ₁ dR₁ X Ybar f₁ ↔
              SatisfiesDescentP1At hColim hPB dQ₂ dR₂ X Ybar f₂))) ∧
    -- Part 4: Non-vacuity witness: in SetHomotopicalCat, every small index category I admits
    -- colimits, pullbacks, and deformations satisfying Rezk's descent property (P1).
    (∀ I : Cat.{0},
      ∃ (hColim : HasColimits SetHomotopicalCat.toCat I)
        (hPB : HasPullbacks SetHomotopicalCat.toCat)
        (dQ : LeftDeformation (HomotopicalDiagCat I SetHomotopicalCat) SetHomotopicalCat hColim.colim)
        (dR : RightDeformation (HomotopicalDiagCat CospanShape SetHomotopicalCat) SetHomotopicalCat hPB.pb),
        ∀ (X : Ftr I SetHomotopicalCat.toCat) (Ybar : SetHomotopicalCat.Obj)
          (f : SetHomotopicalCat.Hom Ybar (hColim.colim.obj (dQ.Q.obj X))),
          SatisfiesDescentP1At hColim hPB dQ dR X Ybar f) := by
  sorry

end OMA.S_mo_201607
