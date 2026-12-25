import OMAStatements.S_mo_483338
import Mathlib.Tactic.Choose

open OMA.S_mo_483338

namespace OMA.P_mo_483338

/-! Part 1 -/

def toTwo {Ob : Type} (E : CatEnrichedOn Ob) : TwoCatOn Ob where
  Hom1 X Y := (E.HomCat X Y).Obj
  Hom2 := fun {X Y} f g => (E.HomCat X Y).Hom f g
  id1 := E.idObj
  comp1 := E.compObj
  id1_comp1 := E.idObj_compObj
  comp1_id1 := E.compObj_idObj
  assoc1 := E.assocObj
  id2 := fun {X Y} f => (E.HomCat X Y).id f
  vcomp := fun {X Y} => (E.HomCat X Y).comp
  id2_vcomp := fun {X Y} => (E.HomCat X Y).id_comp
  vcomp_id2 := fun {X Y} => (E.HomCat X Y).comp_id
  vassoc := fun {X Y} => (E.HomCat X Y).assoc
  hcomp := E.compMap
  hcomp_id2 := E.compMap_id
  interchange := E.compMap_comp
  id1_hcomp := E.idObj_compMap
  hcomp_id1 := E.compMap_idObj
  hassoc := E.assocMap

def fromTwo {Ob : Type} (T : TwoCatOn Ob) : CatEnrichedOn Ob where
  HomCat X Y :=
    { Obj := T.Hom1 X Y, Hom := T.Hom2, id := T.id2, comp := T.vcomp,
      id_comp := T.id2_vcomp, comp_id := T.vcomp_id2, assoc := T.vassoc }
  idObj := T.id1
  compObj := T.comp1
  compMap := T.hcomp
  compMap_id := T.hcomp_id2
  compMap_comp := T.interchange
  idObj_compObj := T.id1_comp1
  compObj_idObj := T.comp1_id1
  assocObj := T.assoc1
  idObj_compMap := T.id1_hcomp
  compMap_idObj := T.hcomp_id1
  assocMap := T.hassoc

/-! Part 2 -/

def SqG : TwoCat where
  Obj := Unit
  Hom1 _ _ := Bool
  Hom2 _ _ := Unit
  id1 _ := false
  comp1 a b := Bool.xor a b
  id1_comp1 f := by cases f <;> rfl
  comp1_id1 f := by cases f <;> rfl
  assoc1 h g f := by cases h <;> cases g <;> cases f <;> rfl
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

def SqC : TwoCat where
  Obj := Unit
  Hom1 _ _ := Unit
  Hom2 _ _ := Unit
  id1 _ := ()
  comp1 _ _ := ()
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  assoc1 _ _ _ := rfl
  id2 _ := ()
  vcomp _ _ := ()
  id2_vcomp _ := rfl
  vcomp_id2 _ := rfl
  vassoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id2 _ _ := rfl
  interchange _ _ _ _ := rfl
  id1_hcomp _ := HEq.rfl
  hcomp_id1 _ := HEq.rfl
  hassoc _ _ _ := HEq.rfl

def qF : Strict2Functor SqG SqC where
  obj _ := ()
  map1 _ := ()
  map2 _ := ()
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_hcomp _ _ := HEq.rfl

theorem part2 : ∃ (SqGray SqCart : TwoCat) (q : Strict2Functor SqGray SqCart),
      (∃ g : SqCart.Obj → SqGray.Obj,
        (∀ X, g (q.obj X) = X) ∧ (∀ Y, q.obj (g Y) = Y)) ∧
      (∀ (X Y : SqGray.Obj) (f : SqCart.Hom1 (q.obj X) (q.obj Y)),
        ∃ f' : SqGray.Hom1 X Y, q.map1 f' = f) ∧
      IsLocalEquiv SqGray SqCart q ∧
      ¬ IsStrict2Iso SqGray SqCart q := by
  refine ⟨SqG, SqC, qF, ⟨fun _ => (), fun _ => rfl, fun _ => rfl⟩,
    fun _ _ _ => ⟨false, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro X Y g
    exact ⟨false, (), (), rfl, rfl⟩
  · intro X Y f₁ f₂ β
    exact ⟨(), rfl, fun _ _ => rfl⟩
  · intro h
    exact Bool.noConfusion (h.2.1 () () true false rfl : true = false)

/-! Part 3 -/

section P3
variable {V W : StrictMonCat} (F : LaxMonFunctor V W)

theorem key3 {P P' E : V.C.Obj} {Q Q' : W.C.Obj} (hP : P = P') (hQ : Q = Q')
    (a : V.C.Hom P E) (a' : V.C.Hom P' E) (b : W.C.Hom Q (F.F.obj P))
    (b' : W.C.Hom Q' (F.F.obj P')) (ha : HEq a a') (hb : HEq b b') :
    HEq (W.C.comp (F.F.map a) b) (W.C.comp (F.F.map a') b') := by
  subst hP hQ
  rw [eq_of_heq ha, eq_of_heq hb]

theorem mu_nat' {A A' B B' : V.C.Obj} (f : V.C.Hom A A') (g : V.C.Hom B B') {Z : W.C.Obj}
    (k : W.C.Hom Z (W.tensorObj (F.F.obj A) (F.F.obj B))) :
    W.C.comp (F.mu A' B') (W.C.comp (W.tensorHom (F.F.map f) (F.F.map g)) k) =
      W.C.comp (F.F.map (V.tensorHom f g)) (W.C.comp (F.mu A B) k) := by
  rw [← W.C.assoc, ← F.mu_nat, W.C.assoc]

theorem fold3 {A A' B B' E : V.C.Obj} (c : V.C.Hom (V.tensorObj A' B') E)
    (f : V.C.Hom A A') (g : V.C.Hom B B') {Z : W.C.Obj}
    (k : W.C.Hom Z (W.tensorObj (F.F.obj A) (F.F.obj B))) :
    W.C.comp (W.C.comp (F.F.map c) (F.mu A' B'))
        (W.C.comp (W.tensorHom (F.F.map f) (F.F.map g)) k) =
      W.C.comp (F.F.map (V.C.comp c (V.tensorHom f g))) (W.C.comp (F.mu A B) k) := by
  rw [W.C.assoc, mu_nat', F.F.map_comp, W.C.assoc]

theorem oc_id_comp (A : VCat V) (X Y : A.Ob) :
    HEq (W.C.comp (W.C.comp (F.F.map (@VCat.comp V A X Y Y)) (F.mu (A.Hom Y Y) (A.Hom X Y)))
      (W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps) (W.C.id (F.F.obj (A.Hom X Y)))))
      (W.C.id (F.F.obj (A.Hom X Y))) := by
  have t : W.tensorHom (W.C.comp (F.F.map (A.id Y)) F.eps) (W.C.id (F.F.obj (A.Hom X Y))) =
      W.C.comp (W.tensorHom (F.F.map (A.id Y)) (F.F.map (V.C.id (A.Hom X Y))))
        (W.tensorHom F.eps (W.C.id (F.F.obj (A.Hom X Y)))) := by
    rw [W.tensor_comp, F.F.map_id, W.C.id_comp]
  rw [t, fold3]
  refine (key3 F (V.unit_tensor _) (W.unit_tensor _) _ (V.C.id _) _ (W.C.id _)
    A.id_comp (F.left_unital _)).trans ?_
  rw [F.F.map_id, W.C.id_comp]

theorem oc_comp_id (A : VCat V) (X Y : A.Ob) :
    HEq (W.C.comp (W.C.comp (F.F.map (@VCat.comp V A X X Y)) (F.mu (A.Hom X Y) (A.Hom X X)))
      (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) (W.C.comp (F.F.map (A.id X)) F.eps)))
      (W.C.id (F.F.obj (A.Hom X Y))) := by
  have t : W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) (W.C.comp (F.F.map (A.id X)) F.eps) =
      W.C.comp (W.tensorHom (F.F.map (V.C.id (A.Hom X Y))) (F.F.map (A.id X)))
        (W.tensorHom (W.C.id (F.F.obj (A.Hom X Y))) F.eps) := by
    rw [W.tensor_comp, F.F.map_id, W.C.id_comp]
  rw [t, fold3]
  refine (key3 F (V.tensor_unit _) (W.tensor_unit _) _ (V.C.id _) _ (W.C.id _)
    A.comp_id (F.right_unital _)).trans ?_
  rw [F.F.map_id, W.C.id_comp]

theorem oc_assoc (A : VCat V) (X₀ X Y Z : A.Ob) :
    HEq (W.C.comp (W.C.comp (F.F.map (@VCat.comp V A X₀ X Z)) (F.mu (A.Hom X Z) (A.Hom X₀ X)))
      (W.tensorHom (W.C.comp (F.F.map (@VCat.comp V A X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
        (W.C.id (F.F.obj (A.Hom X₀ X)))))
    (W.C.comp (W.C.comp (F.F.map (@VCat.comp V A X₀ Y Z)) (F.mu (A.Hom Y Z) (A.Hom X₀ Y)))
      (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z)))
        (W.C.comp (F.F.map (@VCat.comp V A X₀ X Y)) (F.mu (A.Hom X Y) (A.Hom X₀ X))))) := by
  have t1 : W.tensorHom (W.C.comp (F.F.map (@VCat.comp V A X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y)))
        (W.C.id (F.F.obj (A.Hom X₀ X))) =
      W.C.comp (W.tensorHom (F.F.map (@VCat.comp V A X Y Z)) (F.F.map (V.C.id (A.Hom X₀ X))))
        (W.tensorHom (F.mu (A.Hom Y Z) (A.Hom X Y)) (W.C.id (F.F.obj (A.Hom X₀ X)))) := by
    rw [W.tensor_comp, F.F.map_id, W.C.id_comp]
  have t2 : W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z)))
        (W.C.comp (F.F.map (@VCat.comp V A X₀ X Y)) (F.mu (A.Hom X Y) (A.Hom X₀ X))) =
      W.C.comp (W.tensorHom (F.F.map (V.C.id (A.Hom Y Z))) (F.F.map (@VCat.comp V A X₀ X Y)))
        (W.tensorHom (W.C.id (F.F.obj (A.Hom Y Z))) (F.mu (A.Hom X Y) (A.Hom X₀ X))) := by
    rw [W.tensor_comp, F.F.map_id, W.C.id_comp]
  rw [t1, t2, fold3, fold3]
  exact key3 F (V.tensor_assoc _ _ _) (W.tensor_assoc _ _ _) _ _ _ _ A.assoc (F.assoc_coh _ _ _)

def onCat (A : VCat V) : VCat W where
  Ob := A.Ob
  Hom X Y := F.F.obj (A.Hom X Y)
  id X := W.C.comp (F.F.map (A.id X)) F.eps
  comp := fun {X Y Z} => W.C.comp (F.F.map (@VCat.comp V A X Y Z)) (F.mu (A.Hom Y Z) (A.Hom X Y))
  id_comp := fun {X Y} => oc_id_comp F A X Y
  comp_id := fun {X Y} => oc_comp_id F A X Y
  assoc := fun {X₀ X Y Z} => oc_assoc F A X₀ X Y Z

def onFun {A B : VCat V} (Φ : VFunctor A B) : VFunctor (onCat F A) (onCat F B) where
  obj := Φ.obj
  map := fun {X Y} => F.F.map (@VFunctor.map V A B Φ X Y)
  map_id := fun (X : A.Ob) => by
    show W.C.comp (F.F.map Φ.map) (W.C.comp (F.F.map (A.id X)) F.eps) =
      W.C.comp (F.F.map (B.id (Φ.obj X))) F.eps
    rw [← W.C.assoc, ← F.F.map_comp, Φ.map_id]
  map_comp := fun {X Y Z : A.Ob} => by
    show W.C.comp (F.F.map Φ.map) (W.C.comp (F.F.map (@VCat.comp V A X Y Z)) (F.mu _ _)) =
      W.C.comp (W.C.comp (F.F.map (@VCat.comp V B (Φ.obj X) (Φ.obj Y) (Φ.obj Z))) (F.mu _ _))
        (W.tensorHom (F.F.map Φ.map) (F.F.map Φ.map))
    rw [← W.C.assoc, ← F.F.map_comp, Φ.map_comp, F.F.map_comp, W.C.assoc, W.C.assoc, F.mu_nat]

end P3

theorem part3 (V W : StrictMonCat) (F : LaxMonFunctor V W)
    (hff : ∀ {A B : V.C.Obj} (f₁ f₂ : V.C.Hom A B), F.F.map f₁ = F.F.map f₂ → f₁ = f₂)
    (hfull : ∀ {A B : V.C.Obj} (g : W.C.Hom (F.F.obj A) (F.F.obj B)),
      ∃ f : V.C.Hom A B, F.F.map f = g)
    (hmu : ∀ A B : V.C.Obj, IsEpi W.C (F.mu A B))
    (heps : IsEpi W.C F.eps) :
    ∃ (onCat : VCat V → VCat W),
        ∀ (A B : VCat V),
          ∃ (onFun : VFunctor A B → VFunctor (onCat A) (onCat B)),
            (∀ Φ₁ Φ₂, onFun Φ₁ = onFun Φ₂ → Φ₁ = Φ₂) ∧
            (∀ Ψ : VFunctor (onCat A) (onCat B), ∃ Φ : VFunctor A B, onFun Φ = Ψ) := by
  refine ⟨onCat F, fun A B => ⟨onFun F, ?_, ?_⟩⟩
  · intro Φ₁ Φ₂ h
    obtain ⟨o1, m1, _, _⟩ := Φ₁
    obtain ⟨o2, m2, _, _⟩ := Φ₂
    injection h with h1 h2
    subst h1
    have h3 := eq_of_heq h2
    have h4 : @m1 = @m2 := by
      funext X Y
      have := congrFun (congrFun h3 X) Y
      exact hff _ _ this
    subst h4
    rfl
  · intro Ψ
    obtain ⟨o, mp, hid, hcp⟩ := Ψ
    have hc : ∀ X Y : A.Ob, ∃ f : V.C.Hom (A.Hom X Y) (B.Hom (o X) (o Y)),
        F.F.map f = @mp X Y := fun X Y => hfull _
    choose m hm using hc
    refine ⟨⟨o, fun {X Y} => m X Y, ?_, ?_⟩, ?_⟩
    · intro X
      exact hff _ _ (heps _ _ (by rw [F.F.map_comp, W.C.assoc, hm]; exact hid X))
    · intro X Y Z
      exact hff _ _ (hmu (A.Hom Y Z) (A.Hom X Y) _ _ (by
        rw [F.F.map_comp, F.F.map_comp, W.C.assoc, W.C.assoc, F.mu_nat, hm, hm, hm]
        exact hcp.trans (W.C.assoc _ _ _)))
    · have hfun : (fun {X Y : A.Ob} => F.F.map (m X Y)) = @mp := by
        funext X Y
        exact hm X Y
      subst hfun
      rfl

/-! Part 4 -/

def castC {C : GrayModel} {a a' b b' : C.Cell2} (h1 : a = a') (h2 : b = b')
    (x : C.Cell3 a b) : C.Cell3 a' b' :=
  cast (by subst h1 h2; rfl) x

theorem castC_heq {C : GrayModel} {a a' b b' : C.Cell2} (h1 : a = a') (h2 : b = b')
    (x : C.Cell3 a b) : HEq (castC h1 h2 x) x :=
  cast_heq _ _

theorem id3_heq {C : GrayModel} {a a' : C.Cell2} (h : a = a') : HEq (C.id3 a) (C.id3 a') := by
  subst h; rfl

theorem comp3_heq {C : GrayModel} {a b c a' b' c' : C.Cell2} (ha : a = a') (hb : b = b')
    (hc : c = c') {y : C.Cell3 b c} {y' : C.Cell3 b' c'} {x : C.Cell3 a b} {x' : C.Cell3 a' b'}
    (hy : HEq y y') (hx : HEq x x') : HEq (C.comp3 y x) (C.comp3 y' x') := by
  subst ha hb hc
  rw [eq_of_heq hy, eq_of_heq hx]

theorem inv_unique {C : GrayModel} {a b : C.Cell2} {u v : C.Cell3 b a} {w : C.Cell3 a b}
    (h1 : C.comp3 u w = C.id3 a) (h2 : C.comp3 w v = C.id3 b) : u = v := by
  have := C.assoc3 u w v
  rw [h1, h2, C.id3_comp3, C.comp3_id3] at this
  exact this.symm

def qmap2 {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (g : α → β → γ) (h1 : ∀ a a' b, r a a' → t (g a b) (g a' b))
    (h2 : ∀ a b b', s b b' → t (g a b) (g a b')) (x : Quot r) (y : Quot s) : Quot t :=
  Quot.liftOn x (fun a => Quot.liftOn y (fun b => Quot.mk t (g a b))
      (fun b b' hb => Quot.sound (h2 a b b' hb)))
    (fun a a' ha => by
      induction y using Quot.ind
      exact Quot.sound (h1 a a' _ ha))

inductive T2 (G : GrayModel) : Type
  | gen : G.Cell2 → T2 G
  | hh : T2 G → T2 G → T2 G
  | vv : T2 G → T2 G → T2 G

def ev2 (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) : T2 G → S.base.Cell2
  | T2.gen a => f.map2 a
  | T2.hh s t => S.base.hcomp2 (ev2 G f s) (ev2 G f t)
  | T2.vv s t => S.base.vcomp2 (ev2 G f s) (ev2 G f t)

def R2 (G : GrayModel) (s t : T2 G) : Prop :=
  ∀ (S : Strict3Model) (f : GrayHom G S.base), ev2 G f s = ev2 G f t

abbrev Q2 (G : GrayModel) := Quot (R2 G)

def H2 (G : GrayModel) (p q : Q2 G) : Q2 G :=
  qmap2 (fun s t => T2.hh s t)
    (fun s s' t r S f => congrArg (fun z => S.base.hcomp2 z (ev2 G f t)) (r S f))
    (fun s t t' r S f => congrArg (S.base.hcomp2 (ev2 G f s)) (r S f)) p q

def V2 (G : GrayModel) (p q : Q2 G) : Q2 G :=
  qmap2 (fun s t => T2.vv s t)
    (fun s s' t r S f => congrArg (fun z => S.base.vcomp2 z (ev2 G f t)) (r S f))
    (fun s t t' r S f => congrArg (S.base.vcomp2 (ev2 G f s)) (r S f)) p q

def e2 (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) : Q2 G → S.base.Cell2 :=
  Quot.lift (ev2 G f) (fun _ _ r => r S f)

theorem e2H (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) (p q : Q2 G) :
    e2 G f (H2 G p q) = S.base.hcomp2 (e2 G f p) (e2 G f q) := by
  induction p using Quot.ind
  induction q using Quot.ind
  rfl

theorem e2V (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) (p q : Q2 G) :
    e2 G f (V2 G p q) = S.base.vcomp2 (e2 G f p) (e2 G f q) := by
  induction p using Quot.ind
  induction q using Quot.ind
  rfl

theorem eA (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) (p q r s : Q2 G) :
    S.base.vcomp2 (S.base.hcomp2 (e2 G f p) (e2 G f q)) (S.base.hcomp2 (e2 G f r) (e2 G f s)) =
      e2 G f (V2 G (H2 G p q) (H2 G r s)) := by
  rw [e2V, e2H, e2H]

theorem eB (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) (p q r s : Q2 G) :
    S.base.hcomp2 (S.base.vcomp2 (e2 G f p) (e2 G f r)) (S.base.vcomp2 (e2 G f q) (e2 G f s)) =
      e2 G f (H2 G (V2 G p r) (V2 G q s)) := by
  rw [e2H, e2V, e2V]

inductive T3 (G : GrayModel) : Q2 G → Q2 G → Type
  | gen {a b : G.Cell2} (x : G.Cell3 a b) :
      T3 G (Quot.mk (R2 G) (T2.gen a)) (Quot.mk (R2 G) (T2.gen b))
  | id3 (p : Q2 G) : T3 G p p
  | comp3 {p q r : Q2 G} : T3 G q r → T3 G p q → T3 G p r
  | hcomp3 {p p' q q' : Q2 G} : T3 G p p' → T3 G q q' → T3 G (H2 G p q) (H2 G p' q')
  | vcomp3 {p p' q q' : Q2 G} : T3 G p p' → T3 G q q' → T3 G (V2 G p q) (V2 G p' q')
  | ich (p q r s : Q2 G) : T3 G (V2 G (H2 G p q) (H2 G r s)) (H2 G (V2 G p r) (V2 G q s))
  | ichInv (p q r s : Q2 G) : T3 G (H2 G (V2 G p r) (V2 G q s)) (V2 G (H2 G p q) (H2 G r s))

def e3 (G : GrayModel) {S : Strict3Model} (f : GrayHom G S.base) :
    {p q : Q2 G} → T3 G p q → S.base.Cell3 (e2 G f p) (e2 G f q)
  | _, _, T3.gen x => f.map3 x
  | _, _, T3.id3 p => S.base.id3 (e2 G f p)
  | _, _, T3.comp3 y x => S.base.comp3 (e3 G f y) (e3 G f x)
  | _, _, T3.hcomp3 x y =>
      castC (e2H G f _ _).symm (e2H G f _ _).symm (S.base.hcomp3 (e3 G f x) (e3 G f y))
  | _, _, T3.vcomp3 x y =>
      castC (e2V G f _ _).symm (e2V G f _ _).symm (S.base.vcomp3 (e3 G f x) (e3 G f y))
  | _, _, T3.ich p q r s =>
      castC (eA G f p q r s) (eB G f p q r s) (S.base.interchange _ _ _ _)
  | _, _, T3.ichInv p q r s =>
      castC (eB G f p q r s) (eA G f p q r s) (S.base.interchangeInv _ _ _ _)

def R3 (G : GrayModel) {p q : Q2 G} (x y : T3 G p q) : Prop :=
  ∀ (S : Strict3Model) (f : GrayHom G S.base), e3 G f x = e3 G f y

abbrev C3 (G : GrayModel) (p q : Q2 G) := Quot (@R3 G p q)

def lid3 (G : GrayModel) (p : Q2 G) : C3 G p p := Quot.mk _ (T3.id3 p)

def lcomp3 (G : GrayModel) {p q r : Q2 G} : C3 G q r → C3 G p q → C3 G p r :=
  qmap2 (fun y x => T3.comp3 y x)
    (fun y y' x hy S f => by simp only [e3]; rw [hy S f])
    (fun y x x' hx S f => by simp only [e3]; rw [hx S f])

def lhcomp3 (G : GrayModel) {p p' q q' : Q2 G} :
    C3 G p p' → C3 G q q' → C3 G (H2 G p q) (H2 G p' q') :=
  qmap2 (fun x y => T3.hcomp3 x y)
    (fun x x' y hx S f => by simp only [e3]; rw [hx S f])
    (fun x y y' hy S f => by simp only [e3]; rw [hy S f])

def lvcomp3 (G : GrayModel) {p p' q q' : Q2 G} :
    C3 G p p' → C3 G q q' → C3 G (V2 G p q) (V2 G p' q') :=
  qmap2 (fun x y => T3.vcomp3 x y)
    (fun x x' y hx S f => by simp only [e3]; rw [hx S f])
    (fun x y y' hy S f => by simp only [e3]; rw [hy S f])

def lich (G : GrayModel) (p q r s : Q2 G) :
    C3 G (V2 G (H2 G p q) (H2 G r s)) (H2 G (V2 G p r) (V2 G q s)) :=
  Quot.mk _ (T3.ich p q r s)

def lichInv (G : GrayModel) (p q r s : Q2 G) :
    C3 G (H2 G (V2 G p r) (V2 G q s)) (V2 G (H2 G p q) (H2 G r s)) :=
  Quot.mk _ (T3.ichInv p q r s)

theorem L_id3_comp3 (G : GrayModel) {a b : Q2 G} (x : C3 G a b) :
    lcomp3 G (lid3 G b) x = x := by
  induction x using Quot.ind
  apply Quot.sound
  intro S f
  simp only [e3]
  exact S.base.id3_comp3 _

theorem L_comp3_id3 (G : GrayModel) {a b : Q2 G} (x : C3 G a b) :
    lcomp3 G x (lid3 G a) = x := by
  induction x using Quot.ind
  apply Quot.sound
  intro S f
  simp only [e3]
  exact S.base.comp3_id3 _

theorem L_assoc3 (G : GrayModel) {a b c d : Q2 G} (z : C3 G c d) (y : C3 G b c)
    (x : C3 G a b) : lcomp3 G (lcomp3 G z y) x = lcomp3 G z (lcomp3 G y x) := by
  induction z using Quot.ind
  induction y using Quot.ind
  induction x using Quot.ind
  apply Quot.sound
  intro S f
  simp only [e3]
  exact S.base.assoc3 _ _ _

theorem L_hcomp3_id (G : GrayModel) (a b : Q2 G) :
    lhcomp3 G (lid3 G a) (lid3 G b) = lid3 G (H2 G a b) := by
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine (castC_heq _ _ _).trans ?_
  rw [S.base.hcomp3_id]
  exact id3_heq (e2H G f a b).symm

theorem L_vcomp3_id (G : GrayModel) (a b : Q2 G) :
    lvcomp3 G (lid3 G a) (lid3 G b) = lid3 G (V2 G a b) := by
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine (castC_heq _ _ _).trans ?_
  rw [S.base.vcomp3_id]
  exact id3_heq (e2V G f a b).symm

theorem L_hcomp3_comp (G : GrayModel) {a a' a'' b b' b'' : Q2 G}
    (x₂ : C3 G a' a'') (x₁ : C3 G a a') (y₂ : C3 G b' b'') (y₁ : C3 G b b') :
    lcomp3 G (lhcomp3 G x₂ y₂) (lhcomp3 G x₁ y₁) =
      lhcomp3 G (lcomp3 G x₂ x₁) (lcomp3 G y₂ y₁) := by
  induction x₂ using Quot.ind
  induction x₁ using Quot.ind
  induction y₂ using Quot.ind
  induction y₁ using Quot.ind
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine HEq.trans ?_ ((heq_of_eq (S.base.hcomp3_comp _ _ _ _)).trans (castC_heq _ _ _).symm)
  exact comp3_heq (e2H G f _ _) (e2H G f _ _) (e2H G f _ _) (castC_heq _ _ _) (castC_heq _ _ _)

theorem L_vcomp3_comp (G : GrayModel) {a a' a'' b b' b'' : Q2 G}
    (x₂ : C3 G a' a'') (x₁ : C3 G a a') (y₂ : C3 G b' b'') (y₁ : C3 G b b') :
    lcomp3 G (lvcomp3 G x₂ y₂) (lvcomp3 G x₁ y₁) =
      lvcomp3 G (lcomp3 G x₂ x₁) (lcomp3 G y₂ y₁) := by
  induction x₂ using Quot.ind
  induction x₁ using Quot.ind
  induction y₂ using Quot.ind
  induction y₁ using Quot.ind
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine HEq.trans ?_ ((heq_of_eq (S.base.vcomp3_comp _ _ _ _)).trans (castC_heq _ _ _).symm)
  exact comp3_heq (e2V G f _ _) (e2V G f _ _) (e2V G f _ _) (castC_heq _ _ _) (castC_heq _ _ _)

theorem L_ileft (G : GrayModel) (p q r s : Q2 G) :
    lcomp3 G (lichInv G p q r s) (lich G p q r s) = lid3 G (V2 G (H2 G p q) (H2 G r s)) := by
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine HEq.trans (comp3_heq (eA G f p q r s).symm (eB G f p q r s).symm
    (eA G f p q r s).symm (castC_heq _ _ _) (castC_heq _ _ _)) ?_
  rw [S.base.interchange_left]
  exact id3_heq (eA G f p q r s)

theorem L_iright (G : GrayModel) (p q r s : Q2 G) :
    lcomp3 G (lich G p q r s) (lichInv G p q r s) = lid3 G (H2 G (V2 G p r) (V2 G q s)) := by
  apply Quot.sound
  intro S f
  simp only [e3]
  apply eq_of_heq
  refine HEq.trans (comp3_heq (eB G f p q r s).symm (eA G f p q r s).symm
    (eB G f p q r s).symm (castC_heq _ _ _) (castC_heq _ _ _)) ?_
  rw [S.base.interchange_right]
  exact id3_heq (eB G f p q r s)

theorem mk_heq (G : GrayModel) {p q p' q' : Q2 G} (hp : p = p') (hq : q = q')
    (x : T3 G p q) (y : T3 G p' q')
    (h : ∀ (S : Strict3Model) (f : GrayHom G S.base), HEq (e3 G f x) (e3 G f y)) :
    HEq (Quot.mk (@R3 G p q) x) (Quot.mk (@R3 G p' q') y) := by
  subst hp hq
  exact heq_of_eq (Quot.sound fun S f => eq_of_heq (h S f))

theorem L_sobj (G : GrayModel) (a b c d : Q2 G) :
    V2 G (H2 G a b) (H2 G c d) = H2 G (V2 G a c) (V2 G b d) := by
  induction a using Quot.ind
  induction b using Quot.ind
  induction c using Quot.ind
  induction d using Quot.ind
  apply Quot.sound
  intro S f
  exact S.strict_interchange_obj _ _ _ _

theorem L_scell (G : GrayModel) (a b c d : Q2 G) :
    HEq (lich G a b c d) (lid3 G (V2 G (H2 G a b) (H2 G c d))) :=
  mk_heq G rfl (L_sobj G a b c d).symm _ _ (fun S f => by
    simp only [e3]
    exact (castC_heq _ _ _).trans
      ((S.strict_interchange_cell _ _ _ _).trans (id3_heq (eA G f a b c d))))

def LGbase (G : GrayModel) : GrayModel where
  Cell2 := Q2 G
  Cell3 := C3 G
  id3 := lid3 G
  comp3 := lcomp3 G
  id3_comp3 := L_id3_comp3 G
  comp3_id3 := L_comp3_id3 G
  assoc3 := L_assoc3 G
  hcomp2 := H2 G
  vcomp2 := V2 G
  hcomp3 := lhcomp3 G
  vcomp3 := lvcomp3 G
  hcomp3_id := L_hcomp3_id G
  vcomp3_id := L_vcomp3_id G
  hcomp3_comp := L_hcomp3_comp G
  vcomp3_comp := L_vcomp3_comp G
  interchange := lich G
  interchangeInv := lichInv G
  interchange_left := L_ileft G
  interchange_right := L_iright G

def LG (G : GrayModel) : Strict3Model where
  base := LGbase G
  strict_interchange_obj := L_sobj G
  strict_interchange_cell := L_scell G

def eta (G : GrayModel) : GrayHom G (LG G).base where
  map2 a := Quot.mk (R2 G) (T2.gen a)
  map3 x := Quot.mk _ (T3.gen x)
  map3_id a := Quot.sound fun S f => f.map3_id a
  map3_comp y x := Quot.sound fun S f => f.map3_comp y x
  map2_hcomp a b := Quot.sound fun S f => f.map2_hcomp a b
  map2_vcomp a b := Quot.sound fun S f => f.map2_vcomp a b
  map3_hcomp x y := by
    refine mk_heq G ?_ ?_ _ _ ?_
    · exact Quot.sound fun S f => f.map2_hcomp _ _
    · exact Quot.sound fun S f => f.map2_hcomp _ _
    · intro S f
      simp only [e3]
      exact (f.map3_hcomp x y).trans (castC_heq _ _ _).symm
  map3_vcomp x y := by
    refine mk_heq G ?_ ?_ _ _ ?_
    · exact Quot.sound fun S f => f.map2_vcomp _ _
    · exact Quot.sound fun S f => f.map2_vcomp _ _
    · intro S f
      simp only [e3]
      exact (f.map3_vcomp x y).trans (castC_heq _ _ _).symm
  map3_interchange a b c d := by
    refine mk_heq G ?_ ?_ _ _ ?_
    · exact Quot.sound fun S f => by simp only [ev2, f.map2_vcomp, f.map2_hcomp]
    · exact Quot.sound fun S f => by simp only [ev2, f.map2_vcomp, f.map2_hcomp]
    · intro S f
      simp only [e3]
      exact (f.map3_interchange a b c d).trans (castC_heq _ _ _).symm

def fhat (G : GrayModel) (S : Strict3Model) (f : GrayHom G S.base) :
    GrayHom (LG G).base S.base where
  map2 := e2 G f
  map3 := fun {p q} c => Quot.lift (@e3 G S f p q) (fun _ _ hr => hr S f) c
  map3_id p := rfl
  map3_comp y x := by
    induction y using Quot.ind
    induction x using Quot.ind
    rfl
  map2_hcomp := e2H G f
  map2_vcomp := e2V G f
  map3_hcomp x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    exact castC_heq _ _ _
  map3_vcomp x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    exact castC_heq _ _ _
  map3_interchange p q r s := castC_heq _ _ _

theorem uniq (G : GrayModel) (S : Strict3Model) (f : GrayHom G S.base)
    (g' : GrayHom (LG G).base S.base)
    (h1 : ∀ a, g'.map2 ((eta G).map2 a) = f.map2 a)
    (h2 : ∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (g'.map3 ((eta G).map3 x)) (f.map3 x)) :
    g' = fhat G S f := by
  obtain ⟨m2, m3, hid, hcomp, hH, hV, h3h, h3v, h3i⟩ := g'
  have hm2 : m2 = e2 G f := by
    funext p
    induction p using Quot.ind with
    | mk t =>
      induction t with
      | gen a => exact h1 a
      | hh s t ih1 ih2 =>
        have e := hH (Quot.mk (R2 G) s) (Quot.mk (R2 G) t)
        rw [ih1, ih2] at e
        exact e
      | vv s t ih1 ih2 =>
        have e := hV (Quot.mk (R2 G) s) (Quot.mk (R2 G) t)
        rw [ih1, ih2] at e
        exact e
  subst hm2
  have hich : ∀ p q r s : Q2 G, m3 (Quot.mk (@R3 G _ _) (T3.ich p q r s)) =
      e3 G f (T3.ich p q r s) := fun p q r s =>
    eq_of_heq ((h3i p q r s).trans (castC_heq _ _ _).symm)
  have hm3 : ∀ {p q : Q2 G} (x : T3 G p q), m3 (Quot.mk (@R3 G p q) x) = e3 G f x := by
    intro p q x
    induction x with
    | gen x => exact eq_of_heq (h2 x)
    | id3 p => exact hid p
    | comp3 y x ihy ihx =>
      have e := hcomp (Quot.mk (@R3 G _ _) y) (Quot.mk (@R3 G _ _) x)
      rw [ihy, ihx] at e
      exact e
    | hcomp3 x y ihx ihy =>
      have e := h3h (Quot.mk (@R3 G _ _) x) (Quot.mk (@R3 G _ _) y)
      rw [ihx, ihy] at e
      exact eq_of_heq (e.trans (castC_heq _ _ _).symm)
    | vcomp3 x y ihx ihy =>
      have e := h3v (Quot.mk (@R3 G _ _) x) (Quot.mk (@R3 G _ _) y)
      rw [ihx, ihy] at e
      exact eq_of_heq (e.trans (castC_heq _ _ _).symm)
    | ich p q r s => exact hich p q r s
    | ichInv p q r s =>
      have e1 : S.base.comp3 (m3 (Quot.mk (@R3 G _ _) (T3.ichInv p q r s)))
          (m3 (Quot.mk (@R3 G _ _) (T3.ich p q r s))) =
          S.base.id3 (e2 G f (V2 G (H2 G p q) (H2 G r s))) :=
        (hcomp _ _).symm.trans ((congrArg m3 (L_ileft G p q r s)).trans (hid _))
      have e2' : S.base.comp3 (e3 G f (T3.ich p q r s)) (e3 G f (T3.ichInv p q r s)) =
          S.base.id3 (e2 G f (H2 G (V2 G p r) (V2 G q s))) :=
        congrArg (Quot.lift (e3 G f) (fun _ _ hr => hr S f)) (L_iright G p q r s)
      rw [hich] at e1
      exact inv_unique e1 e2'
  have hfun : @m3 = @GrayHom.map3 _ _ (fhat G S f) := by
    funext p q c
    induction c using Quot.ind with
    | mk x => exact hm3 x
  subst hfun
  rfl

theorem part4a : ∀ G : GrayModel,
    ∃ (LG : Strict3Model) (η : GrayHom G LG.base),
      ∀ (S : Strict3Model) (f : GrayHom G S.base),
        ∃ (f' : GrayHom LG.base S.base),
          (∀ a, f'.map2 (η.map2 a) = f.map2 a) ∧
          (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (f'.map3 (η.map3 x)) (f.map3 x)) ∧
          (∀ (g' : GrayHom LG.base S.base),
            (∀ a, g'.map2 (η.map2 a) = f.map2 a) →
            (∀ {a b : G.Cell2} (x : G.Cell3 a b), HEq (g'.map3 (η.map3 x)) (f.map3 x)) →
            g' = f') :=
  fun G => ⟨LG G, eta G, fun S f =>
    ⟨fhat G S f, fun _ => rfl, fun _ => HEq.rfl, fun g' h1 h2 => uniq G S f g' h1 h2⟩⟩

def G0 : GrayModel where
  Cell2 := Bool
  Cell3 _ _ := Unit
  id3 _ := ()
  comp3 _ _ := ()
  id3_comp3 _ := rfl
  comp3_id3 _ := rfl
  assoc3 _ _ _ := rfl
  hcomp2 _ _ := false
  vcomp2 _ _ := true
  hcomp3 _ _ := ()
  vcomp3 _ _ := ()
  hcomp3_id _ _ := rfl
  vcomp3_id _ _ := rfl
  hcomp3_comp _ _ _ _ := rfl
  vcomp3_comp _ _ _ _ := rfl
  interchange _ _ _ _ := ()
  interchangeInv _ _ _ _ := ()
  interchange_left _ _ _ _ := rfl
  interchange_right _ _ _ _ := rfl

theorem part4b : ∃ G₀ : GrayModel,
    ¬ ∃ (S : Strict3Model) (f : GrayHom G₀ S.base) (g : GrayHom S.base G₀),
      (∀ a, g.map2 (f.map2 a) = a) ∧
      (∀ {a b : G₀.Cell2} (x : G₀.Cell3 a b), HEq (g.map3 (f.map3 x)) x) := by
  refine ⟨G0, ?_⟩
  rintro ⟨S, f, g, h1, -⟩
  have e : f.map2 (G0.vcomp2 (G0.hcomp2 false false) (G0.hcomp2 false false)) =
      f.map2 (G0.hcomp2 (G0.vcomp2 false false) (G0.vcomp2 false false)) := by
    rw [f.map2_vcomp (G0.hcomp2 false false) (G0.hcomp2 false false), f.map2_hcomp false false,
      f.map2_hcomp (G0.vcomp2 false false) (G0.vcomp2 false false), f.map2_vcomp false false]
    exact S.strict_interchange_obj _ _ _ _
  have e2 := congrArg g.map2 e
  rw [h1, h1] at e2
  exact Bool.noConfusion (e2 : true = false)

end OMA.P_mo_483338

theorem OMA.solution : type_of% @OMA.S_mo_483338.main :=
  ⟨fun Ob => ⟨OMA.P_mo_483338.toTwo, OMA.P_mo_483338.fromTwo, fun _ => rfl, fun _ => rfl⟩,
    OMA.P_mo_483338.part2,
    fun V W F hff hfull hmu heps => OMA.P_mo_483338.part3 V W F hff hfull hmu heps,
    ⟨OMA.P_mo_483338.part4a, OMA.P_mo_483338.part4b⟩⟩
