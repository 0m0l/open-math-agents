import OMAStatements.S_mo_445671
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

namespace OMA.X445671

open OMA.S_mo_445671

universe v u

section
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

@[simp] lemma lf {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w) :
    pullback.lift a b w ≫ pullback.fst f g = a :=
  pullback.lift_fst _ _ _
@[simp] lemma ls {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w) :
    pullback.lift a b w ≫ pullback.snd f g = b :=
  pullback.lift_snd _ _ _
@[simp] lemma lfa {X Y Z W V : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w)
    (h : X ⟶ V) : pullback.lift a b w ≫ pullback.fst f g ≫ h = a ≫ h :=
  pullback.lift_fst_assoc _ _ _ _
@[simp] lemma lsa {X Y Z W V : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w)
    (h : Y ⟶ V) : pullback.lift a b w ≫ pullback.snd f g ≫ h = b ≫ h :=
  pullback.lift_snd_assoc _ _ _ _

@[simp] lemma lift_self {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z} (k : W ⟶ pullback f g) (w) :
    pullback.lift (k ≫ pullback.fst f g) (k ≫ pullback.snd f g) w = k := by
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

lemma comp_lift {X Y Z W V : C} {f : X ⟶ Z} {g : Y ⟶ Z} (k : V ⟶ W) (a : W ⟶ X) (b : W ⟶ Y) (w) :
    k ≫ pullback.lift a b w =
      pullback.lift (f := f) (g := g) (k ≫ a) (k ≫ b) (by simp [w]) := by
  apply pullback.hom_ext <;> simp

structure Pre (C : Type u) [Category.{v} C] [HasPullbacks C] where
  obj : C
  mor : C
  dom : mor ⟶ obj
  cod : mor ⟶ obj
  id : obj ⟶ mor
  comp : pullback dom cod ⟶ mor
  id_dom : id ≫ dom = 𝟙 obj
  id_cod : id ≫ cod = 𝟙 obj
  comp_dom : comp ≫ dom = pullback.snd dom cod ≫ dom
  comp_cod : comp ≫ cod = pullback.fst dom cod ≫ cod

abbrev toPre (A : InternalCat C) : Pre C :=
  ⟨A.obj, A.mor, A.dom, A.cod, A.id, A.comp, A.id_dom, A.id_cod, A.comp_dom, A.comp_cod⟩

noncomputable def Pre.cc (P : Pre C) {X : C} (f g : X ⟶ P.mor) (w : f ≫ P.dom = g ≫ P.cod) :
    X ⟶ P.mor :=
  pullback.lift f g w ≫ P.comp

@[simp] lemma Pre.id_dom' (P : Pre C) {X : C} (f : X ⟶ P.obj) : f ≫ P.id ≫ P.dom = f := by
  rw [P.id_dom, Category.comp_id]
@[simp] lemma Pre.id_cod' (P : Pre C) {X : C} (f : X ⟶ P.obj) : f ≫ P.id ≫ P.cod = f := by
  rw [P.id_cod, Category.comp_id]

@[simp] lemma Pre.cc_dom (P : Pre C) {X : C} (f g : X ⟶ P.mor) (w) :
    P.cc f g w ≫ P.dom = g ≫ P.dom := by
  simp [Pre.cc, P.comp_dom]
@[simp] lemma Pre.cc_cod (P : Pre C) {X : C} (f g : X ⟶ P.mor) (w) :
    P.cc f g w ≫ P.cod = f ≫ P.cod := by
  simp [Pre.cc, P.comp_cod]
@[simp] lemma Pre.cc_dom_assoc (P : Pre C) {X Y : C} (f g : X ⟶ P.mor) (w) (k : P.obj ⟶ Y) :
    P.cc f g w ≫ P.dom ≫ k = g ≫ P.dom ≫ k := by
  rw [← Category.assoc, Pre.cc_dom, Category.assoc]
@[simp] lemma Pre.cc_cod_assoc (P : Pre C) {X Y : C} (f g : X ⟶ P.mor) (w) (k : P.obj ⟶ Y) :
    P.cc f g w ≫ P.cod ≫ k = f ≫ P.cod ≫ k := by
  rw [← Category.assoc, Pre.cc_cod, Category.assoc]

lemma Pre.comp_cc (P : Pre C) {X Y : C} (k : Y ⟶ X) (f g : X ⟶ P.mor) (w) :
    k ≫ P.cc f g w = P.cc (k ≫ f) (k ≫ g) (by simp [w]) := by
  simp only [Pre.cc]; rw [← Category.assoc, comp_lift]

lemma Pre.cc_congr (P : Pre C) {X : C} {f g f' g' : X ⟶ P.mor} (w) (hf : f = f') (hg : g = g') :
    P.cc f g w = P.cc f' g' (by rw [← hf, ← hg]; exact w) := by
  subst hf hg; rfl

/-- elementwise laws -/
def Pre.LU (P : Pre C) : Prop :=
  ∀ (X : C) (f : X ⟶ P.mor), P.cc (f ≫ P.cod ≫ P.id) f (by simp) = f
def Pre.RU (P : Pre C) : Prop :=
  ∀ (X : C) (f : X ⟶ P.mor), P.cc f (f ≫ P.dom ≫ P.id) (by simp) = f
def Pre.AS (P : Pre C) : Prop :=
  ∀ (X : C) (f g h : X ⟶ P.mor) (w1 : f ≫ P.dom = g ≫ P.cod) (w3 : g ≫ P.dom = h ≫ P.cod),
    P.cc (P.cc f g w1) h (by simp [w3]) = P.cc f (P.cc g h w3) (by simp [w1])

noncomputable abbrev Pre.toCat (P : Pre C) (lu : P.LU) (ru : P.RU) (as : P.AS) : InternalCat C where
  obj := P.obj
  mor := P.mor
  dom := P.dom
  cod := P.cod
  id := P.id
  comp := P.comp
  id_dom := P.id_dom
  id_cod := P.id_cod
  comp_dom := P.comp_dom
  comp_cod := P.comp_cod
  left_unit := by
    have := lu _ (𝟙 P.mor)
    simp only [Pre.cc, Category.id_comp] at this
    exact this
  right_unit := by
    have := ru _ (𝟙 P.mor)
    simp only [Pre.cc, Category.id_comp] at this
    exact this
  assoc := by
    have := as _ (pullback.fst (pullback.snd P.dom P.cod ≫ P.dom) P.cod ≫ pullback.fst _ _)
      (pullback.fst (pullback.snd P.dom P.cod ≫ P.dom) P.cod ≫ pullback.snd _ _)
      (pullback.snd (pullback.snd P.dom P.cod ≫ P.dom) P.cod)
      (by simp [pullback.condition]) (by simpa using pullback.condition)
    simp only [Pre.cc] at this
    simp only [lift_self] at this
    exact this

@[simp] lemma toPre_obj (A : InternalCat C) : (toPre A).obj = A.obj := rfl
@[simp] lemma toPre_mor (A : InternalCat C) : (toPre A).mor = A.mor := rfl
@[simp] lemma toPre_dom (A : InternalCat C) : (toPre A).dom = A.dom := rfl
@[simp] lemma toPre_cod (A : InternalCat C) : (toPre A).cod = A.cod := rfl
@[simp] lemma toPre_id (A : InternalCat C) : (toPre A).id = A.id := rfl
@[simp] lemma toPre_comp (A : InternalCat C) : (toPre A).comp = A.comp := rfl

lemma comp_cc_lift {X Y Z W V U : C} {f : X ⟶ Z} {g : Y ⟶ Z} (x : V ⟶ W) (a : W ⟶ X)
    (b : W ⟶ Y) (w) (k : pullback f g ⟶ U) :
    x ≫ (pullback.lift a b w ≫ k) = pullback.lift (x ≫ a) (x ≫ b) (by simp [w]) ≫ k := by
  rw [← Category.assoc, comp_lift]

lemma cat_lu (A : InternalCat C) : (toPre A).LU := by
  intro X f
  have e := congrArg (f ≫ ·) A.left_unit
  simp only [Category.comp_id] at e
  conv_rhs => rw [← e]
  simp only [Pre.cc, toPre]
  conv_rhs => rw [← Category.assoc, comp_lift]
  simp

lemma cat_ru (A : InternalCat C) : (toPre A).RU := by
  intro X f
  have e := congrArg (f ≫ ·) A.right_unit
  simp only [Category.comp_id] at e
  conv_rhs => rw [← e]
  simp only [Pre.cc, toPre]
  conv_rhs => rw [← Category.assoc, comp_lift]
  simp

lemma cat_as (A : InternalCat C) : (toPre A).AS := by
  intro X f g h w1 w3
  have hA := A.assoc
  let k : X ⟶ pullback (pullback.snd A.dom A.cod ≫ A.dom) A.cod :=
    pullback.lift (pullback.lift f g w1) h (by simpa using w3)
  have e := congrArg (k ≫ ·) hA
  simp only [Pre.cc, toPre] at e ⊢
  convert e using 1
  · rw [← Category.assoc]; congr 1; apply pullback.hom_ext
    · simp [k, Pre.cc]
    · simp [k]
  · rw [← Category.assoc]; congr 1; apply pullback.hom_ext
    · simp [k]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← Category.assoc]; congr 1; apply pullback.hom_ext <;> simp [k]

lemma lift_map {W X Y Z X' Y' Z' : C} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (a : W ⟶ X) (b : W ⟶ Y) (w) (i1 : X ⟶ X') (i2 : Y ⟶ Y') (i3 : Z ⟶ Z') (e1 e2) :
    pullback.lift a b w ≫ pullback.map f g f' g' i1 i2 i3 e1 e2 =
      pullback.lift (a ≫ i1) (b ≫ i2) (by
        rw [Category.assoc, ← e1, ← Category.assoc, w, Category.assoc, e2, Category.assoc]) := by
  apply pullback.hom_ext <;> simp [pullback.map]

lemma fun_ext {A B : InternalCat C} {F G : InternalFunctor A B} (h1 : F.objMap = G.objMap)
    (h2 : F.morMap = G.morMap) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

lemma nat_ext {A B : InternalCat C} {F G : InternalFunctor A B} {α β : InternalNatTrans F G}
    (h : α.app = β.app) : α = β := by
  cases α; cases β; cases h; rfl

lemma fun_cc {A B : InternalCat C} (F : InternalFunctor A B) {X : C} (f g : X ⟶ A.mor) (w) :
    (toPre A).cc f g w ≫ F.morMap = (toPre B).cc (f ≫ F.morMap) (g ≫ F.morMap) (by
      simp only [toPre_dom, toPre_cod, Category.assoc, F.map_dom, F.map_cod]
      rw [← Category.assoc, w, Category.assoc]) := by
  simp only [Pre.cc, toPre, Category.assoc]
  rw [← F.map_comp, ← Category.assoc, lift_map]

noncomputable def mkFun (A B : InternalCat C) (o : A.obj ⟶ B.obj) (m : A.mor ⟶ B.mor)
    (hd : m ≫ B.dom = A.dom ≫ o) (hc : m ≫ B.cod = A.cod ≫ o) (hi : A.id ≫ m = o ≫ B.id)
    (hcomp : ∀ (X : C) (f g : X ⟶ A.mor) (w : f ≫ A.dom = g ≫ A.cod),
      (toPre B).cc (f ≫ m) (g ≫ m) (by
        simp only [toPre_dom, toPre_cod, Category.assoc, hd, hc]
        rw [← Category.assoc, w, Category.assoc]) = (toPre A).cc f g w ≫ m) :
    InternalFunctor A B where
  objMap := o
  morMap := m
  map_dom := hd
  map_cod := hc
  map_id := hi
  map_comp := by
    have := hcomp _ (pullback.fst A.dom A.cod) (pullback.snd A.dom A.cod) pullback.condition
    simp only [Pre.cc, toPre, pullback.lift_fst_snd, Category.id_comp] at this
    rw [← this]

@[simp] lemma mkFun_objMap (A B : InternalCat C) (o m hd hc hi hcomp) :
    (mkFun A B o m hd hc hi hcomp).objMap = o := rfl
@[simp] lemma mkFun_morMap (A B : InternalCat C) (o m hd hc hi hcomp) :
    (mkFun A B o m hd hc hi hcomp).morMap = m := rfl

lemma nat_cc {A B : InternalCat C} {F G : InternalFunctor A B} (α : InternalNatTrans F G)
    {X : C} (x : X ⟶ A.mor) :
    (toPre B).cc (x ≫ A.cod ≫ α.app) (x ≫ F.morMap) (by simp [α.app_dom, F.map_cod]) =
      (toPre B).cc (x ≫ G.morMap) (x ≫ A.dom ≫ α.app) (by simp [α.app_cod, G.map_dom]) := by
  have e := congrArg (x ≫ ·) α.naturality
  simp only [Pre.cc, toPre] at e ⊢
  rw [comp_cc_lift, comp_cc_lift] at e
  exact e

noncomputable def mkNat {A B : InternalCat C} (F G : InternalFunctor A B) (app : A.obj ⟶ B.mor)
    (hd : app ≫ B.dom = F.objMap) (hc : app ≫ B.cod = G.objMap)
    (hn : ∀ (X : C) (x : X ⟶ A.mor),
      (toPre B).cc (x ≫ A.cod ≫ app) (x ≫ F.morMap) (by simp [hd, F.map_cod]) =
      (toPre B).cc (x ≫ G.morMap) (x ≫ A.dom ≫ app) (by simp [hc, G.map_dom])) :
    InternalNatTrans F G where
  app := app
  app_dom := hd
  app_cod := hc
  naturality := by
    have := hn _ (𝟙 A.mor)
    simp only [Pre.cc, toPre, Category.id_comp] at this
    exact this

@[simp] lemma mkNat_app {A B : InternalCat C} (F G : InternalFunctor A B) (app hd hc hn) :
    (mkNat F G app hd hc hn).app = app := rfl

lemma laws_of_faithful (P : Pre C) {I : Type*} (A : I → InternalCat C)
    (fo : ∀ i, P.obj ⟶ (A i).obj) (fm : ∀ i, P.mor ⟶ (A i).mor)
    (hd : ∀ i, fm i ≫ (A i).dom = P.dom ≫ fo i) (hc : ∀ i, fm i ≫ (A i).cod = P.cod ≫ fo i)
    (hi : ∀ i, P.id ≫ fm i = fo i ≫ (A i).id)
    (hcomp : ∀ i (X : C) (f g : X ⟶ P.mor) (w : f ≫ P.dom = g ≫ P.cod),
      P.cc f g w ≫ fm i = (toPre (A i)).cc (f ≫ fm i) (g ≫ fm i) (by
        simp only [toPre_dom, toPre_cod, Category.assoc, hd, hc]
        rw [← Category.assoc, w, Category.assoc]))
    (mono : ∀ (X : C) (a b : X ⟶ P.mor), a ≫ P.dom = b ≫ P.dom → a ≫ P.cod = b ≫ P.cod →
      (∀ i, a ≫ fm i = b ≫ fm i) → a = b) :
    P.LU ∧ P.RU ∧ P.AS := by
  refine ⟨?_, ?_, ?_⟩
  · intro X f
    apply mono
    · simp
    · simp
    · intro i
      rw [hcomp]
      have e : (f ≫ P.cod ≫ P.id) ≫ fm i = (f ≫ fm i) ≫ (A i).cod ≫ (A i).id := by
        simp only [Category.assoc, hi]; rw [← Category.assoc (fm i), hc, Category.assoc]
      rw [Pre.cc_congr _ _ e rfl]
      exact cat_lu (A i) X (f ≫ fm i)
  · intro X f
    apply mono
    · simp
    · simp
    · intro i
      rw [hcomp]
      have e : (f ≫ P.dom ≫ P.id) ≫ fm i = (f ≫ fm i) ≫ (A i).dom ≫ (A i).id := by
        simp only [Category.assoc, hi]; rw [← Category.assoc (fm i), hd, Category.assoc]
      rw [Pre.cc_congr _ _ rfl e]
      exact cat_ru (A i) X (f ≫ fm i)
  · intro X f g h w1 w3
    apply mono
    · simp
    · simp
    · intro i
      exact (hcomp i X _ h _).trans ((Pre.cc_congr _ _ (hcomp i X f g w1) rfl).trans
        ((cat_as (A i) X _ _ _ _ _).trans ((Pre.cc_congr _ _ rfl (hcomp i X g h w3)).symm.trans
          (hcomp i X f _ _).symm)))

@[simp] lemma cat_id_dom_assoc (P : InternalCat C) {Y : C} (k : P.obj ⟶ Y) :
    P.id ≫ P.dom ≫ k = k := by rw [← Category.assoc, P.id_dom, Category.id_comp]
@[simp] lemma cat_id_cod_assoc (P : InternalCat C) {Y : C} (k : P.obj ⟶ Y) :
    P.id ≫ P.cod ≫ k = k := by rw [← Category.assoc, P.id_cod, Category.id_comp]
@[simp] lemma cat_id_dom (P : InternalCat C) : P.id ≫ P.dom = 𝟙 _ := P.id_dom
@[simp] lemma cat_id_cod (P : InternalCat C) : P.id ≫ P.cod = 𝟙 _ := P.id_cod

@[simp] lemma cat_cc_dom (P : InternalCat C) {X : C} (f g : X ⟶ P.mor) (w) :
    (toPre P).cc f g w ≫ P.dom = g ≫ P.dom := Pre.cc_dom _ _ _ _
@[simp] lemma cat_cc_cod (P : InternalCat C) {X : C} (f g : X ⟶ P.mor) (w) :
    (toPre P).cc f g w ≫ P.cod = f ≫ P.cod := Pre.cc_cod _ _ _ _
@[simp] lemma cat_cc_dom_assoc (P : InternalCat C) {X Y : C} (f g : X ⟶ P.mor) (w)
    (k : P.obj ⟶ Y) : (toPre P).cc f g w ≫ P.dom ≫ k = g ≫ P.dom ≫ k :=
  Pre.cc_dom_assoc _ _ _ _ _
@[simp] lemma cat_cc_cod_assoc (P : InternalCat C) {X Y : C} (f g : X ⟶ P.mor) (w)
    (k : P.obj ⟶ Y) : (toPre P).cc f g w ≫ P.cod ≫ k = f ≫ P.cod ≫ k :=
  Pre.cc_cod_assoc _ _ _ _ _

@[simp] lemma disc_obj (X : C) : (discreteInternalCat X).obj = X := rfl
@[simp] lemma disc_mor (X : C) : (discreteInternalCat X).mor = X := rfl
@[simp] lemma disc_dom (X : C) : (discreteInternalCat X).dom = 𝟙 X := rfl
@[simp] lemma disc_cod (X : C) : (discreteInternalCat X).cod = 𝟙 X := rfl
@[simp] lemma disc_id (X : C) : (discreteInternalCat X).id = 𝟙 X := rfl
@[simp] lemma disc_comp (X : C) :
    (discreteInternalCat X).comp = pullback.fst (𝟙 X) (𝟙 X) := rfl
@[simp] lemma comp_objMap {A B D : InternalCat C} (F : InternalFunctor A B)
    (G : InternalFunctor B D) : (F.comp G).objMap = F.objMap ≫ G.objMap := rfl
@[simp] lemma comp_morMap {A B D : InternalCat C} (F : InternalFunctor A B)
    (G : InternalFunctor B D) : (F.comp G).morMap = F.morMap ≫ G.morMap := rfl
@[simp] lemma dfun_objMap {X Y : C} (f : X ⟶ Y) : (discreteInternalFunctor f).objMap = f := rfl
@[simp] lemma dfun_morMap {X Y : C} (f : X ⟶ Y) : (discreteInternalFunctor f).morMap = f := rfl

lemma cc_diag (P : InternalCat C) {X : C} (y : X ⟶ P.obj) :
    (toPre P).cc (y ≫ P.id) (y ≫ P.id) (by simp) = y ≫ P.id := by
  have := cat_lu P X (y ≫ P.id)
  simp only [Category.assoc, cat_id_cod_assoc] at this
  exact this

lemma disc_cc (W : C) {X : C} (g : X ⟶ (discreteInternalCat W).mor) (w) : (toPre (discreteInternalCat W)).cc g g w = g := by
  simp only [Pre.cc, toPre, disc_comp]
  exact pullback.lift_fst _ _ _

noncomputable def constFun (P : InternalCat C) {W : C} (m : W ⟶ P.obj) :
    InternalFunctor (discreteInternalCat W) P :=
  mkFun _ _ m (m ≫ P.id) (by simp) (by simp) (by simp) (by
    intro X f g w
    have hg : g = f := by
      have h2 := w.symm
      simp only [disc_dom, disc_cod] at h2
      exact (Category.comp_id g).symm.trans (h2.trans (Category.comp_id f))
    subst hg
    rw [disc_cc]
    exact (Pre.cc_congr _ _ (Category.assoc g m P.id).symm (Category.assoc g m P.id).symm).trans
      ((cc_diag P (g ≫ m)).trans (Category.assoc g m P.id)))

lemma constFun_comp (P : InternalCat C) {W Y : C} (m : W ⟶ P.obj)
    (π : InternalFunctor P (discreteInternalCat Y)) :
    (constFun P m).comp π = discreteInternalFunctor (m ≫ π.objMap) := by
  apply fun_ext
  · rfl
  · show (m ≫ P.id) ≫ π.morMap = m ≫ π.objMap
    rw [Category.assoc, π.map_id]
    exact congrArg (m ≫ ·) (Category.comp_id π.objMap)

theorem part5a : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (J : Type v) (X : J → C),
      (∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (discreteInternalCat (X j))),
        ∀ Y : InternalCat C, ∀ F : ∀ j : J, InternalFunctor Y (discreteInternalCat (X j)),
          ∃! H : InternalFunctor Y P, ∀ j : J, H.comp (π j) = F j) →
      Nonempty (LimitCone (Discrete.functor X)) := by
  intro C _ _ J X ⟨P, π, h⟩
  let L : ∀ s : Fan X, InternalFunctor (discreteInternalCat s.pt) P := fun s =>
    (h (discreteInternalCat s.pt) (fun j => discreteInternalFunctor (s.proj j))).exists.choose
  have hL : ∀ s : Fan X, ∀ j, (L s).comp (π j) = discreteInternalFunctor (s.proj j) := fun s =>
    (h (discreteInternalCat s.pt) (fun j => discreteInternalFunctor (s.proj j))).exists.choose_spec
  refine ⟨⟨Fan.mk P.obj (fun j => (π j).objMap), Fan.IsLimit.mk _ (fun s => (L s).objMap) ?_ ?_⟩⟩
  · intro s j
    exact congrArg InternalFunctor.objMap (hL s j)
  · intro s m hm
    have hc : ∀ j, (constFun P m).comp (π j) = discreteInternalFunctor (s.proj j) := by
      intro j
      rw [constFun_comp]
      exact congrArg discreteInternalFunctor (hm j)
    have := (h (discreteInternalCat s.pt) (fun j => discreteInternalFunctor (s.proj j))).unique
      hc (hL s)
    exact congrArg InternalFunctor.objMap this

theorem part5b : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] {X Y : C} (f g : X ⟶ Y),
      (∃ (E : InternalCat C) (ι : InternalFunctor E (discreteInternalCat X)),
        ι.comp (discreteInternalFunctor f) = ι.comp (discreteInternalFunctor g) ∧
        ∀ Z : InternalCat C, ∀ K : InternalFunctor Z (discreteInternalCat X),
          K.comp (discreteInternalFunctor f) = K.comp (discreteInternalFunctor g) →
          ∃! H : InternalFunctor Z E, H.comp ι = K) →
      HasEqualizer f g := by
  intro C _ _ X Y f g ⟨E, ι, hι, h⟩
  have hw : ι.objMap ≫ f = ι.objMap ≫ g := by
    simpa using congrArg InternalFunctor.objMap hι
  have hK : ∀ s : Fork f g, (discreteInternalFunctor s.ι).comp (discreteInternalFunctor f) =
      (discreteInternalFunctor s.ι).comp (discreteInternalFunctor g) := by
    intro s
    apply fun_ext <;> simpa using s.condition
  let L : ∀ s : Fork f g, InternalFunctor (discreteInternalCat s.pt) E := fun s =>
    (h _ (discreteInternalFunctor s.ι) (hK s)).exists.choose
  have hL : ∀ s : Fork f g, (L s).comp ι = discreteInternalFunctor s.ι := fun s =>
    (h _ (discreteInternalFunctor s.ι) (hK s)).exists.choose_spec
  refine HasLimit.mk ⟨Fork.ofι ι.objMap hw, Fork.IsLimit.mk _ (fun s => (L s).objMap) ?_ ?_⟩
  · intro s
    exact congrArg InternalFunctor.objMap (hL s)
  · intro s m hm
    have hc : (constFun E m).comp ι = discreteInternalFunctor s.ι := by
      rw [constFun_comp]
      exact congrArg discreteInternalFunctor hm
    exact congrArg InternalFunctor.objMap ((h _ (discreteInternalFunctor s.ι) (hK s)).unique hc (hL s))

section prod
variable {J : Type v} [HasLimitsOfShape (Discrete J) C] (A : J → InternalCat C)

noncomputable abbrev prodDom : ∏ᶜ (fun j => (A j).mor) ⟶ ∏ᶜ (fun j => (A j).obj) :=
  Limits.Pi.map (fun j => (A j).dom)
noncomputable abbrev prodCod : ∏ᶜ (fun j => (A j).mor) ⟶ ∏ᶜ (fun j => (A j).obj) :=
  Limits.Pi.map (fun j => (A j).cod)

lemma prod_w (j : J) :
    (pullback.fst (prodDom A) (prodCod A) ≫ Pi.π (fun j => (A j).mor) j) ≫ (A j).dom =
    (pullback.snd (prodDom A) (prodCod A) ≫ Pi.π (fun j => (A j).mor) j) ≫ (A j).cod := by
  simp only [Category.assoc]
  rw [← Limits.Pi.map_π (fun j => (A j).dom), ← Limits.Pi.map_π (fun j => (A j).cod)]
  exact pullback.condition_assoc _

noncomputable abbrev prodPre : Pre C where
  obj := ∏ᶜ (fun j => (A j).obj)
  mor := ∏ᶜ (fun j => (A j).mor)
  dom := prodDom A
  cod := prodCod A
  id := Limits.Pi.map (fun j => (A j).id)
  comp := Pi.lift (fun j => (toPre (A j)).cc
    (pullback.fst (prodDom A) (prodCod A) ≫ Pi.π (fun j => (A j).mor) j)
    (pullback.snd (prodDom A) (prodCod A) ≫ Pi.π (fun j => (A j).mor) j) (prod_w A j))
  id_dom := by
    apply Pi.hom_ext; intro j; simp [prodDom]
  id_cod := by
    apply Pi.hom_ext; intro j; simp [prodCod]
  comp_dom := by
    apply Pi.hom_ext; intro j
    simp only [prodDom, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
    exact ((toPre (A j)).cc_dom _ _ _).trans (Category.assoc _ _ _)
  comp_cod := by
    apply Pi.hom_ext; intro j
    simp only [prodCod, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
    exact ((toPre (A j)).cc_cod _ _ _).trans (Category.assoc _ _ _)

lemma prod_cc (j : J) {X : C} (f g : X ⟶ (prodPre A).mor) (w) :
    (prodPre A).cc f g w ≫ Pi.π _ j = (toPre (A j)).cc (f ≫ Pi.π _ j) (g ≫ Pi.π _ j) (by
      have := congrArg (· ≫ Pi.π (fun j => (A j).obj) j) w
      simpa [prodPre, prodDom, prodCod] using this) := by
  simp only [Pre.cc, Category.assoc]
  erw [Pi.lift_π]
  rw [comp_cc_lift]
  simp

lemma prod_laws : (prodPre A).LU ∧ (prodPre A).RU ∧ (prodPre A).AS :=
  laws_of_faithful (prodPre A) A (fun j => Pi.π _ j) (fun j => Pi.π _ j)
    (fun j => by simp [prodPre, prodDom]) (fun j => by simp [prodPre, prodCod])
    (fun j => by simp [prodPre])
    (fun j X f g w => prod_cc A j f g w)
    (fun X a b _ _ h => Pi.hom_ext _ _ h)

noncomputable abbrev prodCat : InternalCat C :=
  (prodPre A).toCat (prod_laws A).1 (prod_laws A).2.1 (prod_laws A).2.2

noncomputable def prodπ (j : J) : InternalFunctor (prodCat A) (A j) :=
  mkFun _ _ (Pi.π _ j) (Pi.π _ j) (by simp [prodCat, Pre.toCat, prodPre, prodDom, prodCod])
    (by simp [prodCat, Pre.toCat, prodPre, prodDom, prodCod]) (by simp [prodCat, Pre.toCat, prodPre, prodDom, prodCod])
    (fun X f g w => (prod_cc A j f g w).symm)

end prod

theorem part1 : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (J : Type v)
      [HasLimitsOfShape (Discrete J) C] (A : J → InternalCat C),
      ∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (A j)),
        ∀ X : InternalCat C,
          (∀ F : ∀ j : J, InternalFunctor X (A j),
            ∃! H : InternalFunctor X P, ∀ j : J, H.comp (π j) = F j) ∧
          (∀ (H₁ H₂ : InternalFunctor X P)
            (α : ∀ j : J, InternalNatTrans (H₁.comp (π j)) (H₂.comp (π j))),
            ∃! β : InternalNatTrans H₁ H₂, ∀ j : J, β.whiskerRight (π j) = α j) := by
  intro C _ _ J _ A
  refine ⟨prodCat A, prodπ A, fun X => ⟨fun F => ?_, fun H₁ H₂ α => ?_⟩⟩
  · let H : InternalFunctor X (prodCat A) :=
      mkFun _ _ (Pi.lift (fun j => (F j).objMap)) (Pi.lift (fun j => (F j).morMap))
        (by
          apply Pi.hom_ext; intro j
          simp [prodCat, Pre.toCat, prodPre, (F j).map_dom])
        (by
          apply Pi.hom_ext; intro j
          simp [prodCat, Pre.toCat, prodPre, (F j).map_cod])
        (by
          apply Pi.hom_ext; intro j
          simp [prodCat, Pre.toCat, prodPre, (F j).map_id])
        (by
          intro Y f g w
          apply Pi.hom_ext; intro j
          refine (prod_cc A j _ _ _).trans ?_
          have e : ((toPre X).cc f g w ≫ Pi.lift fun j => (F j).morMap) ≫
              Pi.π (fun j => (A j).mor) j = (toPre X).cc f g w ≫ (F j).morMap := by
            rw [Category.assoc, Pi.lift_π]
          rw [e, fun_cc]
          exact Pre.cc_congr _ _ (by simp) (by simp))
    refine ⟨H, fun j => fun_ext (Pi.lift_π _ _) (Pi.lift_π _ _), ?_⟩
    intro H' hH'
    apply fun_ext
    · apply Pi.hom_ext; intro j
      have := congrArg InternalFunctor.objMap (hH' j)
      simp only [comp_objMap] at this
      exact this.trans (Pi.lift_π (fun j => (F j).objMap) j).symm
    · apply Pi.hom_ext; intro j
      have := congrArg InternalFunctor.morMap (hH' j)
      simp only [comp_morMap] at this
      exact this.trans (Pi.lift_π (fun j => (F j).morMap) j).symm
  · let β : InternalNatTrans H₁ H₂ :=
      mkNat H₁ H₂ (Pi.lift (fun j => (α j).app))
        (by
          apply Pi.hom_ext; intro j
          have := (α j).app_dom
          simp only [comp_objMap] at this
          simpa [prodCat, Pre.toCat, prodPre, prodπ, prodDom, prodCod] using this)
        (by
          apply Pi.hom_ext; intro j
          have := (α j).app_cod
          simp only [comp_objMap] at this
          simpa [prodCat, Pre.toCat, prodPre, prodπ, prodDom, prodCod] using this)
        (by
          intro Y x
          apply Pi.hom_ext; intro j
          refine (prod_cc A j _ _ _).trans ?_
          refine Eq.trans ?_ ((prod_cc A j _ _ _).symm)
          exact (Pre.cc_congr _ _ (by simp) (by simp [prodπ])).trans
            ((nat_cc (α j) x).trans (Pre.cc_congr _ _ (by simp [prodπ]) (by simp))))
    refine ⟨β, fun j => nat_ext (Pi.lift_π _ _), ?_⟩
    intro β' hβ'
    apply nat_ext
    apply Pi.hom_ext; intro j
    have := congrArg InternalNatTrans.app (hβ' j)
    exact this.trans (Pi.lift_π (fun j => (α j).app) j).symm

section eqz
variable [HasEqualizers C] {A B : InternalCat C} (F G : InternalFunctor A B)

noncomputable abbrev eqιo : equalizer F.objMap G.objMap ⟶ A.obj := equalizer.ι F.objMap G.objMap
noncomputable abbrev eqιm : equalizer F.morMap G.morMap ⟶ A.mor := equalizer.ι F.morMap G.morMap

lemma eqm_cond : eqιm F G ≫ F.morMap = eqιm F G ≫ G.morMap := equalizer.condition _ _
lemma eqo_cond : eqιo F G ≫ F.objMap = eqιo F G ≫ G.objMap := equalizer.condition _ _

noncomputable def eqDom : equalizer F.morMap G.morMap ⟶ equalizer F.objMap G.objMap :=
  equalizer.lift (eqιm F G ≫ A.dom) (by
    rw [Category.assoc, ← F.map_dom, ← Category.assoc, eqm_cond, Category.assoc, G.map_dom,
      Category.assoc])
noncomputable def eqCod : equalizer F.morMap G.morMap ⟶ equalizer F.objMap G.objMap :=
  equalizer.lift (eqιm F G ≫ A.cod) (by
    rw [Category.assoc, ← F.map_cod, ← Category.assoc, eqm_cond, Category.assoc, G.map_cod,
      Category.assoc])
noncomputable def eqId : equalizer F.objMap G.objMap ⟶ equalizer F.morMap G.morMap :=
  equalizer.lift (eqιo F G ≫ A.id) (by
    simp only [Category.assoc]
    rw [F.map_id, ← Category.assoc, eqo_cond, Category.assoc, G.map_id])

@[simp] lemma eqDom_ι : eqDom F G ≫ eqιo F G = eqιm F G ≫ A.dom := equalizer.lift_ι _ _
@[simp] lemma eqCod_ι : eqCod F G ≫ eqιo F G = eqιm F G ≫ A.cod := equalizer.lift_ι _ _
@[simp] lemma eqId_ι : eqId F G ≫ eqιm F G = eqιo F G ≫ A.id := equalizer.lift_ι _ _
@[simp] lemma eqDom_ι_assoc {Y : C} (k : A.obj ⟶ Y) :
    eqDom F G ≫ eqιo F G ≫ k = eqιm F G ≫ A.dom ≫ k := by
  rw [← Category.assoc, eqDom_ι, Category.assoc]
@[simp] lemma eqCod_ι_assoc {Y : C} (k : A.obj ⟶ Y) :
    eqCod F G ≫ eqιo F G ≫ k = eqιm F G ≫ A.cod ≫ k := by
  rw [← Category.assoc, eqCod_ι, Category.assoc]
@[simp] lemma eqId_ι_assoc {Y : C} (k : A.mor ⟶ Y) :
    eqId F G ≫ eqιm F G ≫ k = eqιo F G ≫ A.id ≫ k := by
  rw [← Category.assoc, eqId_ι, Category.assoc]

lemma eq_w : (pullback.fst (eqDom F G) (eqCod F G) ≫ eqιm F G) ≫ A.dom =
    (pullback.snd (eqDom F G) (eqCod F G) ≫ eqιm F G) ≫ A.cod := by
  rw [Category.assoc, Category.assoc, ← eqDom_ι, ← eqCod_ι, pullback.condition_assoc]

lemma cc_FG {X : C} (f g : X ⟶ A.mor) (w) (hf : f ≫ F.morMap = f ≫ G.morMap)
    (hg : g ≫ F.morMap = g ≫ G.morMap) :
    (toPre A).cc f g w ≫ F.morMap = (toPre A).cc f g w ≫ G.morMap := by
  rw [fun_cc, fun_cc]
  exact Pre.cc_congr _ _ hf hg

noncomputable abbrev eqPre : Pre C where
  obj := equalizer F.objMap G.objMap
  mor := equalizer F.morMap G.morMap
  dom := eqDom F G
  cod := eqCod F G
  id := eqId F G
  comp := equalizer.lift ((toPre A).cc _ _ (eq_w F G)) (cc_FG F G _ _ _
    (by rw [Category.assoc, Category.assoc, eqm_cond]) (by rw [Category.assoc, Category.assoc, eqm_cond]))
  id_dom := by
    apply equalizer.hom_ext; simp
  id_cod := by
    apply equalizer.hom_ext; simp
  comp_dom := by
    apply equalizer.hom_ext
    simp only [Category.assoc, eqDom_ι]
    erw [equalizer.lift_ι_assoc]
    exact ((toPre A).cc_dom _ _ _).trans (Category.assoc _ _ _)
  comp_cod := by
    apply equalizer.hom_ext
    simp only [Category.assoc, eqCod_ι]
    erw [equalizer.lift_ι_assoc]
    exact ((toPre A).cc_cod _ _ _).trans (Category.assoc _ _ _)

lemma eq_cc {X : C} (f g : X ⟶ (eqPre F G).mor) (w) :
    (eqPre F G).cc f g w ≫ eqιm F G = (toPre A).cc (f ≫ eqιm F G) (g ≫ eqιm F G) (by
      have := congrArg (· ≫ eqιo F G) w
      simpa using this) := by
  simp only [Pre.cc, Category.assoc]
  erw [equalizer.lift_ι]
  rw [comp_cc_lift]
  simp

lemma eq_laws : (eqPre F G).LU ∧ (eqPre F G).RU ∧ (eqPre F G).AS :=
  laws_of_faithful (eqPre F G) (fun _ : Unit => A) (fun _ => eqιo F G) (fun _ => eqιm F G)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ X f g w => eq_cc F G f g w)
    (fun X a b _ _ h => equalizer.hom_ext (h ()))

noncomputable abbrev eqCat : InternalCat C :=
  (eqPre F G).toCat (eq_laws F G).1 (eq_laws F G).2.1 (eq_laws F G).2.2

noncomputable def eqι : InternalFunctor (eqCat F G) A :=
  mkFun _ _ (eqιo F G) (eqιm F G) (by simp) (by simp) (by simp)
    (fun X f g w => (eq_cc F G f g w).symm)

end eqz

theorem part2 : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] [HasEqualizers C]
      {A B : InternalCat C} (F G : InternalFunctor A B),
      ∃ (E : InternalCat C) (ι : InternalFunctor E A),
        ι.comp F = ι.comp G ∧
        ∀ X : InternalCat C,
          (∀ K : InternalFunctor X A, K.comp F = K.comp G →
            ∃! H : InternalFunctor X E, H.comp ι = K) ∧
          (∀ (H₁ H₂ : InternalFunctor X E)
            (β : InternalNatTrans (H₁.comp ι) (H₂.comp ι)),
            β.app ≫ F.morMap = β.app ≫ G.morMap →
            ∃! α : InternalNatTrans H₁ H₂, α.whiskerRight ι = β) := by
  intro C _ _ _ A B F G
  refine ⟨eqCat F G, eqι F G, fun_ext (eqo_cond F G) (eqm_cond F G), fun X => ⟨?_, ?_⟩⟩
  · intro K hK
    have hko : K.objMap ≫ F.objMap = K.objMap ≫ G.objMap := congrArg InternalFunctor.objMap hK
    have hkm : K.morMap ≫ F.morMap = K.morMap ≫ G.morMap := congrArg InternalFunctor.morMap hK
    let H : InternalFunctor X (eqCat F G) :=
      mkFun _ _ (equalizer.lift K.objMap hko) (equalizer.lift K.morMap hkm)
        (by apply equalizer.hom_ext; simp [K.map_dom])
        (by apply equalizer.hom_ext; simp [K.map_cod])
        (by apply equalizer.hom_ext; simp [K.map_id])
        (by
          intro Y f g w
          apply equalizer.hom_ext
          refine (eq_cc F G _ _ _).trans ?_
          have e : ((toPre X).cc f g w ≫ equalizer.lift K.morMap hkm) ≫ eqιm F G =
              (toPre X).cc f g w ≫ K.morMap := by
            rw [Category.assoc, equalizer.lift_ι]
          rw [e, fun_cc]
          exact Pre.cc_congr _ _ (by simp) (by simp))
    refine ⟨H, fun_ext (equalizer.lift_ι _ _) (equalizer.lift_ι _ _), ?_⟩
    intro H' hH'
    apply fun_ext
    · apply equalizer.hom_ext
      exact (congrArg InternalFunctor.objMap hH').trans (equalizer.lift_ι _ _).symm
    · apply equalizer.hom_ext
      exact (congrArg InternalFunctor.morMap hH').trans (equalizer.lift_ι _ _).symm
  · intro H₁ H₂ β hβ
    let α : InternalNatTrans H₁ H₂ :=
      mkNat H₁ H₂ (equalizer.lift β.app hβ)
        (by
          apply equalizer.hom_ext
          have := β.app_dom
          simp only [comp_objMap] at this
          simpa [eqι] using this)
        (by
          apply equalizer.hom_ext
          have := β.app_cod
          simp only [comp_objMap] at this
          simpa [eqι] using this)
        (by
          intro Y x
          apply equalizer.hom_ext
          refine (eq_cc F G _ _ _).trans ?_
          refine Eq.trans ?_ ((eq_cc F G _ _ _).symm)
          exact (Pre.cc_congr _ _ (by simp) (by simp [eqι])).trans
            ((nat_cc β x).trans (Pre.cc_congr _ _ (by simp [eqι]) (by simp))))
    refine ⟨α, nat_ext (equalizer.lift_ι _ _), ?_⟩
    intro α' hα'
    apply nat_ext
    apply equalizer.hom_ext
    exact (congrArg InternalNatTrans.app hα').trans (equalizer.lift_ι _ _).symm

section arrow
variable (A : InternalCat C)

noncomputable abbrev arMor : C := pullback A.comp A.comp
noncomputable def arDom : arMor A ⟶ A.mor := pullback.fst A.comp A.comp ≫ pullback.snd A.dom A.cod
noncomputable def arCod : arMor A ⟶ A.mor := pullback.snd A.comp A.comp ≫ pullback.fst A.dom A.cod
noncomputable def d0m : arMor A ⟶ A.mor := pullback.snd A.comp A.comp ≫ pullback.snd A.dom A.cod
noncomputable def d1m : arMor A ⟶ A.mor := pullback.fst A.comp A.comp ≫ pullback.fst A.dom A.cod

variable {A}

noncomputable def mkSq {X : C} (f1 a b f0 : X ⟶ A.mor) (h1 : f1 ≫ A.dom = a ≫ A.cod)
    (h2 : b ≫ A.dom = f0 ≫ A.cod) (hsq : (toPre A).cc f1 a h1 = (toPre A).cc b f0 h2) :
    X ⟶ arMor A :=
  pullback.lift (pullback.lift f1 a h1) (pullback.lift b f0 h2) (by
    simp only [Pre.cc] at hsq; exact hsq)

section
variable {X : C} (f1 a b f0 : X ⟶ A.mor) (h1 h2 hsq)
@[simp] lemma mkSq_arDom : mkSq f1 a b f0 h1 h2 hsq ≫ arDom A = a := by
  simp only [mkSq, arDom]; erw [pullback.lift_fst_assoc, pullback.lift_snd]
@[simp] lemma mkSq_arCod : mkSq f1 a b f0 h1 h2 hsq ≫ arCod A = b := by
  simp only [mkSq, arCod]; erw [pullback.lift_snd_assoc, pullback.lift_fst]
@[simp] lemma mkSq_d0m : mkSq f1 a b f0 h1 h2 hsq ≫ d0m A = f0 := by
  simp only [mkSq, d0m]; erw [pullback.lift_snd_assoc, pullback.lift_snd]
@[simp] lemma mkSq_d1m : mkSq f1 a b f0 h1 h2 hsq ≫ d1m A = f1 := by
  simp only [mkSq, d1m]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
@[simp] lemma mkSq_arDom_assoc {Y : C} (k : A.mor ⟶ Y) :
    mkSq f1 a b f0 h1 h2 hsq ≫ arDom A ≫ k = a ≫ k := by
  rw [← Category.assoc, mkSq_arDom]
@[simp] lemma mkSq_arCod_assoc {Y : C} (k : A.mor ⟶ Y) :
    mkSq f1 a b f0 h1 h2 hsq ≫ arCod A ≫ k = b ≫ k := by
  rw [← Category.assoc, mkSq_arCod]
@[simp] lemma mkSq_d0m_assoc {Y : C} (k : A.mor ⟶ Y) :
    mkSq f1 a b f0 h1 h2 hsq ≫ d0m A ≫ k = f0 ≫ k := by
  rw [← Category.assoc, mkSq_d0m]
@[simp] lemma mkSq_d1m_assoc {Y : C} (k : A.mor ⟶ Y) :
    mkSq f1 a b f0 h1 h2 hsq ≫ d1m A ≫ k = f1 ≫ k := by
  rw [← Category.assoc, mkSq_d1m]
end

lemma ar_ext {X : C} (s t : X ⟶ arMor A) (h1 : s ≫ arDom A = t ≫ arDom A)
    (h2 : s ≫ arCod A = t ≫ arCod A) (h3 : s ≫ d0m A = t ≫ d0m A)
    (h4 : s ≫ d1m A = t ≫ d1m A) : s = t := by
  simp only [arDom, arCod, d0m, d1m] at h1 h2 h3 h4
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; exact h4
    · rw [Category.assoc, Category.assoc]; exact h1
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; exact h2
    · rw [Category.assoc, Category.assoc]; exact h3

variable (A)
lemma ar_w1 : d1m A ≫ A.dom = arDom A ≫ A.cod := by
  simp only [d1m, arDom, Category.assoc]; rw [pullback.condition]
lemma ar_w2 : arCod A ≫ A.dom = d0m A ≫ A.cod := by
  simp only [d0m, arCod, Category.assoc]; rw [pullback.condition]
variable {A}
lemma ar_w1' {X : C} (s : X ⟶ arMor A) : (s ≫ d1m A) ≫ A.dom = (s ≫ arDom A) ≫ A.cod := by
  simp only [Category.assoc, ar_w1]
lemma ar_w2' {X : C} (s : X ⟶ arMor A) : (s ≫ arCod A) ≫ A.dom = (s ≫ d0m A) ≫ A.cod := by
  simp only [Category.assoc, ar_w2]

lemma ar_sq {X : C} (s : X ⟶ arMor A) :
    (toPre A).cc (s ≫ d1m A) (s ≫ arDom A) (ar_w1' s) =
      (toPre A).cc (s ≫ arCod A) (s ≫ d0m A) (ar_w2' s) := by
  have e := congrArg (s ≫ ·) (pullback.condition (f := A.comp) (g := A.comp))
  simp only [Pre.cc]
  have l1 : pullback.lift (s ≫ d1m A) (s ≫ arDom A) (ar_w1' s) =
      s ≫ pullback.fst A.comp A.comp := by
    apply pullback.hom_ext <;> simp [d1m, arDom]
  have l2 : pullback.lift (s ≫ arCod A) (s ≫ d0m A) (ar_w2' s) =
      s ≫ pullback.snd A.comp A.comp := by
    apply pullback.hom_ext <;> simp [arCod, d0m]
  rw [l1, l2, Category.assoc, Category.assoc]
  exact e

variable (A)
lemma d0m_dom : d0m A ≫ A.dom = arDom A ≫ A.dom := by
  have := congrArg (· ≫ A.dom) (ar_sq (𝟙 (arMor A)))
  simp only [cat_cc_dom, Category.id_comp] at this
  exact this.symm
lemma d1m_cod : d1m A ≫ A.cod = arCod A ≫ A.cod := by
  have := congrArg (· ≫ A.cod) (ar_sq (𝟙 (arMor A)))
  simp only [cat_cc_cod, Category.id_comp] at this
  exact this
variable {A}

noncomputable def sqComp {X : C} (c d : X ⟶ arMor A) (h : c ≫ arDom A = d ≫ arCod A) :
    X ⟶ arMor A :=
  mkSq ((toPre A).cc (c ≫ d1m A) (d ≫ d1m A) (by
      simp only [toPre_dom, toPre_cod, Category.assoc]
      rw [ar_w1, reassoc_of% h, d1m_cod]))
    (d ≫ arDom A) (c ≫ arCod A)
    ((toPre A).cc (c ≫ d0m A) (d ≫ d0m A) (by
      simp only [toPre_dom, toPre_cod, Category.assoc]
      rw [d0m_dom, reassoc_of% h, ar_w2]))
    (by simp only [toPre_cod, toPre_dom, cat_cc_dom]; exact ar_w1' d)
    (by simp only [toPre_cod, toPre_dom, cat_cc_cod]; exact ar_w2' c)
    (by
      have wA : (c ≫ d1m A) ≫ A.dom = (d ≫ arCod A) ≫ A.cod := by rw [ar_w1', h]
      have wB : (c ≫ d0m A) ≫ A.dom = (d ≫ d0m A) ≫ A.cod := by
        simp only [Category.assoc]; rw [d0m_dom, reassoc_of% h, ar_w2]
      refine (cat_as A X _ _ _ _ (ar_w1' d)).trans ?_
      refine (Pre.cc_congr _ _ rfl (ar_sq d)).trans ?_
      refine (cat_as A X (c ≫ d1m A) (d ≫ arCod A) (d ≫ d0m A) wA (ar_w2' d)).symm.trans ?_
      refine (Pre.cc_congr _ _ ((Pre.cc_congr _ _ rfl h.symm).trans (ar_sq c)) rfl).trans ?_
      exact cat_as A X (c ≫ arCod A) (c ≫ d0m A) (d ≫ d0m A) (ar_w2' c) wB)

lemma comp_sqComp {X Y : C} (k : Y ⟶ X) (c d : X ⟶ arMor A) (h) :
    k ≫ sqComp c d h = sqComp (k ≫ c) (k ≫ d) (by simp [h]) := by
  apply ar_ext <;> simp [sqComp, Pre.comp_cc]

lemma sqComp_congr {X : C} {c d c' d' : X ⟶ arMor A} (h) (hc : c = c') (hd : d = d') :
    sqComp c d h = sqComp c' d' (by rw [← hc, ← hd]; exact h) := by
  subst hc hd; rfl

@[simp] lemma sqComp_arDom {X : C} (c d : X ⟶ arMor A) (h) :
    sqComp c d h ≫ arDom A = d ≫ arDom A := by simp [sqComp]
@[simp] lemma sqComp_arCod {X : C} (c d : X ⟶ arMor A) (h) :
    sqComp c d h ≫ arCod A = c ≫ arCod A := by simp [sqComp]
@[simp] lemma sqComp_d0m {X : C} (c d : X ⟶ arMor A) (h) :
    sqComp c d h ≫ d0m A = (toPre A).cc (c ≫ d0m A) (d ≫ d0m A) (by
      simp only [toPre_dom, toPre_cod, Category.assoc]
      rw [d0m_dom, reassoc_of% h, ar_w2]) := by simp [sqComp]
@[simp] lemma sqComp_d1m {X : C} (c d : X ⟶ arMor A) (h) :
    sqComp c d h ≫ d1m A = (toPre A).cc (c ≫ d1m A) (d ≫ d1m A) (by
      simp only [toPre_dom, toPre_cod, Category.assoc]
      rw [ar_w1, reassoc_of% h, d1m_cod]) := by simp [sqComp]

variable (A)
noncomputable def arId : A.mor ⟶ arMor A :=
  mkSq (A.cod ≫ A.id) (𝟙 _) (𝟙 _) (A.dom ≫ A.id) (by simp) (by simp)
    ((Pre.cc_congr _ _ (Category.id_comp _).symm rfl).trans ((cat_lu A _ (𝟙 _)).trans
      ((cat_ru A _ (𝟙 _)).symm.trans (Pre.cc_congr _ _ rfl (Category.id_comp _)))))

@[simp] lemma arId_arDom : arId A ≫ arDom A = 𝟙 _ := by simp [arId]
@[simp] lemma arId_arCod : arId A ≫ arCod A = 𝟙 _ := by simp [arId]
@[simp] lemma arId_d0m : arId A ≫ d0m A = A.dom ≫ A.id := by simp [arId]
@[simp] lemma arId_d1m : arId A ≫ d1m A = A.cod ≫ A.id := by simp [arId]

noncomputable abbrev arPre : Pre C where
  obj := A.mor
  mor := arMor A
  dom := arDom A
  cod := arCod A
  id := arId A
  comp := sqComp (pullback.fst (arDom A) (arCod A)) (pullback.snd (arDom A) (arCod A))
    pullback.condition
  id_dom := arId_arDom A
  id_cod := arId_arCod A
  comp_dom := sqComp_arDom _ _ _
  comp_cod := sqComp_arCod _ _ _

lemma ar_cc {X : C} (f g : X ⟶ arMor A) (w) : (arPre A).cc f g w = sqComp f g w := by
  simp only [Pre.cc]
  rw [comp_sqComp]
  exact sqComp_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

lemma ar_laws : (arPre A).LU ∧ (arPre A).RU ∧ (arPre A).AS :=
  laws_of_faithful (arPre A) (fun _ : Bool => A) (fun b => cond b A.cod A.dom)
    (fun b => cond b (d1m A) (d0m A))
    (fun b => by cases b
                 · exact d0m_dom A
                 · exact ar_w1 A)
    (fun b => by cases b
                 · exact (ar_w2 A).symm
                 · exact d1m_cod A)
    (fun b => by cases b <;> simp)
    (fun b X f g w => by
      rw [ar_cc]
      cases b
      · exact sqComp_d0m _ _ _
      · exact sqComp_d1m _ _ _)
    (fun X a b h1 h2 h => ar_ext a b h1 h2 (h false) (h true))

noncomputable abbrev arCat : InternalCat C :=
  (arPre A).toCat (ar_laws A).1 (ar_laws A).2.1 (ar_laws A).2.2

@[simp] lemma arCat_obj : (arCat A).obj = A.mor := rfl
@[simp] lemma arCat_dom : (arCat A).dom = arDom A := rfl
@[simp] lemma arCat_cod : (arCat A).cod = arCod A := rfl
@[simp] lemma arCat_id : (arCat A).id = arId A := rfl

lemma arCat_cc {X : C} (f g : X ⟶ arMor A) (w) : (toPre (arCat A)).cc f g w = sqComp f g w :=
  ar_cc A f g w

noncomputable def ard0 : InternalFunctor (arCat A) A :=
  mkFun _ _ A.dom (d0m A) (d0m_dom A) (ar_w2 A).symm (arId_d0m A)
    (fun X f g w => ((arCat_cc A f g w).symm ▸ sqComp_d0m f g w).symm)

noncomputable def ard1 : InternalFunctor (arCat A) A :=
  mkFun _ _ A.cod (d1m A) (ar_w1 A) (d1m_cod A) (arId_d1m A)
    (fun X f g w => ((arCat_cc A f g w).symm ▸ sqComp_d1m f g w).symm)

@[simp] lemma ard0_objMap : (ard0 A).objMap = A.dom := rfl
@[simp] lemma ard0_morMap : (ard0 A).morMap = d0m A := rfl
@[simp] lemma ard1_objMap : (ard1 A).objMap = A.cod := rfl
@[simp] lemma ard1_morMap : (ard1 A).morMap = d1m A := rfl

noncomputable def arev : InternalNatTrans (ard0 A) (ard1 A) :=
  mkNat _ _ (𝟙 A.mor) (Category.id_comp _) (Category.id_comp _) (fun X x =>
    (Pre.cc_congr _ _ (by simp) rfl).trans ((ar_sq x).symm.trans
      (Pre.cc_congr _ _ rfl (by simp))))

@[simp] lemma arev_app : (arev A).app = 𝟙 A.mor := rfl

end arrow

lemma vcomp_app {A B : InternalCat C} {F G H : InternalFunctor A B}
    (α : InternalNatTrans F G) (β : InternalNatTrans G H) :
    (α.vcomp β).app = (toPre B).cc β.app α.app (by rw [β.app_dom, α.app_cod]) := rfl

theorem part3 : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (A : InternalCat C),
      ∃ (P : InternalCat C) (d₀ d₁ : InternalFunctor P A) (ev : InternalNatTrans d₀ d₁),
        ∀ X : InternalCat C,
          (∀ (F G : InternalFunctor X A) (γ : InternalNatTrans F G),
            ∃! H : InternalFunctor X P,
              H.comp d₀ = F ∧ H.comp d₁ = G ∧ (ev.whiskerLeft H).app = γ.app) ∧
          (∀ (H₁ H₂ : InternalFunctor X P)
            (α₀ : InternalNatTrans (H₁.comp d₀) (H₂.comp d₀))
            (α₁ : InternalNatTrans (H₁.comp d₁) (H₂.comp d₁)),
            (ev.whiskerLeft H₁).vcomp α₁ = α₀.vcomp (ev.whiskerLeft H₂) →
            ∃! α : InternalNatTrans H₁ H₂,
              α.whiskerRight d₀ = α₀ ∧ α.whiskerRight d₁ = α₁) := by
  intro C _ _ A
  refine ⟨arCat A, ard0 A, ard1 A, arev A, fun X => ⟨?_, ?_⟩⟩
  · intro F G γ
    have h1 : G.morMap ≫ A.dom = (X.dom ≫ γ.app) ≫ A.cod := by
      rw [G.map_dom, Category.assoc, γ.app_cod]
    have h2 : (X.cod ≫ γ.app) ≫ A.dom = F.morMap ≫ A.cod := by
      rw [Category.assoc, γ.app_dom, F.map_cod]
    have hsq : (toPre A).cc G.morMap (X.dom ≫ γ.app) h1 =
        (toPre A).cc (X.cod ≫ γ.app) F.morMap h2 := γ.naturality.symm
    let M := mkSq G.morMap (X.dom ≫ γ.app) (X.cod ≫ γ.app) F.morMap h1 h2 hsq
    let H : InternalFunctor X (arCat A) :=
      mkFun _ _ γ.app M (by simp [M]) (by simp [M])
        (by
          apply ar_ext
          · simp [M]
          · simp [M]
          · simp only [M, Category.assoc, mkSq_d0m, arCat_id, arId_d0m]
            rw [F.map_id, ← γ.app_dom, Category.assoc]
          · simp only [M, Category.assoc, mkSq_d1m, arCat_id, arId_d1m]
            rw [G.map_id, ← γ.app_cod, Category.assoc])
        (by
          intro Y f g w
          rw [arCat_cc]
          apply ar_ext
          · simp [M]
          · simp [M]
          · have e : ((toPre X).cc f g w ≫ M) ≫ d0m A = (toPre X).cc f g w ≫ F.morMap := by
              rw [Category.assoc]; simp [M]
            rw [sqComp_d0m, e, fun_cc]
            exact Pre.cc_congr _ _ (by simp [M]) (by simp [M])
          · have e : ((toPre X).cc f g w ≫ M) ≫ d1m A = (toPre X).cc f g w ≫ G.morMap := by
              rw [Category.assoc]; simp [M]
            rw [sqComp_d1m, e, fun_cc]
            exact Pre.cc_congr _ _ (by simp [M]) (by simp [M]))
    refine ⟨H, ⟨fun_ext γ.app_dom (mkSq_d0m _ _ _ _ _ _ _),
      fun_ext γ.app_cod (mkSq_d1m _ _ _ _ _ _ _), Category.comp_id _⟩, ?_⟩
    rintro H' ⟨e0, e1, e2⟩
    have eo : H'.objMap = γ.app := by
      have := e2
      simp only [InternalNatTrans.whiskerLeft, arev_app] at this
      simpa using this
    apply fun_ext eo
    apply ar_ext
    · have := H'.map_dom
      simp only [arCat_dom] at this
      rw [this, eo]; simp [H, M]
    · have := H'.map_cod
      simp only [arCat_cod] at this
      rw [this, eo]; simp [H, M]
    · have := congrArg InternalFunctor.morMap e0
      simp only [comp_morMap, ard0_morMap] at this
      rw [this]; simp [H, M]
    · have := congrArg InternalFunctor.morMap e1
      simp only [comp_morMap, ard1_morMap] at this
      rw [this]; simp [H, M]
  · intro H₁ H₂ α₀ α₁ hc
    have hc' := congrArg InternalNatTrans.app hc
    simp only [vcomp_app] at hc'
    have h1 : α₁.app ≫ A.dom = H₁.objMap ≫ A.cod := α₁.app_dom
    have h2 : H₂.objMap ≫ A.dom = α₀.app ≫ A.cod := α₀.app_cod.symm
    have hsq : (toPre A).cc α₁.app H₁.objMap h1 = (toPre A).cc H₂.objMap α₀.app h2 :=
      (Pre.cc_congr _ _ rfl (by simp [InternalNatTrans.whiskerLeft])).trans (hc'.trans
        (Pre.cc_congr _ _ (by simp [InternalNatTrans.whiskerLeft]) rfl))
    let M := mkSq α₁.app H₁.objMap H₂.objMap α₀.app h1 h2 hsq
    let α : InternalNatTrans H₁ H₂ :=
      mkNat H₁ H₂ M (by simp [M]) (by simp [M])
        (by
          intro Y x
          rw [arCat_cc, arCat_cc]
          apply ar_ext
          · simp only [sqComp_arDom, Category.assoc, mkSq_arDom]
            have := H₁.map_dom
            simp only [arCat_dom] at this
            rw [this]; simp [M]
          · simp only [sqComp_arCod, Category.assoc, mkSq_arCod]
            have := H₂.map_cod
            simp only [arCat_cod] at this
            rw [this]; simp [M]
          · rw [sqComp_d0m, sqComp_d0m]
            exact (Pre.cc_congr _ _ (by simp [M]) (by simp)).trans ((nat_cc α₀ x).trans
              (Pre.cc_congr _ _ (by simp) (by simp [M])))
          · rw [sqComp_d1m, sqComp_d1m]
            exact (Pre.cc_congr _ _ (by simp [M]) (by simp)).trans ((nat_cc α₁ x).trans
              (Pre.cc_congr _ _ (by simp) (by simp [M]))))
    refine ⟨α, ⟨nat_ext (mkSq_d0m _ _ _ _ _ _ _), nat_ext (mkSq_d1m _ _ _ _ _ _ _)⟩, ?_⟩
    rintro α' ⟨e0, e1⟩
    apply nat_ext
    apply ar_ext
    · rw [show (mkNat H₁ H₂ M _ _ _).app = M from rfl, mkSq_arDom]
      exact α'.app_dom
    · rw [show (mkNat H₁ H₂ M _ _ _).app = M from rfl, mkSq_arCod]
      exact α'.app_cod
    · rw [show (mkNat H₁ H₂ M _ _ _).app = M from rfl, mkSq_d0m]
      exact congrArg InternalNatTrans.app e0
    · rw [show (mkNat H₁ H₂ M _ _ _).app = M from rfl, mkSq_d1m]
      exact congrArg InternalNatTrans.app e1

end

section transfer
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {D : Type u} [Category.{v} D] [HasPullbacks D] (Φ : C ⥤ D)
  [PreservesLimitsOfShape WalkingCospan Φ]

@[simp] lemma mapLift_fst {W X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w) :
    Φ.map (pullback.lift a b w) ≫ Φ.map (pullback.fst f g) = Φ.map a := by
  rw [← Φ.map_comp, lf]
@[simp] lemma mapLift_snd {W X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y) (w) :
    Φ.map (pullback.lift a b w) ≫ Φ.map (pullback.snd f g) = Φ.map b := by
  rw [← Φ.map_comp, ls]
@[simp] lemma mapLift_fst_assoc {W X Y Z V : D} {X' Y' Z' : C} {f : X' ⟶ Z'} {g : Y' ⟶ Z'}
    {W' : C} (a : W' ⟶ X') (b : W' ⟶ Y') (w) (k : Φ.obj X' ⟶ V) :
    Φ.map (pullback.lift a b w) ≫ Φ.map (pullback.fst f g) ≫ k = Φ.map a ≫ k := by
  rw [← Category.assoc, mapLift_fst]
@[simp] lemma mapLift_snd_assoc {V : D} {X' Y' Z' : C} {f : X' ⟶ Z'} {g : Y' ⟶ Z'}
    {W' : C} (a : W' ⟶ X') (b : W' ⟶ Y') (w) (k : Φ.obj Y' ⟶ V) :
    Φ.map (pullback.lift a b w) ≫ Φ.map (pullback.snd f g) ≫ k = Φ.map b ≫ k := by
  rw [← Category.assoc, mapLift_snd]
@[simp] lemma pih_fst {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (PreservesPullback.iso Φ f g).hom ≫ pullback.fst _ _ = Φ.map (pullback.fst f g) :=
  PreservesPullback.iso_hom_fst _ _ _
@[simp] lemma pih_snd {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (PreservesPullback.iso Φ f g).hom ≫ pullback.snd _ _ = Φ.map (pullback.snd f g) :=
  PreservesPullback.iso_hom_snd _ _ _
@[simp] lemma pih_fst_assoc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) {V : D} (k : Φ.obj X ⟶ V) :
    (PreservesPullback.iso Φ f g).hom ≫ pullback.fst _ _ ≫ k = Φ.map (pullback.fst f g) ≫ k :=
  PreservesPullback.iso_hom_fst_assoc _ _ _ _
@[simp] lemma pih_snd_assoc {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) {V : D} (k : Φ.obj Y ⟶ V) :
    (PreservesPullback.iso Φ f g).hom ≫ pullback.snd _ _ ≫ k = Φ.map (pullback.snd f g) ≫ k :=
  PreservesPullback.iso_hom_snd_assoc _ _ _ _

lemma liftΦ {W X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (a : W ⟶ X) (b : W ⟶ Y) (w)
    (a' : Φ.obj W ⟶ Φ.obj X) (b' : Φ.obj W ⟶ Φ.obj Y) (ha : a' = Φ.map a) (hb : b' = Φ.map b) (w') :
    pullback.lift a' b' w' ≫ (PreservesPullback.iso Φ f g).inv = Φ.map (pullback.lift a b w) := by
  rw [Iso.comp_inv_eq]
  apply pullback.hom_ext <;> simp [ha, hb]

lemma assoc_helper {P Q : D} {X Y Z : C} (x x' : P ⟶ Q) (i : Q ⟶ Φ.obj X) (c0 : X ⟶ Y)
    (y : P ⟶ Φ.obj Z) (u u' : Z ⟶ X) (hx : x ≫ i = y ≫ Φ.map u) (hx' : x' ≫ i = y ≫ Φ.map u')
    (h : u ≫ c0 = u' ≫ c0) : x ≫ i ≫ Φ.map c0 = x' ≫ i ≫ Φ.map c0 := by
  rw [← Category.assoc, hx, ← Category.assoc, hx', Category.assoc, Category.assoc, ← Φ.map_comp,
    ← Φ.map_comp, h]

noncomputable abbrev mapObj (A : InternalCat C) : InternalCat D where
  obj := Φ.obj A.obj
  mor := Φ.obj A.mor
  dom := Φ.map A.dom
  cod := Φ.map A.cod
  id := Φ.map A.id
  comp := (PreservesPullback.iso Φ A.dom A.cod).inv ≫ Φ.map A.comp
  id_dom := by rw [← Φ.map_comp, A.id_dom, Φ.map_id]
  id_cod := by rw [← Φ.map_comp, A.id_cod, Φ.map_id]
  comp_dom := by
    rw [Category.assoc, ← Φ.map_comp, A.comp_dom, Φ.map_comp,
      PreservesPullback.iso_inv_snd_assoc]
  comp_cod := by
    rw [Category.assoc, ← Φ.map_comp, A.comp_cod, Φ.map_comp,
      PreservesPullback.iso_inv_fst_assoc]
  left_unit := by
    rw [← Category.assoc, liftΦ Φ A.dom A.cod (A.cod ≫ A.id) (𝟙 _) (by simp) _ _ (by simp)
      (by simp), ← Φ.map_comp, A.left_unit, Φ.map_id]
  right_unit := by
    rw [← Category.assoc, liftΦ Φ A.dom A.cod (𝟙 _) (A.dom ≫ A.id) (by simp) _ _ (by simp)
      (by simp), ← Φ.map_comp, A.right_unit, Φ.map_id]
  assoc := by
    let q := pullback.lift (pullback.fst _ _ ≫ (PreservesPullback.iso Φ A.dom A.cod).inv)
      (pullback.snd (pullback.snd (Φ.map A.dom) (Φ.map A.cod) ≫ Φ.map A.dom) (Φ.map A.cod))
      (by
        simp only [Functor.map_comp, Category.assoc, PreservesPullback.iso_inv_snd_assoc]
        exact pullback.condition) ≫
      (PreservesPullback.iso Φ (pullback.snd A.dom A.cod ≫ A.dom) A.cod).inv
    refine assoc_helper Φ _ _ _ _ q _ _ ?_ ?_ A.assoc
    · rw [Iso.comp_inv_eq]
      apply pullback.hom_ext <;> simp [q]
    · rw [Iso.comp_inv_eq]
      apply pullback.hom_ext
      · simp [q]
      · simp only [ls, Category.assoc, pih_snd, mapLift_snd, Functor.map_comp]
        simp only [← Category.assoc]
        refine congrArg (· ≫ Φ.map A.comp) ?_
        rw [Iso.comp_inv_eq]
        apply pullback.hom_ext <;> simp [q]

@[simp] lemma mapObj_obj (A : InternalCat C) : (mapObj Φ A).obj = Φ.obj A.obj := rfl
@[simp] lemma mapObj_mor (A : InternalCat C) : (mapObj Φ A).mor = Φ.obj A.mor := rfl
@[simp] lemma mapObj_dom (A : InternalCat C) : (mapObj Φ A).dom = Φ.map A.dom := rfl
@[simp] lemma mapObj_cod (A : InternalCat C) : (mapObj Φ A).cod = Φ.map A.cod := rfl
@[simp] lemma mapObj_id (A : InternalCat C) : (mapObj Φ A).id = Φ.map A.id := rfl
@[simp] lemma mapObj_comp (A : InternalCat C) :
    (mapObj Φ A).comp = (PreservesPullback.iso Φ A.dom A.cod).inv ≫ Φ.map A.comp := rfl

noncomputable def mapFun {A B : InternalCat C} (F : InternalFunctor A B) :
    InternalFunctor (mapObj Φ A) (mapObj Φ B) where
  objMap := Φ.map F.objMap
  morMap := Φ.map F.morMap
  map_dom := by
    simp only [mapObj_dom]; rw [← Φ.map_comp, F.map_dom, Φ.map_comp]
  map_cod := by
    simp only [mapObj_cod]; rw [← Φ.map_comp, F.map_cod, Φ.map_comp]
  map_id := by
    simp only [mapObj_id]; rw [← Φ.map_comp, F.map_id, Φ.map_comp]
  map_comp := by
    have hm : pullback.map (Φ.map A.dom) (Φ.map A.cod) (Φ.map B.dom) (Φ.map B.cod)
        (Φ.map F.morMap) (Φ.map F.morMap) (Φ.map F.objMap)
        (by rw [← Φ.map_comp, ← Φ.map_comp, F.map_dom])
        (by rw [← Φ.map_comp, ← Φ.map_comp, F.map_cod]) ≫
        (PreservesPullback.iso Φ B.dom B.cod).inv =
        (PreservesPullback.iso Φ A.dom A.cod).inv ≫
          Φ.map (pullback.map A.dom A.cod B.dom B.cod F.morMap F.morMap F.objMap
            F.map_dom.symm F.map_cod.symm) := by
      rw [Iso.comp_inv_eq]
      apply pullback.hom_ext <;> simp [pullback.map]
    simp only [mapObj_comp, mapObj_dom, mapObj_cod]
    rw [← Category.assoc, hm, Category.assoc, ← Φ.map_comp, F.map_comp, Φ.map_comp,
      Category.assoc]

@[simp] lemma mapFun_objMap {A B : InternalCat C} (F : InternalFunctor A B) :
    (mapFun Φ F).objMap = Φ.map F.objMap := rfl
@[simp] lemma mapFun_morMap {A B : InternalCat C} (F : InternalFunctor A B) :
    (mapFun Φ F).morMap = Φ.map F.morMap := rfl

noncomputable def mapNat {A B : InternalCat C} {F G : InternalFunctor A B}
    (α : InternalNatTrans F G) : InternalNatTrans (mapFun Φ F) (mapFun Φ G) where
  app := Φ.map α.app
  app_dom := (Φ.map_comp _ _).symm.trans (congrArg Φ.map α.app_dom)
  app_cod := (Φ.map_comp _ _).symm.trans (congrArg Φ.map α.app_cod)
  naturality := by
    have e1 := liftΦ Φ B.dom B.cod (A.cod ≫ α.app) F.morMap
      (by rw [Category.assoc, α.app_dom, F.map_cod]) (Φ.map A.cod ≫ Φ.map α.app) (Φ.map F.morMap)
      (Φ.map_comp _ _).symm rfl (by
        rw [Category.assoc, ← Φ.map_comp α.app, α.app_dom, ← Φ.map_comp, ← Φ.map_comp, F.map_cod])
    have e2 := liftΦ Φ B.dom B.cod G.morMap (A.dom ≫ α.app)
      (by rw [G.map_dom, Category.assoc, α.app_cod]) (Φ.map G.morMap) (Φ.map A.dom ≫ Φ.map α.app)
      rfl (Φ.map_comp _ _).symm (by
        rw [Category.assoc, ← Φ.map_comp α.app, α.app_cod, ← Φ.map_comp, ← Φ.map_comp, G.map_dom])
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    erw [e1, e2]
    rw [← Φ.map_comp, ← Φ.map_comp, α.naturality]

end transfer

theorem part4 : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C]
      (D : Type u) [Category.{v} D] [HasPullbacks D]
      (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ],
      ∃ (mapObj : InternalCat C → InternalCat D)
        (mapFun : ∀ {A B : InternalCat C},
          InternalFunctor A B → InternalFunctor (mapObj A) (mapObj B))
        (mapNat : ∀ {A B : InternalCat C} {F G : InternalFunctor A B},
          InternalNatTrans F G → InternalNatTrans (mapFun F) (mapFun G)),
        (∀ A, (mapObj A).obj = Φ.obj A.obj) ∧
        (∀ A, mapFun (InternalFunctor.id A) = InternalFunctor.id (mapObj A)) ∧
        (∀ {A B E : InternalCat C} (F : InternalFunctor A B) (G : InternalFunctor B E),
          mapFun (F.comp G) = (mapFun F).comp (mapFun G)) ∧
        (∀ {A B : InternalCat C} (F : InternalFunctor A B),
          mapNat (InternalNatTrans.id F) = InternalNatTrans.id (mapFun F)) ∧
        (∀ {A B : InternalCat C} {F G H : InternalFunctor A B}
          (α : InternalNatTrans F G) (β : InternalNatTrans G H),
          mapNat (α.vcomp β) = (mapNat α).vcomp (mapNat β)) := by
  intro C _ _ D _ _ Φ _
  refine ⟨mapObj Φ, fun F => mapFun Φ F, fun α => mapNat Φ α, fun A => rfl, ?_, ?_, ?_, ?_⟩
  · intro A
    exact fun_ext (Φ.map_id _) (Φ.map_id _)
  · intro A B E F G
    exact fun_ext (Φ.map_comp _ _) (Φ.map_comp _ _)
  · intro A B F
    exact nat_ext (Φ.map_comp _ _)
  · intro A B F G H α β
    apply nat_ext
    show Φ.map (pullback.lift β.app α.app _ ≫ B.comp) =
      pullback.lift (Φ.map β.app) (Φ.map α.app) _ ≫
        ((PreservesPullback.iso Φ B.dom B.cod).inv ≫ Φ.map B.comp)
    rw [Φ.map_comp, ← liftΦ Φ B.dom B.cod β.app α.app (by rw [β.app_dom, α.app_cod])
      (Φ.map β.app) (Φ.map α.app) rfl rfl
      (by rw [← Φ.map_comp, ← Φ.map_comp, β.app_dom, α.app_cod]), Category.assoc]

end OMA.X445671

theorem OMA.solution : type_of% @OMA.S_mo_445671.main :=
  ⟨OMA.X445671.part1, OMA.X445671.part2, OMA.X445671.part3, OMA.X445671.part4,
    OMA.X445671.part5a, OMA.X445671.part5b⟩
