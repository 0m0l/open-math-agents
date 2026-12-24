import OMAStatements.S_mo_470320
import Mathlib

open OMA.S_mo_470320

namespace OMA.P_mo_470320

def ae {C D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (a : Adjunction L R) (X : C.Obj) (Y : D.Obj) : D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y) :=
  ⟨a.homEquiv X Y, a.homEquivInv X Y, a.left_inv X Y, a.right_inv X Y⟩

lemma inv_left {C D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (a : Adjunction L R) {X X' : C.Obj} {Y : D.Obj} (h : C.Hom X X') (f : C.Hom X' (R.obj Y)) :
    a.homEquivInv X Y (C.comp f h) = D.comp (a.homEquivInv X' Y f) (L.map h) := by
  apply (ae a X Y).injective
  change a.homEquiv X Y _ = a.homEquiv X Y _
  rw [a.right_inv, a.naturality_left, a.right_inv]

lemma inv_right {C D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (a : Adjunction L R) {X : C.Obj} {Y Y' : D.Obj} (k : D.Hom Y Y') (f : C.Hom X (R.obj Y)) :
    a.homEquivInv X Y' (C.comp (R.map k) f) = D.comp k (a.homEquivInv X Y f) := by
  apply (ae a X Y').injective
  change a.homEquiv X Y' _ = a.homEquiv X Y' _
  rw [a.right_inv, a.naturality_right, a.right_inv]

def isoSym {C : Cat.{1}} {X Y : C.Obj} (i : CatIso C X Y) : CatIso C Y X :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def isoTrans {C : Cat.{1}} {X Y Z : C.Obj} (i : CatIso C X Y) (j : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp j.hom i.hom
  inv := C.comp i.inv j.inv
  hom_inv := by simp [C.assoc, ← C.assoc i.hom, i.hom_inv, C.id_comp, C.comp_id, j.hom_inv]
  inv_hom := by simp [C.assoc, ← C.assoc j.inv, j.inv_hom, C.id_comp, C.comp_id, i.inv_hom]

def mapIso {C D : Cat.{1}} (F : Functor C D) {X Y : C.Obj} (i : CatIso C X Y) :
    CatIso D (F.obj X) (F.obj Y) :=
  ⟨F.map i.hom, F.map i.inv, by rw [← F.map_comp, i.hom_inv, F.map_id],
    by rw [← F.map_comp, i.inv_hom, F.map_id]⟩

def pre {C : Cat.{1}} {X Y : C.Obj} (i : CatIso C X Y) (Z : C.Obj) : C.Hom X Z ≃ C.Hom Y Z :=
  ⟨fun f => C.comp f i.inv, fun g => C.comp g i.hom,
    fun f => by simp [C.assoc, i.inv_hom, C.comp_id],
    fun g => by simp [C.assoc, i.hom_inv, C.comp_id]⟩

def post {C : Cat.{1}} {X Y : C.Obj} (i : CatIso C X Y) (Z : C.Obj) : C.Hom Z X ≃ C.Hom Z Y :=
  ⟨fun f => C.comp i.hom f, fun g => C.comp i.inv g,
    fun f => by simp only [← C.assoc, i.inv_hom, C.id_comp],
    fun g => by simp only [← C.assoc, i.hom_inv, C.id_comp]⟩

def rep {C : Cat.{1}} {U V : C.Obj} (e : ∀ X, C.Hom X U ≃ C.Hom X V)
    (nat : ∀ {X Y : C.Obj} (h : C.Hom X Y) (f : C.Hom Y U),
      e X (C.comp f h) = C.comp (e Y f) h) : CatIso C U V := by
  let u := e U (C.id U)
  let v := (e V).symm (C.id V)
  have hv : C.comp u v = C.id V := by
    have h := nat v (C.id U)
    rw [C.id_comp] at h
    exact h.symm.trans ((e V).apply_symm_apply _)
  refine ⟨u, v, hv, ?_⟩
  apply (e U).injective
  rw [nat, (e V).apply_symm_apply, C.id_comp]

def corep {C : Cat.{1}} {U V : C.Obj} (e : ∀ X, C.Hom U X ≃ C.Hom V X)
    (nat : ∀ {X Y : C.Obj} (h : C.Hom X Y) (f : C.Hom U X),
      e Y (C.comp h f) = C.comp h (e X f)) : CatIso C V U := by
  let u := e U (C.id U)
  let v := (e V).symm (C.id V)
  have hv : C.comp v u = C.id V := by
    have h := nat v (C.id U)
    rw [C.comp_id] at h
    exact h.symm.trans ((e V).apply_symm_apply _)
  refine ⟨u, v, ?_, hv⟩
  apply (e U).injective
  rw [nat, (e V).apply_symm_apply, C.comp_id]

lemma rightDisc (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    Nonempty (CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) := by
  let i (X : S.AnAlg.Obj) : CatIso S.CRing (S.pi0Cn.obj (S.theta.obj X)) (S.pi0An.obj X) :=
    S.pi0_theta.app X
  let e (X : S.AnAlg.Obj) :=
    ((((ae S.adjG X (S.iotaCn.obj A)).symm.trans
      (ae S.adjPi0Cn (S.theta.obj X) A).symm).trans
      (pre (i X) A)).trans (ae S.adjPi0An X A))
  refine ⟨rep e ?_⟩
  intro X Y h f
  change S.adjPi0An.homEquiv X A (S.CRing.comp
    (S.adjPi0Cn.homEquivInv (S.theta.obj X) A (S.adjG.homEquivInv X _ (S.AnAlg.comp f h)))
    (i X).inv) = _
  rw [inv_left, inv_left]
  have hn := S.pi0_theta.naturality h
  change S.CRing.comp (i Y).hom (S.pi0Cn.map (S.theta.map h)) =
    S.CRing.comp (S.pi0An.map h) (i X).hom at hn
  have he : S.CRing.comp (S.pi0Cn.map (S.theta.map h)) (i X).inv =
      S.CRing.comp (i Y).inv (S.pi0An.map h) := by
    calc
      _ = S.CRing.comp (i Y).inv
          (S.CRing.comp (S.CRing.comp (i Y).hom (S.pi0Cn.map (S.theta.map h))) (i X).inv) := by
        simp only [← S.CRing.assoc, (i Y).inv_hom, S.CRing.id_comp]
      _ = S.CRing.comp (i Y).inv
          (S.CRing.comp (S.CRing.comp (S.pi0An.map h) (i X).hom) (i X).inv) := by rw [hn]
      _ = _ := by simp only [S.CRing.assoc, (i X).hom_inv, S.CRing.comp_id]
  rw [S.CRing.assoc, he, ← S.CRing.assoc, S.adjPi0An.naturality_left]
  rfl

lemma leftPi (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    Nonempty (CatIso S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A) := by
  let i (X : S.CRing.Obj) : CatIso S.CnAlg (S.theta.obj (S.iotaAn.obj X)) (S.iotaCn.obj X) :=
    S.theta_iota.app X
  let p : CatIso S.CRing (S.pi0Cn.obj (S.iotaCn.obj A)) A := S.pi0_iotaCn.app A
  let e (B : S.CRing.Obj) :=
    (((((ae S.adjPi0An (S.L.obj (S.iotaCn.obj A)) B).trans
      (ae S.adjL (S.iotaCn.obj A) (S.iotaAn.obj B))).trans
      (post (i B) (S.iotaCn.obj A))).trans
      (ae S.adjPi0Cn (S.iotaCn.obj A) B).symm).trans (pre p B))
  refine ⟨isoSym (corep e ?_)⟩
  intro X Y h f
  change S.CRing.comp (S.adjPi0Cn.homEquivInv _ Y
    (S.CnAlg.comp (i Y).hom (S.adjL.homEquiv _ _
      (S.adjPi0An.homEquiv _ Y (S.CRing.comp h f))))) p.inv = _
  rw [S.adjPi0An.naturality_right, S.adjL.naturality_right, ← S.CnAlg.assoc]
  have hn := S.theta_iota.naturality h
  change S.CnAlg.comp (i Y).hom (S.theta.map (S.iotaAn.map h)) =
    S.CnAlg.comp (S.iotaCn.map h) (i X).hom at hn
  rw [hn, S.CnAlg.assoc, inv_right, S.CRing.assoc]
  rfl

abbrev posetCat (α : Type 1) [Preorder α] : Cat.{1} where
  Obj := α
  Hom x y := PLift (x ≤ y)
  id _ := ⟨le_rfl⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

def monoF {α β : Type 1} [Preorder α] [Preorder β] (f : α → β) (hf : Monotone f) :
    Functor (posetCat α) (posetCat β) where
  obj := f
  map h := ⟨hf h.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def thinAdj {α β : Type 1} [Preorder α] [Preorder β]
    (L : Functor (posetCat α) (posetCat β)) (R : Functor (posetCat β) (posetCat α))
    (h : ∀ x y, L.obj x ≤ y ↔ x ≤ R.obj y) : Adjunction L R where
  homEquiv x y f := ⟨(h x y).mp f.down⟩
  homEquivInv x y f := ⟨(h x y).mpr f.down⟩
  left_inv _ _ _ := Subsingleton.elim _ _
  right_inv _ _ _ := Subsingleton.elim _ _
  naturality_left _ _ := Subsingleton.elim _ _
  naturality_right _ _ := Subsingleton.elim _ _

def thinNI {α β : Type 1} [Preorder α] [Preorder β]
    (F G : Functor (posetCat α) (posetCat β)) (h : ∀ x, F.obj x = G.obj x) :
    NatIso F G where
  app x := ⟨⟨le_of_eq (h x)⟩, ⟨le_of_eq (h x).symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  naturality _ := Subsingleton.elim _ _

abbrev T := ULift.{1} PUnit.{1}
abbrev B := ULift.{1} Bool
def t : T := ⟨PUnit.unit⟩
def lo : B := ⟨false⟩
def hi : B := ⟨true⟩
def toT : Functor (posetCat B) (posetCat T) := monoF (fun _ => t) (by intro a b h; exact le_rfl)
def fromLo : Functor (posetCat T) (posetCat B) := monoF (fun _ => lo) (by intro a b h; exact le_rfl)
def fromHi : Functor (posetCat T) (posetCat B) := monoF (fun _ => hi) (by intro a b h; exact le_rfl)

def exampleS : AdjunctionWithDiscrete where
  CRing := posetCat T
  AnAlg := posetCat B
  CnAlg := posetCat T
  theta := toT
  L := fromLo
  G := fromHi
  adjL := thinAdj fromLo toT (by
    intro x y
    constructor
    · intro; exact le_of_eq (Subsingleton.elim _ _)
    · intro; change false ≤ y.down; cases y.down <;> decide)
  adjG := thinAdj toT fromHi (by
    intro x y
    constructor
    · intro; change x.down ≤ true; cases x.down <;> decide
    · intro; exact le_of_eq (Subsingleton.elim _ _))
  iotaAn := fromHi
  pi0An := toT
  adjPi0An := thinAdj toT fromHi (by
    intro x y
    constructor
    · intro; change x.down ≤ true; cases x.down <;> decide
    · intro; exact le_of_eq (Subsingleton.elim _ _))
  iotaCn := idFunctor _
  pi0Cn := idFunctor _
  adjPi0Cn := thinAdj (idFunctor _) (idFunctor _) (by intros; rfl)
  theta_iota := thinNI _ _ (fun _ => Subsingleton.elim _ _)
  pi0_theta := thinNI _ _ (fun _ => rfl)
  pi0_iotaCn := thinNI _ _ (fun _ => rfl)

lemma mapBij {C D : Cat.{1}} {F : Functor C D} (E : IsEquivalence F) (X Y : C.Obj) :
    Function.Bijective (F.map : C.Hom X Y → D.Hom (F.obj X) (F.obj Y)) := by
  let cu (U : D.Obj) : CatIso D (F.obj (E.inv.obj U)) U := E.counitIso.app U
  let un (U : C.Obj) : CatIso C U (E.inv.obj (F.obj U)) := E.unitIso.app U
  have hg {U V : D.Obj} : Function.Injective (E.inv.map : D.Hom U V → _) := by
    intro f g h
    have hf := E.counitIso.naturality f
    have hh := E.counitIso.naturality g
    change D.comp (cu V).hom (F.map (E.inv.map f)) = D.comp f (cu U).hom at hf
    change D.comp (cu V).hom (F.map (E.inv.map g)) = D.comp g (cu U).hom at hh
    rw [h, hh] at hf
    have he := congrArg (fun k => D.comp k (cu U).inv) hf
    change D.comp (D.comp g (cu U).hom) (cu U).inv =
      D.comp (D.comp f (cu U).hom) (cu U).inv at he
    simp only [D.assoc, (cu U).hom_inv, D.comp_id] at he
    exact he.symm
  have hu (f : C.Hom X Y) :
      C.comp (un Y).hom f =
        C.comp (E.inv.map (F.map f)) (un X).hom := E.unitIso.naturality f
  constructor
  · intro f g h
    have hf := hu f
    rw [h, ← hu g] at hf
    have he := congrArg (fun k => C.comp (un Y).inv k) hf
    change C.comp (un Y).inv (C.comp (un Y).hom f) =
      C.comp (un Y).inv (C.comp (un Y).hom g) at he
    simp only [← C.assoc, (un Y).inv_hom, C.id_comp] at he
    exact he
  · intro h
    let f := C.comp (un Y).inv (C.comp (E.inv.map h) (un X).hom)
    refine ⟨f, hg ?_⟩
    have hf := hu f
    change C.comp (un Y).hom (C.comp (un Y).inv
      (C.comp (E.inv.map h) (un X).hom)) = _ at hf
    rw [← C.assoc, (un Y).hom_inv, C.id_comp] at hf
    have he := congrArg (fun k => C.comp k (un X).inv) hf
    change C.comp (C.comp (E.inv.map h) (un X).hom) (un X).inv =
      C.comp (C.comp (E.inv.map (F.map f)) (un X).hom) (un X).inv at he
    simp only [C.assoc, (un X).hom_inv, C.comp_id] at he
    exact he.symm

lemma equivLeft (S : AdjunctionWithDiscrete) (E : IsEquivalence S.theta) (A : S.CRing.Obj) :
    Nonempty (CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) := by
  classical
  let X := S.iotaAn.obj A
  let e (Y : S.AnAlg.Obj) :=
    (Equiv.ofBijective S.theta.map (mapBij E X Y)).trans (ae S.adjL (S.theta.obj X) Y).symm
  have ni := corep e (by
    intro U V h f
    change S.adjL.homEquivInv _ V (S.theta.map (S.AnAlg.comp h f)) =
      S.AnAlg.comp h (S.adjL.homEquivInv _ U (S.theta.map f))
    rw [S.theta.map_comp, inv_right])
  exact ⟨isoTrans (mapIso S.L (isoSym (S.theta_iota.app A))) ni⟩

end OMA.P_mo_470320

open OMA.P_mo_470320

theorem OMA.solution : type_of% @OMA.S_mo_470320.main := by
  refine ⟨⟨rightDisc, leftPi, ?_⟩, ?_, ?_⟩
  · intro S A hi B
    obtain ⟨i⟩ := hi
    let e := (pre (isoSym i) B).trans (ae S.adjL (S.iotaCn.obj A) B)
    exact ⟨⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩⟩
  · refine ⟨exampleS, t, rightDisc _ _, leftPi _ _, ?_⟩
    rintro ⟨i⟩
    have h : true ≤ false := i.inv.down
    exact (by decide : ¬ true ≤ false) h
  · intro S h A
    obtain ⟨E⟩ := h
    exact ⟨equivLeft S E A, rightDisc S A⟩
