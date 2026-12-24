import OMAStatements.S_mo_242915
import Mathlib

-- Credit: @pankajarm

namespace OMA.X97w8F
open OMA.S_mo_242915

theorem reassoc {C : SmallCat} {a b b' c d : C.Obj} {f : C.Hom a b} {g : C.Hom b c}
    {f' : C.Hom a b'} {g' : C.Hom b' c} (h : C.comp f g = C.comp f' g') (k : C.Hom c d) :
    C.comp f (C.comp g k) = C.comp f' (C.comp g' k) := by
  rw [← C.comp_assoc, h, C.comp_assoc]

theorem cancelHI {C : SmallCat} {x y z : C.Obj} (e : CatIso C x y) (k : C.Hom x z) :
    C.comp e.hom (C.comp e.inv k) = k := by
  rw [← C.comp_assoc, e.hom_inv, C.id_comp]

theorem cancelIH {C : SmallCat} {x y z : C.Obj} (e : CatIso C x y) (k : C.Hom y z) :
    C.comp e.inv (C.comp e.hom k) = k := by
  rw [← C.comp_assoc, e.inv_hom, C.id_comp]

theorem sEqHom_ext {X Y : SmallCat} {F G : CatFunctor X Y} {a b : StrictEqObj F G}
    (u v : StrictEqHom a b) (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

theorem hEqHom_ext {X Y : SmallCat} {F G : CatFunctor X Y} {a b : HomotopyEqObj F G}
    (u v : HomotopyEqHom a b) (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

/-- from `F l ; e = α ; G l` derive `F l⁻¹ ; α = e ; G l⁻¹` -/
theorem flip_comm {X Y : SmallCat} (F G : CatFunctor X Y) {x x' : X.Obj} (l : CatIso X x x')
    (e : Y.Hom (F.obj x') (G.obj x')) (α : Y.Hom (F.obj x) (G.obj x))
    (h : Y.comp (F.map l.hom) e = Y.comp α (G.map l.hom)) :
    Y.comp (F.map l.inv) α = Y.comp e (G.map l.inv) := by
  calc Y.comp (F.map l.inv) α
      = Y.comp (F.map l.inv) (Y.comp α (Y.comp (G.map l.hom) (G.map l.inv))) := by
        rw [← G.map_comp, l.hom_inv, G.map_id, Y.comp_id]
    _ = Y.comp (F.map l.inv) (Y.comp (Y.comp α (G.map l.hom)) (G.map l.inv)) := by
        rw [Y.comp_assoc α]
    _ = Y.comp (F.map l.inv) (Y.comp (Y.comp (F.map l.hom) e) (G.map l.inv)) := by rw [h]
    _ = Y.comp (Y.comp (F.map l.inv) (F.map l.hom)) (Y.comp e (G.map l.inv)) := by
        simp only [Y.comp_assoc]
    _ = Y.comp e (G.map l.inv) := by rw [← F.map_comp, l.inv_hom, F.map_id, Y.id_comp]

def invF {X Y : SmallCat} {F G : CatFunctor X Y} (L : ClovenEqIsoLifting F G) : CatFunctor (homotopyEqCat F G) (strictEqCat F G) where
  obj a := L.liftObj a
  map {a b} u := ⟨X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom), by
    simp only [F.map_comp, G.map_comp, Y.comp_assoc]
    rw [L.liftComm b, reassoc u.comm,
      reassoc (flip_comm F G (L.liftIso a) _ _ (L.liftComm a))]⟩
  map_id a := by
    apply sEqHom_ext
    change X.comp (L.liftIso a).inv (X.comp (X.id a.val) (L.liftIso a).hom) = X.id _
    rw [X.id_comp, (L.liftIso a).inv_hom]
  map_comp {a b c} u v := by
    apply sEqHom_ext
    change X.comp (L.liftIso a).inv (X.comp (X.comp u.hom v.hom) (L.liftIso c).hom) =
      X.comp (X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom))
        (X.comp (L.liftIso b).inv (X.comp v.hom (L.liftIso c).hom))
    simp only [X.comp_assoc]
    rw [cancelHI]

def equivOfLift {X Y : SmallCat} {F G : CatFunctor X Y} (L : ClovenEqIsoLifting F G) : IsCatEquiv (eqToHomotopyEq F G) where
  inv := invF L
  unit := {
    app := fun e => {
      hom := ⟨(L.liftIso ((eqToHomotopyEq F G).obj e)).hom,
        L.liftComm ((eqToHomotopyEq F G).obj e)⟩
      inv := ⟨(L.liftIso ((eqToHomotopyEq F G).obj e)).inv,
        flip_comm F G _ _ _ (L.liftComm ((eqToHomotopyEq F G).obj e))⟩
      hom_inv := sEqHom_ext _ _ (L.liftIso _).hom_inv
      inv_hom := sEqHom_ext _ _ (L.liftIso _).inv_hom }
    naturality := fun {e e'} u => by
      apply sEqHom_ext
      change X.comp u.hom (L.liftIso ((eqToHomotopyEq F G).obj e')).hom =
        X.comp (L.liftIso ((eqToHomotopyEq F G).obj e)).hom
          (X.comp (L.liftIso ((eqToHomotopyEq F G).obj e)).inv
            (X.comp u.hom (L.liftIso ((eqToHomotopyEq F G).obj e')).hom))
      exact (cancelHI _ _).symm }
  counit := {
    app := fun a => {
      hom := ⟨(L.liftIso a).inv, flip_comm F G _ _ _ (L.liftComm a)⟩
      inv := ⟨(L.liftIso a).hom, L.liftComm a⟩
      hom_inv := hEqHom_ext _ _ (L.liftIso a).inv_hom
      inv_hom := hEqHom_ext _ _ (L.liftIso a).hom_inv }
    naturality := fun {a b} u => by
      apply hEqHom_ext
      change X.comp (X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom)) (L.liftIso b).inv =
        X.comp (L.liftIso a).inv u.hom
      simp only [X.comp_assoc]
      rw [(L.liftIso b).hom_inv, X.comp_id] }

def liftOfEquiv {X Y : SmallCat} {F G : CatFunctor X Y} (E : IsCatEquiv (eqToHomotopyEq F G)) :
    ClovenEqIsoLifting F G where
  liftObj a := E.inv.obj a
  liftIso a := {
    hom := (E.counit.app a).inv.hom
    inv := (E.counit.app a).hom.hom
    hom_inv := congrArg HomotopyEqHom.hom (E.counit.app a).inv_hom
    inv_hom := congrArg HomotopyEqHom.hom (E.counit.app a).hom_inv }
  liftComm a := (E.counit.app a).inv.comm

theorem exactC : ExactCriterion := fun _ _ F G =>
  ⟨fun ⟨E⟩ => ⟨liftOfEquiv E⟩, fun ⟨L⟩ => ⟨equivOfLift L⟩⟩

theorem eqToIso_hom_prod {Y : SmallCat} {p q : (prodCat Y Y).Obj} (h : p = q) :
    (eqToIso (C := prodCat Y Y) h).hom =
      ((eqToIso (C := Y) (congrArg Prod.fst h)).hom, (eqToIso (C := Y) (congrArg Prod.snd h)).hom) := by
  subst h; rfl

theorem prod_split {Y : SmallCat} {r p q : (prodCat Y Y).Obj} (h : p = q)
    (m : (prodCat Y Y).Hom r p) (t : (prodCat Y Y).Hom r q)
    (hm : (prodCat Y Y).comp m (eqToIso h).hom = t) :
    Y.comp m.1 (eqToIso (C := Y) (congrArg Prod.fst h)).hom = t.1 ∧
    Y.comp m.2 (eqToIso (C := Y) (congrArg Prod.snd h)).hom = t.2 := by
  subst h; subst hm; exact ⟨rfl, rfl⟩

theorem eqToIso_trans_hom {C : SmallCat} {a b c : C.Obj} (h : a = b) (h' : b = c) :
    (eqToIso (C := C) (h.trans h')).hom = C.comp (eqToIso h).hom (eqToIso h').hom := by
  subst h h'; exact (C.id_comp _).symm

theorem eqToIso_symm_hom {C : SmallCat} {a b : C.Obj} (h : a = b) :
    (eqToIso (C := C) h.symm).hom = (eqToIso h).inv := by
  subst h; rfl

def betaIso {X Y : SmallCat} {F G : CatFunctor X Y} (a : HomotopyEqObj F G) :
    CatIso (prodCat Y Y) ((pairFunctor F G).obj a.val) (G.obj a.val, G.obj a.val) :=
  ⟨(a.iso.hom, Y.id _), (a.iso.inv, Y.id _),
    Prod.ext a.iso.hom_inv (Y.id_comp _), Prod.ext a.iso.inv_hom (Y.id_comp _)⟩

theorem glue {Y : SmallCat} {s u v w : Y.Obj} (f : Y.Hom s u) (g : Y.Hom w v) (α : Y.Hom s w)
    (e1 : u = w) (e2 : v = w) (h1 : Y.comp f (eqToIso e1).hom = α)
    (h2 : Y.comp g (eqToIso e2).hom = Y.id w) :
    Y.comp f (eqToIso (e1.trans e2.symm)).hom = Y.comp α g := by
  subst e1
  subst e2
  change Y.comp f (Y.id _) = α at h1
  change Y.comp g (Y.id _) = Y.id _ at h2
  change Y.comp f (Y.id _) = Y.comp α g
  rw [Y.comp_id] at h1 h2
  rw [h1, h2, Y.comp_id]

theorem pairing : PairingFibrationCriterion := by
  intro X Y F G ⟨P⟩
  apply (exactC X Y F G).mpr
  refine ⟨{
    liftObj := fun a => ⟨P.liftObj a.val (G.obj a.val, G.obj a.val) (betaIso a),
      (congrArg Prod.fst (P.liftObj_eq a.val (G.obj a.val, G.obj a.val) (betaIso a))).trans
        (congrArg Prod.snd (P.liftObj_eq a.val (G.obj a.val, G.obj a.val) (betaIso a))).symm⟩
    liftIso := fun a => P.liftIso a.val (G.obj a.val, G.obj a.val) (betaIso a)
    liftComm := fun a => ?_ }⟩
  have hm := P.liftIso_map a.val (G.obj a.val, G.obj a.val) (betaIso a)
  obtain ⟨h1, h2⟩ := prod_split _ _ _ hm
  exact glue _ _ _ _ _ h1 h2

def prodIso {Z W : SmallCat} {a b : Z.Obj} {c d : W.Obj} (e1 : CatIso Z a b) (e2 : CatIso W c d) :
    CatIso (prodCat Z W) (a, c) (b, d) :=
  ⟨(e1.hom, e2.hom), (e1.inv, e2.inv), Prod.ext e1.hom_inv e2.hom_inv,
    Prod.ext e1.inv_hom e2.inv_hom⟩

def pbLift {Z W Y : SmallCat} (k : CatFunctor Z Y) (l : CatFunctor W Y)
    (K : ClovenIsofibration k) :
    ClovenEqIsoLifting (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l) where
  liftObj a := ⟨(K.liftObj a.val.1 (l.obj a.val.2) a.iso, a.val.2), K.liftObj_eq _ _ _⟩
  liftIso a := prodIso (K.liftIso a.val.1 (l.obj a.val.2) a.iso) (catIsoRefl W a.val.2)
  liftComm a := by
    change Y.comp (k.map (K.liftIso a.val.1 (l.obj a.val.2) a.iso).hom)
        (eqToIso (K.liftObj_eq _ _ _)).hom = Y.comp a.iso.hom (l.map (W.id a.val.2))
    refine (K.liftIso_map _ _ _).trans ?_
    exact ((congrArg (Y.comp a.iso.hom) (l.map_id _)).trans (Y.comp_id _)).symm

def unitIsoW (x y : Bool) : CatIso walkingIsoCat x y := ⟨(), (), rfl, rfl⟩

def idFib : ClovenIsofibration (idFunctor walkingIsoCat) where
  liftObj _ b _ := b
  liftObj_eq _ _ _ := rfl
  liftIso x b _ := unitIsoW x b
  liftIso_map _ _ _ := rfl

theorem pullback : PullbackOneFibrationTheorem := by
  refine ⟨fun Z W Y k l ⟨K⟩ => ⟨equivOfLift (pbLift k l K)⟩, ?_⟩
  refine ⟨walkingIsoCat, unitCat, walkingIsoCat, idFunctor walkingIsoCat, falsePoint, ⟨idFib⟩,
    ⟨fun P => ?_⟩, ⟨equivOfLift (pbLift _ _ idFib)⟩⟩
  have := P.liftObj_eq (false, ()) (false, true) ⟨((), ()), ((), ()), rfl, rfl⟩
  have h2 := congrArg Prod.snd this
  exact Bool.noConfusion h2

def swapInvW : IsCatIso swapWalkingIso where
  inv := swapWalkingIso
  left_inv_obj x := Bool.not_not x
  right_inv_obj x := Bool.not_not x
  left_inv_hom _ := rfl
  right_inv_hom _ := rfl

def idInvW : IsCatIso (idFunctor walkingIsoCat) where
  inv := idFunctor walkingIsoCat
  left_inv_obj _ := rfl
  right_inv_obj _ := rfl
  left_inv_hom _ := rfl
  right_inv_hom _ := rfl

def swapFib : ClovenIsofibration swapWalkingIso where
  liftObj _ b _ := !b
  liftObj_eq _ b _ := Bool.not_not b
  liftIso x b _ := unitIsoW x (!b)
  liftIso_map _ _ _ := rfl

def hBase : (homotopyEqCat (idFunctor walkingIsoCat) swapWalkingIso).Obj :=
  ⟨false, unitIsoW false true⟩

def toUnitF : CatFunctor (homotopyEqCat (idFunctor walkingIsoCat) swapWalkingIso) unitCat where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

def fromUnitF : CatFunctor unitCat (homotopyEqCat (idFunctor walkingIsoCat) swapWalkingIso) where
  obj _ := hBase
  map _ := ⟨(), rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def hIso (a b : (homotopyEqCat (idFunctor walkingIsoCat) swapWalkingIso).Obj) :
    CatIso (homotopyEqCat (idFunctor walkingIsoCat) swapWalkingIso) a b :=
  ⟨⟨(), rfl⟩, ⟨(), rfl⟩, rfl, rfl⟩

def toUnitEquiv : IsCatEquiv toUnitF where
  inv := fromUnitF
  unit := ⟨fun a => hIso a hBase, fun _ => rfl⟩
  counit := ⟨fun _ => catIsoRefl unitCat (), fun _ => rfl⟩

theorem both : BothAcyclicFibrationsCounterexample := by
  refine ⟨⟨idInvW⟩, ⟨swapInvW⟩, ⟨idFib⟩, ⟨swapFib⟩, ⟨toUnitF, ⟨toUnitEquiv⟩⟩, ?_, ?_⟩
  · exact ⟨fun o => by
      have h := o.eq
      change o.val = !o.val at h
      cases hv : o.val <;> rw [hv] at h <;> exact Bool.noConfusion h⟩
  · refine ⟨fun E => ?_⟩
    have o := E.inv.obj hBase
    have h := o.eq
    change o.val = !o.val at h
    cases hv : o.val <;> rw [hv] at h <;> exact Bool.noConfusion h

def neitherLift : ClovenEqIsoLifting falsePoint falsePoint where
  liftObj _ := ⟨(), rfl⟩
  liftIso _ := ⟨(), (), rfl, rfl⟩
  liftComm _ := rfl

theorem neither : NeitherFibrationPositiveWitness := by
  refine ⟨unitCat, walkingIsoCat, falsePoint, falsePoint, ⟨fun P => ?_⟩, ⟨fun P => ?_⟩,
    ⟨equivOfLift neitherLift⟩⟩ <;>
  · have := P.liftObj_eq () true (unitIsoW false true)
    exact Bool.noConfusion this

end OMA.X97w8F

theorem OMA.solution : type_of% @OMA.S_mo_242915.main :=
  ⟨OMA.X97w8F.exactC, OMA.X97w8F.pairing, OMA.X97w8F.pullback, OMA.X97w8F.both,
    OMA.X97w8F.neither⟩
