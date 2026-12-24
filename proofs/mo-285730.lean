import OMAStatements.S_mo_285730
import Mathlib
-- Credit: @pankajarm

namespace OMA.X285730

open OMA.S_mo_285730

section Basic
variable {S : SmallCat}

theorem eqToHom_self {X : S.Obj} (p : X = X) : eqToHom p = S.id X := rfl

theorem eqToHom_trans {X Y Z : S.Obj} (p : X = Y) (q : Y = Z) :
    S.comp (eqToHom p) (eqToHom q) = eqToHom (p.trans q) := by
  subst p; subst q; exact S.id_comp _

theorem eqToHom_trans_assoc {X Y Z W : S.Obj} (p : X = Y) (q : Y = Z) (f : S.Hom Z W) :
    S.comp (eqToHom p) (S.comp (eqToHom q) f) = S.comp (eqToHom (p.trans q)) f := by
  rw [← S.comp_assoc, eqToHom_trans]

theorem comp_assoc' {W X Y Z : S.Obj} (f : S.Hom W X) (g : S.Hom X Y) (h : S.Hom Y Z) :
    S.comp (S.comp f g) h = S.comp f (S.comp g h) := S.comp_assoc f g h

theorem id_comp' {X Y : S.Obj} (f : S.Hom X Y) : S.comp (S.id X) f = f := S.id_comp f
theorem comp_id' {X Y : S.Obj} (f : S.Hom X Y) : S.comp f (S.id Y) = f := S.comp_id f

theorem comp_eqToHom_iff {X Y Y' : S.Obj} (p : Y = Y') (f : S.Hom X Y) (g : S.Hom X Y') :
    S.comp f (eqToHom p) = g ↔ f = S.comp g (eqToHom p.symm) := by
  subst p; simp only [eqToHom_self, S.comp_id]

theorem eqToHom_comp_iff {X X' Y : S.Obj} (p : X = X') (f : S.Hom X' Y) (g : S.Hom X Y) :
    S.comp (eqToHom p) f = g ↔ f = S.comp (eqToHom p.symm) g := by
  subst p; simp only [eqToHom_self, S.id_comp]

/-- an eqToHom can be split off at any intermediate object -/
theorem eqToHom_split {X Y Z : S.Obj} (q : X = Y) (p : X = Z) :
    eqToHom p = S.comp (eqToHom q) (eqToHom (q.symm.trans p)) := by
  rw [eqToHom_trans]

theorem CatIso.ext' {X Y : S.Obj} {i j : CatIso S X Y} (h : i.hom = j.hom) : i = j := by
  have hinv : i.inv = j.inv := by
    calc i.inv = S.comp i.inv (S.id X) := (S.comp_id _).symm
    _ = S.comp i.inv (S.comp j.hom j.inv) := by rw [j.hom_inv]
    _ = S.comp (S.comp i.inv j.hom) j.inv := (S.comp_assoc _ _ _).symm
    _ = j.inv := by rw [← h, i.inv_hom, S.id_comp]
  obtain ⟨ih, ii, _, _⟩ := i
  obtain ⟨jh, ji, _, _⟩ := j
  dsimp only at h hinv
  subst h; subst hinv; rfl

def isoTrans {X Y Z : S.Obj} (i : CatIso S X Y) (j : CatIso S Y Z) : CatIso S X Z where
  hom := S.comp i.hom j.hom
  inv := S.comp j.inv i.inv
  hom_inv := by rw [S.comp_assoc, ← S.comp_assoc j.hom, j.hom_inv, S.id_comp, i.hom_inv]
  inv_hom := by rw [S.comp_assoc, ← S.comp_assoc i.inv, i.inv_hom, S.id_comp, j.inv_hom]

def isoEq {X Y : S.Obj} (p : X = Y) : CatIso S X Y where
  hom := eqToHom p
  inv := eqToHom p.symm
  hom_inv := by subst p; exact S.id_comp _
  inv_hom := by subst p; exact S.id_comp _

theorem isoTrans_hom {X Y Z : S.Obj} (i : CatIso S X Y) (j : CatIso S Y Z) :
    (isoTrans i j).hom = S.comp i.hom j.hom := rfl
theorem isoEq_hom {X Y : S.Obj} (p : X = Y) : (isoEq p).hom = eqToHom p := rfl

end Basic

section Bimod
variable {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)

theorem actL_idid (A : CS.Obj) (m : MS.Obj) : M.actLHom (CS.id A) (MS.id m) = MS.id (M.actL A m) :=
  M.actL_id A m
theorem actR_idid (m : MS.Obj) (A : CS.Obj) : M.actRHom (MS.id m) (CS.id A) = MS.id (M.actR m A) :=
  M.actR_id m A

theorem actL_comp_r {A : CS.Obj} {m1 m2 m3 : MS.Obj} (g1 : MS.Hom m1 m2) (g2 : MS.Hom m2 m3) :
    M.actLHom (CS.id A) (MS.comp g1 g2) = MS.comp (M.actLHom (CS.id A) g1) (M.actLHom (CS.id A) g2) := by
  rw [← M.actL_comp, CS.id_comp]
theorem actL_comp_l {A1 A2 A3 : CS.Obj} {m : MS.Obj} (f1 : CS.Hom A1 A2) (f2 : CS.Hom A2 A3) :
    M.actLHom (CS.comp f1 f2) (MS.id m) = MS.comp (M.actLHom f1 (MS.id m)) (M.actLHom f2 (MS.id m)) := by
  rw [← M.actL_comp, MS.id_comp]
theorem actR_comp_l {A : CS.Obj} {m1 m2 m3 : MS.Obj} (g1 : MS.Hom m1 m2) (g2 : MS.Hom m2 m3) :
    M.actRHom (MS.comp g1 g2) (CS.id A) = MS.comp (M.actRHom g1 (CS.id A)) (M.actRHom g2 (CS.id A)) := by
  rw [← M.actR_comp, CS.id_comp]
theorem actR_comp_r {A1 A2 A3 : CS.Obj} {m : MS.Obj} (f1 : CS.Hom A1 A2) (f2 : CS.Hom A2 A3) :
    M.actRHom (MS.id m) (CS.comp f1 f2) = MS.comp (M.actRHom (MS.id m) f1) (M.actRHom (MS.id m) f2) := by
  rw [← M.actR_comp, MS.id_comp]

theorem actR_split {A B : CS.Obj} {m n : MS.Obj} (g : MS.Hom m n) (f : CS.Hom A B) :
    M.actRHom g f = MS.comp (M.actRHom g (CS.id A)) (M.actRHom (MS.id n) f) := by
  rw [← M.actR_comp, CS.id_comp, MS.comp_id]
theorem actL_split {A B : CS.Obj} {m n : MS.Obj} (f : CS.Hom A B) (g : MS.Hom m n) :
    M.actLHom f g = MS.comp (M.actLHom f (MS.id m)) (M.actLHom (CS.id B) g) := by
  rw [← M.actL_comp, CS.comp_id, MS.id_comp]
theorem actL_xchg {A B : CS.Obj} {m n : MS.Obj} (f : CS.Hom A B) (g : MS.Hom m n) :
    MS.comp (M.actLHom f (MS.id m)) (M.actLHom (CS.id B) g) =
      MS.comp (M.actLHom (CS.id A) g) (M.actLHom f (MS.id n)) := by
  rw [← M.actL_comp, ← M.actL_comp, CS.comp_id, MS.id_comp, CS.id_comp, MS.comp_id]
theorem actR_xchg {A B : CS.Obj} {m n : MS.Obj} (g : MS.Hom m n) (f : CS.Hom A B) :
    MS.comp (M.actRHom g (CS.id A)) (M.actRHom (MS.id n) f) =
      MS.comp (M.actRHom (MS.id m) f) (M.actRHom g (CS.id B)) := by
  rw [← M.actR_comp, ← M.actR_comp, CS.comp_id, MS.id_comp, CS.id_comp, MS.comp_id]

theorem actL_eq_r (A : CS.Obj) {m n : MS.Obj} (p : m = n) :
    M.actLHom (CS.id A) (eqToHom p) = eqToHom (congrArg (M.actL A) p) := by
  subst p; exact M.actL_id A m
theorem actL_eq_l {A B : CS.Obj} (p : A = B) (m : MS.Obj) :
    M.actLHom (eqToHom p) (MS.id m) = eqToHom (congrArg (fun a => M.actL a m) p) := by
  subst p; exact M.actL_id A m
theorem actR_eq_l {m n : MS.Obj} (p : m = n) (A : CS.Obj) :
    M.actRHom (eqToHom p) (CS.id A) = eqToHom (congrArg (fun x => M.actR x A) p) := by
  subst p; exact M.actR_id m A
theorem actR_eq_r (m : MS.Obj) {A B : CS.Obj} (p : A = B) :
    M.actRHom (MS.id m) (eqToHom p) = eqToHom (congrArg (M.actR m) p) := by
  subst p; exact M.actR_id m A

/-- untensoring, unconditional forms -/
theorem actL_untensor {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) (g : MS.Hom m n) :
    M.actLHom (C.tensorHom f1 f2) g = MS.comp (eqToHom (M.actL_assoc A1 B1 m))
      (MS.comp (M.actLHom f1 (M.actLHom f2 g)) (eqToHom (M.actL_assoc A2 B2 n).symm)) := by
  rw [← MS.comp_assoc, ← M.actLHom_assoc, MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem actR_untensor {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (g : MS.Hom m n) (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) :
    M.actRHom g (C.tensorHom f1 f2) = MS.comp (eqToHom (M.actR_assoc m A1 B1))
      (MS.comp (M.actRHom (M.actRHom g f1) f2) (eqToHom (M.actR_assoc n A2 B2).symm)) := by
  rw [← MS.comp_assoc, ← M.actRHom_assoc, MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem act_unmid {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (f1 : CS.Hom A1 A2) (g : MS.Hom m n) (f2 : CS.Hom B1 B2) :
    M.actRHom (M.actLHom f1 g) f2 = MS.comp (eqToHom (M.act_mid A1 m B1))
      (MS.comp (M.actLHom f1 (M.actRHom g f2)) (eqToHom (M.act_mid A2 n B2).symm)) := by
  rw [← MS.comp_assoc, ← M.act_mid_hom, MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem actL_ununit {m n : MS.Obj} (g : MS.Hom m n) :
    M.actLHom (CS.id C.unit) g = MS.comp (eqToHom (M.actL_unit m))
      (MS.comp g (eqToHom (M.actL_unit n).symm)) := by
  rw [← MS.comp_assoc, ← M.actLHom_unit, MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem actR_ununit {m n : MS.Obj} (g : MS.Hom m n) :
    M.actRHom g (CS.id C.unit) = MS.comp (eqToHom (M.actR_unit m))
      (MS.comp g (eqToHom (M.actR_unit n).symm)) := by
  rw [← MS.comp_assoc, ← M.actRHom_unit, MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]

def isoLl {A B : CS.Obj} (i : CatIso CS A B) (m : MS.Obj) : CatIso MS (M.actL A m) (M.actL B m) where
  hom := M.actLHom i.hom (MS.id m)
  inv := M.actLHom i.inv (MS.id m)
  hom_inv := by rw [← actL_comp_l, i.hom_inv, M.actL_id]
  inv_hom := by rw [← actL_comp_l, i.inv_hom, M.actL_id]
def isoLr (A : CS.Obj) {m n : MS.Obj} (i : CatIso MS m n) : CatIso MS (M.actL A m) (M.actL A n) where
  hom := M.actLHom (CS.id A) i.hom
  inv := M.actLHom (CS.id A) i.inv
  hom_inv := by rw [← actL_comp_r, i.hom_inv, M.actL_id]
  inv_hom := by rw [← actL_comp_r, i.inv_hom, M.actL_id]
def isoRl {m n : MS.Obj} (i : CatIso MS m n) (A : CS.Obj) : CatIso MS (M.actR m A) (M.actR n A) where
  hom := M.actRHom i.hom (CS.id A)
  inv := M.actRHom i.inv (CS.id A)
  hom_inv := by rw [← actR_comp_l, i.hom_inv, M.actR_id]
  inv_hom := by rw [← actR_comp_l, i.inv_hom, M.actR_id]
def isoRr (m : MS.Obj) {A B : CS.Obj} (i : CatIso CS A B) : CatIso MS (M.actR m A) (M.actR m B) where
  hom := M.actRHom (MS.id m) i.hom
  inv := M.actRHom (MS.id m) i.inv
  hom_inv := by rw [← actR_comp_r, i.hom_inv, M.actR_id]
  inv_hom := by rw [← actR_comp_r, i.inv_hom, M.actR_id]

theorem isoLl_hom {A B : CS.Obj} (i : CatIso CS A B) (m : MS.Obj) :
    (isoLl M i m).hom = M.actLHom i.hom (MS.id m) := rfl
theorem isoLr_hom (A : CS.Obj) {m n : MS.Obj} (i : CatIso MS m n) :
    (isoLr M A i).hom = M.actLHom (CS.id A) i.hom := rfl
theorem isoRl_hom {m n : MS.Obj} (i : CatIso MS m n) (A : CS.Obj) :
    (isoRl M i A).hom = M.actRHom i.hom (CS.id A) := rfl
theorem isoRr_hom (m : MS.Obj) {A B : CS.Obj} (i : CatIso CS A B) :
    (isoRr M m i).hom = M.actRHom (MS.id m) i.hom := rfl

theorem center_ext {X Y : RelCenterObj M} (h : X.obj = Y.obj)
    (hb : ∀ A, MS.comp (M.actLHom (CS.id A) (eqToHom h)) (Y.braid.iso A).hom =
      MS.comp (X.braid.iso A).hom (M.actRHom (eqToHom h) (CS.id A))) : X = Y := by
  obtain ⟨xo, xb⟩ := X
  obtain ⟨yo, yb⟩ := Y
  dsimp only at h
  subst h
  obtain ⟨xi, _, _, _⟩ := xb
  obtain ⟨yi, _, _, _⟩ := yb
  have : xi = yi := funext fun A => CatIso.ext' (by
    have := hb A
    simp only [eqToHom_self, M.actL_id, M.actR_id, MS.id_comp, MS.comp_id] at this
    exact this.symm)
  subst this
  rfl

theorem center_eqToHom_mor {X Y : RelCenterObj M} (h : X = Y) :
    (eqToHom (C := relCenterCat M) h).mor = eqToHom (congrArg RelCenterObj.obj h) := by
  subst h; rfl

theorem comp_mor {X Y Z : RelCenterObj M} (f : RelCenterHom X Y) (g : RelCenterHom Y Z) :
    ((relCenterCat M).comp f g).mor = MS.comp f.mor g.mor := rfl
theorem id_mor (X : RelCenterObj M) : ((relCenterCat M).id X).mor = MS.id X.obj := rfl

theorem chom_ext {X Y : RelCenterObj M} {f g : RelCenterHom X Y} (h : f.mor = g.mor) : f = g := by
  cases f; cases g; cases h; rfl

theorem chom_sq {X Y Z W : RelCenterObj M} (f : RelCenterHom X Y) (h : Y = W) (h' : X = Z)
    (g : RelCenterHom Z W)
    (H : MS.comp f.mor (eqToHom (congrArg RelCenterObj.obj h)) =
      MS.comp (eqToHom (congrArg RelCenterObj.obj h')) g.mor) :
    (relCenterCat M).comp f (eqToHom h) = (relCenterCat M).comp (eqToHom h') g :=
  by subst h; subst h'; exact chom_ext M H

theorem chom_tri {X Y W : RelCenterObj M} (f : RelCenterHom X Y) (h : Y = W) (h' : X = W)
    (H : MS.comp f.mor (eqToHom (congrArg RelCenterObj.obj h)) = eqToHom (congrArg RelCenterObj.obj h')) :
    (relCenterCat M).comp f (eqToHom h) = eqToHom h' := by
  subst h; subst h'; exact chom_ext M H


theorem actL_retensor {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) (g : MS.Hom m n) :
    M.actLHom f1 (M.actLHom f2 g) = MS.comp (eqToHom (M.actL_assoc A1 B1 m).symm)
      (MS.comp (M.actLHom (C.tensorHom f1 f2) g) (eqToHom (M.actL_assoc A2 B2 n))) := by
  rw [actL_untensor]; simp only [← MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.id_comp]
  simp only [MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem actR_retensor {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (g : MS.Hom m n) (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) :
    M.actRHom (M.actRHom g f1) f2 = MS.comp (eqToHom (M.actR_assoc m A1 B1).symm)
      (MS.comp (M.actRHom g (C.tensorHom f1 f2)) (eqToHom (M.actR_assoc n A2 B2))) := by
  rw [actR_untensor]; simp only [← MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.id_comp]
  simp only [MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]
theorem act_remid {A1 A2 B1 B2 : CS.Obj} {m n : MS.Obj}
    (f1 : CS.Hom A1 A2) (g : MS.Hom m n) (f2 : CS.Hom B1 B2) :
    M.actLHom f1 (M.actRHom g f2) = MS.comp (eqToHom (M.act_mid A1 m B1).symm)
      (MS.comp (M.actRHom (M.actLHom f1 g) f2) (eqToHom (M.act_mid A2 n B2))) := by
  rw [act_unmid]; simp only [← MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.id_comp]
  simp only [MS.comp_assoc, eqToHom_trans, eqToHom_self, MS.comp_id]

theorem hb_unit {m : MS.Obj} (b : RelHalfBraiding M m) :
    (b.iso C.unit).hom = eqToHom ((M.actL_unit m).trans (M.actR_unit m).symm) := by
  have := (comp_eqToHom_iff _ _ _).1 b.unit_eq
  rw [this, eqToHom_trans]

theorem hb_hex {m : MS.Obj} (b : RelHalfBraiding M m) (A B : CS.Obj) :
    (b.iso (C.tensorObj A B)).hom = MS.comp (eqToHom (M.actL_assoc A B m))
        (MS.comp (M.actLHom (CS.id A) (b.iso B).hom)
          (MS.comp (eqToHom (M.act_mid A m B).symm)
            (MS.comp (M.actRHom (b.iso A).hom (CS.id B)) (eqToHom (M.actR_assoc m A B).symm)))) := by
  have := (comp_eqToHom_iff _ _ _).1 (b.hexagon A B)
  rw [this]; simp only [comp_assoc']

theorem actL_untensor_id (A B : CS.Obj) {m n : MS.Obj} (g : MS.Hom m n) :
    M.actLHom (CS.id (C.tensorObj A B)) g = MS.comp (eqToHom (M.actL_assoc A B m))
      (MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id B) g)) (eqToHom (M.actL_assoc A B n).symm)) := by
  rw [← C.tensor_id, actL_untensor]

theorem L_xchg {A X Y : CS.Obj} {m n : MS.Obj} (g : MS.Hom m n) (f : CS.Hom (C.tensorObj A X) Y)
    (p : M.actL A (M.actL X n) = M.actL (C.tensorObj A X) n) {W : MS.Obj} (h : MS.Hom (M.actL Y n) W) :
    MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id X) g))
      (MS.comp (eqToHom p) (MS.comp (M.actLHom f (MS.id n)) h)) =
    MS.comp (eqToHom (M.actL_assoc A X m).symm)
      (MS.comp (M.actLHom f (MS.id m)) (MS.comp (M.actLHom (CS.id Y) g) h)) := by
  rw [actL_retensor, C.tensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actLHom (CS.id _) g), ← actL_xchg, comp_assoc']

theorem actR_untensor_id {m n : MS.Obj} (g : MS.Hom m n) (A B : CS.Obj) :
    M.actRHom g (CS.id (C.tensorObj A B)) = MS.comp (eqToHom (M.actR_assoc m A B))
      (MS.comp (M.actRHom (M.actRHom g (CS.id A)) (CS.id B)) (eqToHom (M.actR_assoc n A B).symm)) := by
  rw [← C.tensor_id, actR_untensor]

theorem R_xchg {A D Y B : CS.Obj} {m0 n : MS.Obj} (f : CS.Hom D (C.tensorObj Y B))
    (g : MS.Hom (M.actL A m0) n)
    (p : M.actL A (M.actR m0 (C.tensorObj Y B)) = M.actR (M.actR (M.actL A m0) Y) B)
    {W : MS.Obj} (h : MS.Hom (M.actR (M.actR n Y) B) W) :
    MS.comp (M.actLHom (CS.id A) (M.actRHom (MS.id m0) f))
      (MS.comp (eqToHom p) (MS.comp (M.actRHom (M.actRHom g (CS.id Y)) (CS.id B)) h)) =
    MS.comp (eqToHom (M.act_mid A m0 D).symm)
      (MS.comp (M.actRHom g (CS.id D)) (MS.comp (M.actRHom (MS.id n) f)
        (MS.comp (eqToHom (M.actR_assoc n Y B)) h))) := by
  rw [act_remid, actL_idid, actR_retensor, C.tensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (MS.id _) f), ← actR_xchg, comp_assoc']

theorem inv_comm {X Y : RelCenterObj M} (i : CatIso MS X.obj Y.obj)
    (hc : ∀ A, MS.comp (M.actLHom (CS.id A) i.hom) (Y.braid.iso A).hom =
      MS.comp (X.braid.iso A).hom (M.actRHom i.hom (CS.id A))) (A : CS.Obj) :
    MS.comp (M.actLHom (CS.id A) i.inv) (X.braid.iso A).hom =
      MS.comp (Y.braid.iso A).hom (M.actRHom i.inv (CS.id A)) := by
  calc MS.comp (M.actLHom (CS.id A) i.inv) (X.braid.iso A).hom
      = MS.comp (MS.comp (M.actLHom (CS.id A) i.inv) (X.braid.iso A).hom)
          (MS.comp (M.actRHom i.hom (CS.id A)) (M.actRHom i.inv (CS.id A))) := by
        rw [← actR_comp_l, i.hom_inv, actR_idid, comp_id']
    _ = MS.comp (M.actLHom (CS.id A) i.inv)
          (MS.comp (MS.comp (X.braid.iso A).hom (M.actRHom i.hom (CS.id A))) (M.actRHom i.inv (CS.id A))) := by
        simp only [comp_assoc']
    _ = MS.comp (M.actLHom (CS.id A) i.inv)
          (MS.comp (MS.comp (M.actLHom (CS.id A) i.hom) (Y.braid.iso A).hom) (M.actRHom i.inv (CS.id A))) := by
        rw [hc]
    _ = MS.comp (Y.braid.iso A).hom (M.actRHom i.inv (CS.id A)) := by
        rw [← comp_assoc', ← comp_assoc', ← actL_comp_r, i.inv_hom, actL_idid, id_comp']

def cIso {X Y : RelCenterObj M} (i : CatIso MS X.obj Y.obj)
    (hc : ∀ A, MS.comp (M.actLHom (CS.id A) i.hom) (Y.braid.iso A).hom =
      MS.comp (X.braid.iso A).hom (M.actRHom i.hom (CS.id A))) : CatIso (relCenterCat M) X Y where
  hom := ⟨i.hom, hc⟩
  inv := ⟨i.inv, inv_comm M i hc⟩
  hom_inv := chom_ext M i.hom_inv
  inv_hom := chom_ext M i.inv_hom

end Bimod

section Tens
variable {CS : SmallCat} (C : StrictMonOn CS)
theorem tensor_ununit_l {A B : CS.Obj} (g : CS.Hom A B) :
    C.tensorHom (CS.id C.unit) g = CS.comp (eqToHom (C.unit_left A))
      (CS.comp g (eqToHom (C.unit_left B).symm)) := by
  rw [← CS.comp_assoc, ← C.tensorHom_unit_left, CS.comp_assoc, eqToHom_trans, eqToHom_self, CS.comp_id]
theorem tensor_ununit_r {A B : CS.Obj} (g : CS.Hom A B) :
    C.tensorHom g (CS.id C.unit) = CS.comp (eqToHom (C.unit_right A))
      (CS.comp g (eqToHom (C.unit_right B).symm)) := by
  rw [← CS.comp_assoc, ← C.tensorHom_unit_right, CS.comp_assoc, eqToHom_trans, eqToHom_self, CS.comp_id]
theorem tensor_eq_r (A : CS.Obj) {m n : CS.Obj} (p : m = n) :
    C.tensorHom (CS.id A) (eqToHom p) = eqToHom (congrArg (C.tensorObj A) p) := by
  subst p; exact C.tensor_id A m
theorem tensor_eq_l {A B : CS.Obj} (p : A = B) (m : CS.Obj) :
    C.tensorHom (eqToHom p) (CS.id m) = eqToHom (congrArg (fun a => C.tensorObj a m) p) := by
  subst p; exact C.tensor_id A m
end Tens

section Center
variable {CS : SmallCat} {C : StrictMonOn CS}

abbrev ZO (C : StrictMonOn CS) := RelCenterObj (regBimod C)

def zb (X : ZO C) (A : CS.Obj) : CatIso CS (C.tensorObj A X.obj) (C.tensorObj X.obj A) :=
  X.braid.iso A

theorem zb_nat (X : ZO C) {A B : CS.Obj} (f : CS.Hom A B) :
    CS.comp (C.tensorHom f (CS.id X.obj)) (zb X B).hom =
      CS.comp (zb X A).hom (C.tensorHom (CS.id X.obj) f) := X.braid.naturality f

theorem zb_unit (X : ZO C) :
    CS.comp (zb X C.unit).hom (eqToHom (C.unit_right X.obj)) = eqToHom (C.unit_left X.obj) :=
  X.braid.unit_eq

theorem zb_hex (X : ZO C) (A B : CS.Obj) :
    CS.comp (zb X (C.tensorObj A B)).hom (eqToHom (C.tensor_assoc X.obj A B).symm) =
      CS.comp (eqToHom (C.tensor_assoc A B X.obj))
        (CS.comp (C.tensorHom (CS.id A) (zb X B).hom)
          (CS.comp (eqToHom (C.tensor_assoc A X.obj B).symm)
            (C.tensorHom (zb X A).hom (CS.id B)))) := X.braid.hexagon A B

theorem zb_unit' (X : ZO C) :
    (zb X C.unit).hom = eqToHom ((C.unit_left X.obj).trans (C.unit_right X.obj).symm) := by
  have := (comp_eqToHom_iff _ _ _).1 (zb_unit X)
  rw [this, eqToHom_trans]

theorem zb_hex' (X : ZO C) (A B : CS.Obj) :
    (zb X (C.tensorObj A B)).hom = CS.comp (eqToHom (C.tensor_assoc A B X.obj))
        (CS.comp (C.tensorHom (CS.id A) (zb X B).hom)
          (CS.comp (eqToHom (C.tensor_assoc A X.obj B).symm)
            (CS.comp (C.tensorHom (zb X A).hom (CS.id B)) (eqToHom (C.tensor_assoc X.obj A B))))) := by
  have := (comp_eqToHom_iff _ _ _).1 (zb_hex X A B)
  rw [this]; simp only [comp_assoc']

theorem zhom_comm {X Y : ZO C} (f : RelCenterHom X Y) (A : CS.Obj) :
    CS.comp (C.tensorHom (CS.id A) f.mor) (zb Y A).hom =
      CS.comp (zb X A).hom (C.tensorHom f.mor (CS.id A)) := f.comm A

variable {MS : SmallCat} (M : BimodOn C MS)

def lbHom (X : ZO C) (m : RelCenterObj M) (A : CS.Obj) :
    MS.Hom (M.actL A (M.actL X.obj m.obj)) (M.actR (M.actL X.obj m.obj) A) :=
  MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
    (MS.comp (M.actLHom (zb X A).hom (MS.id m.obj))
      (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
        (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
          (eqToHom (M.act_mid X.obj m.obj A).symm))))

theorem lb_nat (X : ZO C) (m : RelCenterObj M) {A B : CS.Obj} (f : CS.Hom A B) :
    MS.comp (M.actLHom f (MS.id (M.actL X.obj m.obj))) (lbHom M X m B) =
      MS.comp (lbHom M X m A) (M.actRHom (MS.id (M.actL X.obj m.obj)) f) := by
  unfold lbHom
  rw [← actL_idid M X.obj m.obj, actL_retensor, act_unmid]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actLHom (C.tensorHom f (CS.id X.obj)) (MS.id m.obj)), ← actL_comp_l,
    zb_nat, actL_comp_l, actL_untensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actLHom (CS.id X.obj) (M.actLHom f (MS.id m.obj))), ← actL_comp_r,
    m.braid.naturality f, actL_comp_r]
  simp only [comp_assoc']

theorem lb_unit (X : ZO C) (m : RelCenterObj M) :
    MS.comp (lbHom M X m C.unit) (eqToHom (M.actR_unit (M.actL X.obj m.obj))) =
      eqToHom (M.actL_unit (M.actL X.obj m.obj)) := by
  unfold lbHom
  rw [zb_unit', hb_unit, actL_eq_l, actL_eq_r]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

theorem lb_hex (X : ZO C) (m : RelCenterObj M) (A B : CS.Obj) :
    MS.comp (lbHom M X m (C.tensorObj A B)) (eqToHom (M.actR_assoc (M.actL X.obj m.obj) A B)) =
      MS.comp (eqToHom (M.actL_assoc A B (M.actL X.obj m.obj)))
        (MS.comp (M.actLHom (CS.id A) (lbHom M X m B))
          (MS.comp (eqToHom (M.act_mid A (M.actL X.obj m.obj) B).symm)
            (M.actRHom (lbHom M X m A) (CS.id B)))) := by
  unfold lbHom
  rw [zb_hex', hb_hex]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]
  rw [L_xchg, actL_untensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id']

def rbHom (m : RelCenterObj M) (Y : ZO C) (A : CS.Obj) :
    MS.Hom (M.actL A (M.actR m.obj Y.obj)) (M.actR (M.actR m.obj Y.obj) A) :=
  MS.comp (eqToHom (M.act_mid A m.obj Y.obj).symm)
    (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id Y.obj))
      (MS.comp (eqToHom (M.actR_assoc m.obj A Y.obj).symm)
        (MS.comp (M.actRHom (MS.id m.obj) (zb Y A).hom)
          (eqToHom (M.actR_assoc m.obj Y.obj A)))))

theorem rb_nat (m : RelCenterObj M) (Y : ZO C) {A B : CS.Obj} (f : CS.Hom A B) :
    MS.comp (M.actLHom f (MS.id (M.actR m.obj Y.obj))) (rbHom M m Y B) =
      MS.comp (rbHom M m Y A) (M.actRHom (MS.id (M.actR m.obj Y.obj)) f) := by
  unfold rbHom
  rw [← actR_idid M m.obj Y.obj, act_remid, actR_retensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (M.actLHom f (MS.id m.obj)) (CS.id Y.obj)), ← actR_comp_l,
    m.braid.naturality f, actR_comp_l, actR_retensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (MS.id m.obj) (C.tensorHom f (CS.id Y.obj))), ← actR_comp_r,
    zb_nat, actR_comp_r]
  simp only [comp_assoc']

theorem rb_unit (m : RelCenterObj M) (Y : ZO C) :
    MS.comp (rbHom M m Y C.unit) (eqToHom (M.actR_unit (M.actR m.obj Y.obj))) =
      eqToHom (M.actL_unit (M.actR m.obj Y.obj)) := by
  unfold rbHom
  rw [zb_unit', hb_unit, actR_eq_l, actR_eq_r]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

theorem rb_hex (m : RelCenterObj M) (Y : ZO C) (A B : CS.Obj) :
    MS.comp (rbHom M m Y (C.tensorObj A B)) (eqToHom (M.actR_assoc (M.actR m.obj Y.obj) A B)) =
      MS.comp (eqToHom (M.actL_assoc A B (M.actR m.obj Y.obj)))
        (MS.comp (M.actLHom (CS.id A) (rbHom M m Y B))
          (MS.comp (eqToHom (M.act_mid A (M.actR m.obj Y.obj) B).symm)
            (M.actRHom (rbHom M m Y A) (CS.id B)))) := by
  unfold rbHom
  rw [zb_hex', hb_hex]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]
  rw [R_xchg, actR_untensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id']

theorem lh1_comm {X X' : ZO C} (f : RelCenterHom X X') (m : RelCenterObj M) (A : CS.Obj) :
    MS.comp (M.actLHom (CS.id A) (M.actLHom f.mor (MS.id m.obj))) (lbHom M X' m A) =
      MS.comp (lbHom M X m A) (M.actRHom (M.actLHom f.mor (MS.id m.obj)) (CS.id A)) := by
  unfold lbHom
  rw [actL_retensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actLHom (C.tensorHom (CS.id A) f.mor) (MS.id m.obj)), ← actL_comp_l,
    zhom_comm, actL_comp_l]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]
  rw [← comp_assoc' (M.actLHom f.mor _), actL_xchg, comp_assoc']

theorem lh2_comm (X : ZO C) {m m' : RelCenterObj M} (g : RelCenterHom m m') (A : CS.Obj) :
    MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id X.obj) g.mor)) (lbHom M X m' A) =
      MS.comp (lbHom M X m A) (M.actRHom (M.actLHom (CS.id X.obj) g.mor) (CS.id A)) := by
  unfold lbHom
  rw [L_xchg, actL_untensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) g.mor)), ← actL_comp_r,
    g.comm A, actL_comp_r]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]

theorem rh1_comm {m m' : RelCenterObj M} (g : RelCenterHom m m') (Y : ZO C) (A : CS.Obj) :
    MS.comp (M.actLHom (CS.id A) (M.actRHom g.mor (CS.id Y.obj))) (rbHom M m' Y A) =
      MS.comp (rbHom M m Y A) (M.actRHom (M.actRHom g.mor (CS.id Y.obj)) (CS.id A)) := by
  unfold rbHom
  rw [act_remid]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (M.actLHom (CS.id A) g.mor) (CS.id Y.obj)), ← actR_comp_l,
    g.comm A, actR_comp_l, actR_retensor, C.tensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom g.mor (CS.id _)), actR_xchg, comp_assoc', actR_untensor_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]

theorem rh2_comm (m : RelCenterObj M) {Y Y' : ZO C} (f : RelCenterHom Y Y') (A : CS.Obj) :
    MS.comp (M.actLHom (CS.id A) (M.actRHom (MS.id m.obj) f.mor)) (rbHom M m Y' A) =
      MS.comp (rbHom M m Y A) (M.actRHom (M.actRHom (MS.id m.obj) f.mor) (CS.id A)) := by
  unfold rbHom
  rw [act_remid, actL_idid]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (MS.id _) f.mor), ← actR_xchg, comp_assoc',
    ← actR_idid M m.obj A, actR_retensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [← comp_assoc' (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) f.mor)), ← actR_comp_r,
    zhom_comm, actR_comp_r]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]

abbrev unitZ (C : StrictMonOn CS) : ZO C where
  obj := C.unit
  braid :=
    { iso := fun A => isoEq ((C.unit_right A).trans (C.unit_left A).symm)
      naturality := fun {A B} f => by
        show CS.comp (C.tensorHom f (CS.id C.unit)) (eqToHom ((C.unit_right B).trans (C.unit_left B).symm)) =
          CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm)) (C.tensorHom (CS.id C.unit) f)
        rw [tensor_ununit_l, tensor_ununit_r]
        simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans]
      unit_eq := eqToHom_trans ((C.unit_right C.unit).trans (C.unit_left C.unit).symm) (C.unit_right C.unit)
      hexagon := fun A B => by
        show CS.comp (eqToHom ((C.unit_right (C.tensorObj A B)).trans (C.unit_left _).symm))
            (eqToHom (C.tensor_assoc C.unit A B).symm) =
          CS.comp (eqToHom (C.tensor_assoc A B C.unit))
            (CS.comp (C.tensorHom (CS.id A) (eqToHom ((C.unit_right B).trans (C.unit_left B).symm)))
              (CS.comp (eqToHom (C.tensor_assoc A C.unit B).symm)
                (C.tensorHom (eqToHom ((C.unit_right A).trans (C.unit_left A).symm)) (CS.id B))))
        rw [tensor_eq_r, tensor_eq_l]
        simp only [eqToHom_trans] }

abbrev lObj (X : ZO C) (m : RelCenterObj M) : RelCenterObj M where
  obj := M.actL X.obj m.obj
  braid :=
    { iso := fun A => isoTrans (isoEq (M.actL_assoc A X.obj m.obj).symm)
        (isoTrans (isoLl M (zb X A) m.obj) (isoTrans (isoEq (M.actL_assoc X.obj A m.obj))
          (isoTrans (isoLr M X.obj (m.braid.iso A)) (isoEq (M.act_mid X.obj m.obj A).symm))))
      naturality := fun f => lb_nat M X m f
      unit_eq := lb_unit M X m
      hexagon := fun A B => lb_hex M X m A B }

abbrev rObj (m : RelCenterObj M) (Y : ZO C) : RelCenterObj M where
  obj := M.actR m.obj Y.obj
  braid :=
    { iso := fun A => isoTrans (isoEq (M.act_mid A m.obj Y.obj).symm)
        (isoTrans (isoRl M (m.braid.iso A) Y.obj) (isoTrans (isoEq (M.actR_assoc m.obj A Y.obj).symm)
          (isoTrans (isoRr M m.obj (zb Y A)) (isoEq (M.actR_assoc m.obj Y.obj A)))))
      naturality := fun f => rb_nat M m Y f
      unit_eq := rb_unit M m Y
      hexagon := fun A B => rb_hex M m Y A B }

theorem lObj_hom (X : ZO C) (m : RelCenterObj M) (A : CS.Obj) :
    ((lObj M X m).braid.iso A).hom = lbHom M X m A := rfl
theorem rObj_hom (m : RelCenterObj M) (Y : ZO C) (A : CS.Obj) :
    ((rObj M m Y).braid.iso A).hom = rbHom M m Y A := rfl

def lHom {X X' : ZO C} {m m' : RelCenterObj M} (f : RelCenterHom X X') (g : RelCenterHom m m') :
    RelCenterHom (lObj M X m) (lObj M X' m') where
  mor := M.actLHom f.mor g.mor
  comm := fun A => by
    have := ((relCenterCat M).comp (X := lObj M X m) (Y := lObj M X' m) (Z := lObj M X' m')
      ⟨_, lh1_comm M f m⟩ ⟨_, lh2_comm M X' g⟩).comm A
    rw [actL_split M f.mor g.mor]; exact this

def rHom {m m' : RelCenterObj M} {Y Y' : ZO C} (g : RelCenterHom m m') (f : RelCenterHom Y Y') :
    RelCenterHom (rObj M m Y) (rObj M m' Y') where
  mor := M.actRHom g.mor f.mor
  comm := fun A => by
    have := ((relCenterCat M).comp (X := rObj M m Y) (Y := rObj M m' Y) (Z := rObj M m' Y')
      ⟨_, rh1_comm M g Y⟩ ⟨_, rh2_comm M m' f⟩).comm A
    rw [actR_split M g.mor f.mor]; exact this

theorem zb_unitZ (A : CS.Obj) :
    (zb (unitZ C) A).hom = eqToHom (show C.tensorObj A (unitZ C).obj = C.tensorObj (unitZ C).obj A from
      (C.unit_right A).trans (C.unit_left A).symm) := rfl

theorem L_unit (m : RelCenterObj M) : lObj M (unitZ C) m = m := by
  refine center_ext M (M.actL_unit m.obj) fun A => ?_
  rw [lObj_hom]
  unfold lbHom
  rw [zb_unitZ]
  rw [actL_eq_l, actL_ununit]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]

theorem R_unit (m : RelCenterObj M) : rObj M m (unitZ C) = m := by
  refine center_ext M (M.actR_unit m.obj) fun A => ?_
  rw [rObj_hom]
  unfold rbHom
  rw [zb_unitZ]
  rw [actR_eq_r, actR_ununit]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid]

abbrev tensorZ (X Y : ZO C) : ZO C := ⟨C.tensorObj X.obj Y.obj, (lObj (regBimod C) X Y).braid⟩

theorem zb_tensor (X Y : ZO C) (A : CS.Obj) :
    (zb (tensorZ X Y) A).hom = CS.comp (eqToHom (C.tensor_assoc A X.obj Y.obj).symm)
      (CS.comp (C.tensorHom (zb X A).hom (CS.id Y.obj)) (CS.comp (eqToHom (C.tensor_assoc X.obj A Y.obj))
        (CS.comp (C.tensorHom (CS.id X.obj) (zb Y A).hom) (eqToHom (C.tensor_assoc X.obj Y.obj A).symm)))) :=
  rfl

theorem L_assoc (X Y : ZO C) (m : RelCenterObj M) :
    lObj M (tensorZ X Y) m = lObj M X (lObj M Y m) := by
  refine center_ext M (M.actL_assoc X.obj Y.obj m.obj) fun A => ?_
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom]
  rw [zb_tensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, actL_untensor_id, actR_untensor_id]

theorem R_assoc (m : RelCenterObj M) (X Y : ZO C) :
    rObj M m (tensorZ X Y) = rObj M (rObj M m X) Y := by
  refine center_ext M (M.actR_assoc m.obj X.obj Y.obj) fun A => ?_
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom]
  rw [zb_tensor]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, actL_untensor_id, actR_untensor_id]

theorem mid_eq (X : ZO C) (m : RelCenterObj M) (Y : ZO C) :
    rObj M (lObj M X m) Y = lObj M X (rObj M m Y) := by
  refine center_ext M (M.act_mid X.obj m.obj Y.obj) fun A => ?_
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, actL_untensor_id, actR_untensor_id]
  rw [← actL_idid M X.obj m.obj, act_unmid]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']

def ZC (C : StrictMonOn CS) : StrictMonOn (relCenterCat (regBimod C)) where
  tensorObj := tensorZ
  tensorHom f g := lHom (regBimod C) f g
  unit := unitZ C
  tensor_id X Y := chom_ext (regBimod C) (C.tensor_id X.obj Y.obj)
  tensor_comp f1 g1 f2 g2 := chom_ext (regBimod C) (C.tensor_comp f1.mor g1.mor f2.mor g2.mor)
  tensor_assoc X Y Z := L_assoc (regBimod C) X Y Z
  unit_left X := L_unit (regBimod C) X
  unit_right X := R_unit (regBimod C) X
  tensorHom_assoc f1 f2 f3 := chom_sq (regBimod C) _ _ _ _ (C.tensorHom_assoc f1.mor f2.mor f3.mor)
  tensorHom_unit_left f := chom_sq (regBimod C) _ _ _ _ (C.tensorHom_unit_left f.mor)
  tensorHom_unit_right f := chom_sq (regBimod C) _ _ _ _ (C.tensorHom_unit_right f.mor)

def mkZM : BimodOn (ZC C) (relCenterCat M) where
  actL := lObj M
  actR := rObj M
  actLHom f g := lHom M f g
  actRHom g f := rHom M g f
  actL_id A m := chom_ext M (M.actL_id A.obj m.obj)
  actR_id m A := chom_ext M (M.actR_id m.obj A.obj)
  actL_comp f1 f2 g1 g2 := chom_ext M (M.actL_comp f1.mor f2.mor g1.mor g2.mor)
  actR_comp g1 g2 f1 f2 := chom_ext M (M.actR_comp g1.mor g2.mor f1.mor f2.mor)
  actL_unit m := L_unit M m
  actR_unit m := R_unit M m
  actL_assoc A B m := L_assoc M A B m
  actR_assoc m A B := R_assoc M m A B
  act_mid A m B := mid_eq M A m B
  actLHom_unit g := chom_sq M _ _ _ _ (M.actLHom_unit g.mor)
  actRHom_unit g := chom_sq M _ _ _ _ (M.actRHom_unit g.mor)
  actLHom_assoc f1 f2 g := chom_sq M _ _ _ _ (M.actLHom_assoc f1.mor f2.mor g.mor)
  actRHom_assoc g f1 f2 := chom_sq M _ _ _ _ (M.actRHom_assoc g.mor f1.mor f2.mor)
  act_mid_hom f1 g f2 := chom_sq M _ _ _ _ (M.act_mid_hom f1.mor g.mor f2.mor)

end Center

section FZ
variable {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS} {M1 : BimodOn C M1S} {M2 : BimodOn C M2S}
  {N : BimodOn C NS} (F : BalancedBimodFunctor M1 M2 N)

abbrev fm {a a' : M1S.Obj} {b b' : M2S.Obj} (f : M1S.Hom a a') (g : M2S.Hom b b') :
    NS.Hom (F.functor.obj (a, b)) (F.functor.obj (a', b')) :=
  F.functor.map ((f, g) : (prodCat M1S M2S).Hom (a, b) (a', b'))

theorem fm_comp {a a' a'' : M1S.Obj} {b b' b'' : M2S.Obj} (f : M1S.Hom a a') (f' : M1S.Hom a' a'')
    (g : M2S.Hom b b') (g' : M2S.Hom b' b'') :
    fm F (M1S.comp f f') (M2S.comp g g') = NS.comp (fm F f g) (fm F f' g') :=
  F.functor.map_comp ((f, g) : (prodCat M1S M2S).Hom (a, b) (a', b'))
    ((f', g') : (prodCat M1S M2S).Hom (a', b') (a'', b''))

theorem fm_idid (a : M1S.Obj) (b : M2S.Obj) :
    fm F (M1S.id a) (M2S.id b) = NS.id (F.functor.obj (a, b)) := F.functor.map_id (a, b)

theorem fm_comp1 {a a' a'' : M1S.Obj} (f : M1S.Hom a a') (f' : M1S.Hom a' a'') (b : M2S.Obj) :
    fm F (M1S.comp f f') (M2S.id b) = NS.comp (fm F f (M2S.id b)) (fm F f' (M2S.id b)) := by
  rw [← fm_comp, M2S.id_comp]
theorem fm_comp2 (a : M1S.Obj) {b b' b'' : M2S.Obj} (g : M2S.Hom b b') (g' : M2S.Hom b' b'') :
    fm F (M1S.id a) (M2S.comp g g') = NS.comp (fm F (M1S.id a) g) (fm F (M1S.id a) g') := by
  rw [← fm_comp, M1S.id_comp]
theorem fm_split {a a' : M1S.Obj} {b b' : M2S.Obj} (f : M1S.Hom a a') (g : M2S.Hom b b') :
    fm F f g = NS.comp (fm F f (M2S.id b)) (fm F (M1S.id a') g) := by
  rw [← fm_comp, M1S.comp_id, M2S.id_comp]
theorem fm_xchg {a a' : M1S.Obj} {b b' : M2S.Obj} (f : M1S.Hom a a') (g : M2S.Hom b b') :
    NS.comp (fm F f (M2S.id b)) (fm F (M1S.id a') g) = NS.comp (fm F (M1S.id a) g) (fm F f (M2S.id b')) := by
  rw [← fm_comp, ← fm_comp, M1S.comp_id, M2S.id_comp, M1S.id_comp, M2S.comp_id]
theorem fm_eq1 {a a' : M1S.Obj} (p : a = a') (b : M2S.Obj) :
    fm F (eqToHom p) (M2S.id b) = eqToHom (congrArg (fun x => F.functor.obj (x, b)) p) := by
  subst p; exact fm_idid F a b
theorem fm_eq2 (a : M1S.Obj) {b b' : M2S.Obj} (p : b = b') :
    fm F (M1S.id a) (eqToHom p) = eqToHom (congrArg (fun y => F.functor.obj (a, y)) p) := by
  subst p; exact fm_idid F a b

theorem F_actL_out {A B : CS.Obj} {m1 m1' : M1S.Obj} {m2 m2' : M2S.Obj}
    (g : CS.Hom A B) (f1 : M1S.Hom m1 m1') (f2 : M2S.Hom m2 m2') :
    N.actLHom g (fm F f1 f2) = NS.comp (eqToHom (F.actL_obj A m1 m2))
      (NS.comp (fm F (M1.actLHom g f1) f2) (eqToHom (F.actL_obj B m1' m2').symm)) := by
  rw [← NS.comp_assoc, ← F.actL_hom, NS.comp_assoc, eqToHom_trans, eqToHom_self, NS.comp_id]
theorem F_actR_out {A B : CS.Obj} {m1 m1' : M1S.Obj} {m2 m2' : M2S.Obj}
    (f1 : M1S.Hom m1 m1') (f2 : M2S.Hom m2 m2') (g : CS.Hom A B) :
    N.actRHom (fm F f1 f2) g = NS.comp (eqToHom (F.actR_obj m1 m2 A))
      (NS.comp (fm F f1 (M2.actRHom f2 g)) (eqToHom (F.actR_obj m1' m2' B).symm)) := by
  rw [← NS.comp_assoc, ← F.actR_hom, NS.comp_assoc, eqToHom_trans, eqToHom_self, NS.comp_id]
theorem F_actL_out_id {A B : CS.Obj} (g : CS.Hom A B) (m1 : M1S.Obj) (m2 : M2S.Obj) :
    N.actLHom g (NS.id (F.functor.obj (m1, m2))) = NS.comp (eqToHom (F.actL_obj A m1 m2))
      (NS.comp (fm F (M1.actLHom g (M1S.id m1)) (M2S.id m2)) (eqToHom (F.actL_obj B m1 m2).symm)) := by
  rw [← fm_idid, F_actL_out]
theorem F_actR_out_id (m1 : M1S.Obj) (m2 : M2S.Obj) {A B : CS.Obj} (g : CS.Hom A B) :
    N.actRHom (NS.id (F.functor.obj (m1, m2))) g = NS.comp (eqToHom (F.actR_obj m1 m2 A))
      (NS.comp (fm F (M1S.id m1) (M2.actRHom (M2S.id m2) g)) (eqToHom (F.actR_obj m1 m2 B).symm)) := by
  rw [← fm_idid, F_actR_out]

theorem bal_actL_out (A : CS.Obj) (m1 : M1S.Obj) (B : CS.Obj) (m2 : M2S.Obj) :
    N.actLHom (CS.id A) (F.bal m1 B m2).hom =
      NS.comp (eqToHom (F.actL_obj A (M1.actR m1 B) m2))
        (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, m2)) (M1.act_mid A m1 B)).symm)
          (NS.comp (F.bal (M1.actL A m1) B m2).hom (eqToHom (F.actL_obj A m1 (M2.actL B m2)).symm))) := by
  have := (comp_eqToHom_iff _ _ _).1 (F.bal_actL A m1 B m2)
  exact this.trans ((NS.comp_assoc _ _ _).trans (congrArg _ (NS.comp_assoc _ _ _)))
theorem bal_actR_out (m1 : M1S.Obj) (A : CS.Obj) (m2 : M2S.Obj) (B : CS.Obj) :
    N.actRHom (F.bal m1 A m2).hom (CS.id B) =
      NS.comp (eqToHom (F.actR_obj (M1.actR m1 A) m2 B))
        (NS.comp (F.bal m1 A (M2.actR m2 B)).hom
          (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (m1, y)) (M2.act_mid A m2 B)).symm)
            (eqToHom (F.actR_obj m1 (M2.actL A m2) B).symm))) := by
  have := (comp_eqToHom_iff _ _ _).1 (F.bal_actR m1 A m2 B)
  exact this.trans ((NS.comp_assoc _ _ _).trans (congrArg _ (NS.comp_assoc _ _ _)))
theorem bal_unit' (m1 : M1S.Obj) (m2 : M2S.Obj) :
    (F.bal m1 C.unit m2).hom = eqToHom ((congrArg (fun x => F.functor.obj (x, m2)) (M1.actR_unit m1)).trans
      (congrArg (fun y => F.functor.obj (m1, y)) (M2.actL_unit m2)).symm) := by
  have := (comp_eqToHom_iff _ _ _).1 (F.bal_unit m1 m2)
  rw [this, eqToHom_trans]
theorem bal_pent' (m1 : M1S.Obj) (A B : CS.Obj) (m2 : M2S.Obj) :
    (F.bal m1 (C.tensorObj A B) m2).hom =
      NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, m2)) (M1.actR_assoc m1 A B)))
        (NS.comp (F.bal (M1.actR m1 A) B m2).hom (NS.comp (F.bal m1 A (M2.actL B m2)).hom
          (eqToHom (congrArg (fun y => F.functor.obj (m1, y)) (M2.actL_assoc A B m2)).symm))) := by
  have := (comp_eqToHom_iff _ _ _).1 (F.bal_pentagon m1 A B m2)
  rw [this]; simp only [NS.comp_assoc]
theorem bal_nat' {m1 m1' : M1S.Obj} {A B : CS.Obj} {m2 m2' : M2S.Obj}
    (f1 : M1S.Hom m1 m1') (g : CS.Hom A B) (f2 : M2S.Hom m2 m2') {W : NS.Obj}
    (h : NS.Hom (F.functor.obj (m1', M2.actL B m2')) W) :
    NS.comp (fm F (M1.actRHom f1 g) f2) (NS.comp (F.bal m1' B m2').hom h) =
      NS.comp (F.bal m1 A m2).hom (NS.comp (fm F f1 (M2.actLHom g f2)) h) := by
  rw [← NS.comp_assoc, F.bal_nat, NS.comp_assoc]

def fbHom (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A : CS.Obj) :
    NS.Hom (N.actL A (F.functor.obj (x1.obj, x2.obj))) (N.actR (F.functor.obj (x1.obj, x2.obj)) A) :=
  NS.comp (eqToHom (F.actL_obj A x1.obj x2.obj))
    (NS.comp (fm F (x1.braid.iso A).hom (M2S.id x2.obj))
      (NS.comp (F.bal x1.obj A x2.obj).hom
        (NS.comp (fm F (M1S.id x1.obj) (x2.braid.iso A).hom)
          (eqToHom (F.actR_obj x1.obj x2.obj A).symm))))

theorem fb_nat (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) {A B : CS.Obj} (f : CS.Hom A B) :
    NS.comp (N.actLHom f (NS.id (F.functor.obj (x1.obj, x2.obj)))) (fbHom F x1 x2 B) =
      NS.comp (fbHom F x1 x2 A) (N.actRHom (NS.id (F.functor.obj (x1.obj, x2.obj))) f) := by
  unfold fbHom
  rw [F_actL_out_id, F_actR_out_id]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (fm F (M1.actLHom f (M1S.id x1.obj)) (M2S.id x2.obj)), ← fm_comp1,
    x1.braid.naturality f, fm_comp1, comp_assoc', bal_nat']
  rw [← comp_assoc' (fm F (M1S.id x1.obj) (M2.actLHom f (M2S.id x2.obj))), ← fm_comp2,
    x2.braid.naturality f, fm_comp2, comp_assoc']

theorem fb_unit (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) :
    NS.comp (fbHom F x1 x2 C.unit) (eqToHom (N.actR_unit (F.functor.obj (x1.obj, x2.obj)))) =
      eqToHom (N.actL_unit (F.functor.obj (x1.obj, x2.obj))) := by
  unfold fbHom
  rw [hb_unit, hb_unit, bal_unit', fm_eq1, fm_eq2]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

theorem fb_hex (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A B : CS.Obj) :
    NS.comp (fbHom F x1 x2 (C.tensorObj A B)) (eqToHom (N.actR_assoc (F.functor.obj (x1.obj, x2.obj)) A B)) =
      NS.comp (eqToHom (N.actL_assoc A B (F.functor.obj (x1.obj, x2.obj))))
        (NS.comp (N.actLHom (CS.id A) (fbHom F x1 x2 B))
          (NS.comp (eqToHom (N.act_mid A (F.functor.obj (x1.obj, x2.obj)) B).symm)
            (N.actRHom (fbHom F x1 x2 A) (CS.id B)))) := by
  unfold fbHom
  rw [hb_hex M1 x1.braid, hb_hex M2 x2.braid, bal_pent']
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, fm_comp1, fm_comp2, fm_eq1, fm_eq2,
    fm_idid, F_actL_out, F_actR_out, F_actL_out_id, F_actR_out_id, bal_actL_out, bal_actR_out]
  rw [bal_nat', actL_idid, ← bal_nat' F (M1S.id x1.obj) (CS.id A) (x2.braid.iso B).hom, actR_idid]
  rw [← comp_assoc' (fm F (x1.braid.iso A).hom (M2S.id _)), fm_xchg, comp_assoc']

def isoF1 {a b : M1S.Obj} (i : CatIso M1S a b) (m2 : M2S.Obj) :
    CatIso NS (F.functor.obj (a, m2)) (F.functor.obj (b, m2)) where
  hom := fm F i.hom (M2S.id m2)
  inv := fm F i.inv (M2S.id m2)
  hom_inv := by rw [← fm_comp1, i.hom_inv, fm_idid]
  inv_hom := by rw [← fm_comp1, i.inv_hom, fm_idid]
def isoF2 (m1 : M1S.Obj) {a b : M2S.Obj} (i : CatIso M2S a b) :
    CatIso NS (F.functor.obj (m1, a)) (F.functor.obj (m1, b)) where
  hom := fm F (M1S.id m1) i.hom
  inv := fm F (M1S.id m1) i.inv
  hom_inv := by rw [← fm_comp2, i.hom_inv, fm_idid]
  inv_hom := by rw [← fm_comp2, i.inv_hom, fm_idid]
theorem isoF1_hom {a b : M1S.Obj} (i : CatIso M1S a b) (m2 : M2S.Obj) :
    (isoF1 F i m2).hom = fm F i.hom (M2S.id m2) := rfl
theorem isoF2_hom (m1 : M1S.Obj) {a b : M2S.Obj} (i : CatIso M2S a b) :
    (isoF2 F m1 i).hom = fm F (M1S.id m1) i.hom := rfl

abbrev fObj (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) : RelCenterObj N where
  obj := F.functor.obj (x1.obj, x2.obj)
  braid :=
    { iso := fun A => isoTrans (isoEq (F.actL_obj A x1.obj x2.obj))
        (isoTrans (isoF1 F (x1.braid.iso A) x2.obj) (isoTrans (F.bal x1.obj A x2.obj)
          (isoTrans (isoF2 F x1.obj (x2.braid.iso A)) (isoEq (F.actR_obj x1.obj x2.obj A).symm))))
      naturality := fun f => fb_nat F x1 x2 f
      unit_eq := fb_unit F x1 x2
      hexagon := fun A B => fb_hex F x1 x2 A B }

theorem fObj_hom (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A : CS.Obj) :
    ((fObj F x1 x2).braid.iso A).hom = fbHom F x1 x2 A := rfl

theorem fh1_comm {x1 y1 : RelCenterObj M1} (f : RelCenterHom x1 y1) (x2 : RelCenterObj M2) (A : CS.Obj) :
    NS.comp (N.actLHom (CS.id A) (fm F f.mor (M2S.id x2.obj))) (fbHom F y1 x2 A) =
      NS.comp (fbHom F x1 x2 A) (N.actRHom (fm F f.mor (M2S.id x2.obj)) (CS.id A)) := by
  unfold fbHom
  rw [F_actL_out, F_actR_out]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (fm F (M1.actLHom (CS.id A) f.mor) (M2S.id x2.obj)), ← fm_comp1, f.comm A, fm_comp1,
    comp_assoc', bal_nat', actL_idid, ← comp_assoc' (fm F f.mor (M2S.id _)), fm_xchg, comp_assoc',
    actR_idid]

theorem fh2_comm (x1 : RelCenterObj M1) {x2 y2 : RelCenterObj M2} (g : RelCenterHom x2 y2) (A : CS.Obj) :
    NS.comp (N.actLHom (CS.id A) (fm F (M1S.id x1.obj) g.mor)) (fbHom F x1 y2 A) =
      NS.comp (fbHom F x1 x2 A) (N.actRHom (fm F (M1S.id x1.obj) g.mor) (CS.id A)) := by
  unfold fbHom
  rw [F_actL_out, F_actR_out, actL_idid]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']
  rw [← comp_assoc' (fm F (M1S.id _) g.mor), ← fm_xchg, comp_assoc', ← actR_idid M1 x1.obj A, bal_nat',
    ← comp_assoc' (fm F (M1S.id x1.obj) (M2.actLHom (CS.id A) g.mor)), ← fm_comp2, g.comm A, fm_comp2,
    comp_assoc']

def fHom {x1 y1 : RelCenterObj M1} {x2 y2 : RelCenterObj M2} (f1 : RelCenterHom x1 y1)
    (f2 : RelCenterHom x2 y2) : RelCenterHom (fObj F x1 x2) (fObj F y1 y2) where
  mor := fm F f1.mor f2.mor
  comm := fun A => by
    have := ((relCenterCat N).comp (X := fObj F x1 x2) (Y := fObj F y1 x2) (Z := fObj F y1 y2)
      ⟨_, fh1_comm F f1 x2⟩ ⟨_, fh2_comm F y1 f2⟩).comm A
    rw [fm_split F f1.mor f2.mor]; exact this

theorem bal_pent_rev (m1 : M1S.Obj) (A B : CS.Obj) (m2 : M2S.Obj) {W : NS.Obj}
    (h : NS.Hom (F.functor.obj (m1, M2.actL A (M2.actL B m2))) W) :
    NS.comp (F.bal (M1.actR m1 A) B m2).hom (NS.comp (F.bal m1 A (M2.actL B m2)).hom h) =
      NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, m2)) (M1.actR_assoc m1 A B)).symm)
        (NS.comp (F.bal m1 (C.tensorObj A B) m2).hom
          (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (m1, y)) (M2.actL_assoc A B m2))) h)) := by
  rw [bal_pent']
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_self, id_comp']

theorem fbal_comm (x1 : RelCenterObj M1) (X : ZO C) (x2 : RelCenterObj M2) (A : CS.Obj) :
    NS.comp (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).hom) (fbHom F x1 (lObj M2 X x2) A) =
      NS.comp (fbHom F (rObj M1 x1 X) x2 A) (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id A)) := by
  unfold fbHom
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, fm_comp1, fm_comp2, fm_eq1, fm_eq2,
    fm_idid, F_actL_out, F_actR_out, F_actL_out_id, F_actR_out_id, bal_actL_out, bal_actR_out]
  rw [← actR_idid M1 x1.obj X.obj, bal_nat', bal_pent_rev]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [bal_nat' F (M1S.id x1.obj) (zb X A).hom (M2S.id x2.obj), bal_pent']
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp']
  rw [bal_nat' F (x1.braid.iso A).hom (CS.id X.obj) (M2S.id x2.obj), actL_idid]

theorem FZ_actL_obj (A : ZO C) (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) :
    lObj N A (fObj F x1 x2) = fObj F (lObj M1 A x1) x2 := by
  refine center_ext N (F.actL_obj A.obj x1.obj x2.obj) fun B => ?_
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom, isoF1_hom, isoF2_hom]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, fm_comp1, fm_comp2, fm_eq1, fm_eq2,
    fm_idid, F_actL_out, F_actR_out, F_actL_out_id, F_actR_out_id, bal_actL_out, bal_actR_out]

theorem FZ_actR_obj (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A : ZO C) :
    rObj N (fObj F x1 x2) A = fObj F x1 (rObj M2 x2 A) := by
  refine center_ext N (F.actR_obj x1.obj x2.obj A.obj) fun B => ?_
  simp only [isoTrans_hom, isoEq_hom, isoLl_hom, isoLr_hom, isoRl_hom, isoRr_hom, isoF1_hom, isoF2_hom]
  simp only [comp_assoc', eqToHom_trans_assoc, eqToHom_trans, eqToHom_self, id_comp', comp_id',
    actL_comp_l, actL_comp_r, actR_comp_l, actR_comp_r, actL_eq_l, actL_eq_r, actR_eq_l, actR_eq_r,
    actL_idid, actR_idid, actL_untensor, actR_untensor, act_unmid, fm_comp1, fm_comp2, fm_eq1, fm_eq2,
    fm_idid, F_actL_out, F_actR_out, F_actL_out_id, F_actR_out_id, bal_actL_out, bal_actR_out]

end FZ

section Shapes
variable {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)

theorem chom_pent {X Y W Z V : RelCenterObj M} (f : RelCenterHom X Y) (h : Y = W) (h' : X = Z)
    (g : RelCenterHom Z V) (k : RelCenterHom V W)
    (H : MS.comp f.mor (eqToHom (congrArg RelCenterObj.obj h)) =
      MS.comp (eqToHom (congrArg RelCenterObj.obj h')) (MS.comp g.mor k.mor)) :
    (relCenterCat M).comp f (eqToHom h) =
      (relCenterCat M).comp (eqToHom h') ((relCenterCat M).comp g k) := by
  subst h; subst h'; exact chom_ext M H

theorem chom_s4 {X Y W Z1 Z2 : RelCenterObj M} (f : RelCenterHom X Y) (h : Y = W) (h1 : X = Z1)
    (h2 : Z1 = Z2) (g : RelCenterHom Z2 W)
    (H : MS.comp f.mor (eqToHom (congrArg RelCenterObj.obj h)) =
      MS.comp (eqToHom (congrArg RelCenterObj.obj h1))
        (MS.comp (eqToHom (congrArg RelCenterObj.obj h2)) g.mor)) :
    (relCenterCat M).comp f (eqToHom h) =
      (relCenterCat M).comp (eqToHom h1) ((relCenterCat M).comp (eqToHom h2) g) := by
  subst h; subst h1; subst h2; exact chom_ext M H

theorem chom_s5 {X Y W Z1 Z2 : RelCenterObj M} (f : RelCenterHom X Y) (h : Y = W) (h1 : X = Z1)
    (g : RelCenterHom Z1 Z2) (h2 : Z2 = W)
    (H : MS.comp f.mor (eqToHom (congrArg RelCenterObj.obj h)) =
      MS.comp (eqToHom (congrArg RelCenterObj.obj h1))
        (MS.comp g.mor (eqToHom (congrArg RelCenterObj.obj h2)))) :
    (relCenterCat M).comp f (eqToHom h) =
      (relCenterCat M).comp (eqToHom h1) ((relCenterCat M).comp g (eqToHom h2)) := by
  subst h; subst h1; subst h2; exact chom_ext M H

end Shapes

section FZdef
variable {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS} {M1 : BimodOn C M1S} {M2 : BimodOn C M2S}
  {N : BimodOn C NS} (F : BalancedBimodFunctor M1 M2 N)

def FZ : BalancedBimodFunctor (mkZM M1) (mkZM M2) (mkZM N) where
  functor :=
    { obj := fun p => fObj F p.1 p.2
      map := fun f => fHom F f.1 f.2
      map_id := fun p => chom_ext N (fm_idid F p.1.obj p.2.obj)
      map_comp := fun f g => chom_ext N (fm_comp F f.1.mor g.1.mor f.2.mor g.2.mor) }
  bal x1 X x2 := cIso N (F.bal x1.obj X.obj x2.obj) (fbal_comm F x1 X x2)
  bal_nat f1 g f2 := chom_ext N (F.bal_nat f1.mor g.mor f2.mor)
  bal_unit x1 x2 := chom_tri N _ _ _ (F.bal_unit x1.obj x2.obj)
  bal_pentagon x1 A B x2 := chom_pent N _ _ _ _ _ (F.bal_pentagon x1.obj A.obj B.obj x2.obj)
  actL_obj A x1 x2 := FZ_actL_obj F A x1 x2
  actR_obj x1 x2 A := FZ_actR_obj F x1 x2 A
  actL_hom g f1 f2 := chom_sq N _ _ _ _ (F.actL_hom g.mor f1.mor f2.mor)
  actR_hom f1 f2 g := chom_sq N _ _ _ _ (F.actR_hom f1.mor f2.mor g.mor)
  bal_actL A x1 B x2 := chom_s4 N _ _ _ _ _ (F.bal_actL A.obj x1.obj B.obj x2.obj)
  bal_actR x1 A x2 B := chom_s5 N _ _ _ _ _ (F.bal_actR x1.obj A.obj x2.obj B.obj)

end FZdef

def s3e : RelHalfBraiding (regBimod discS3) S3.e where
  iso A := ⟨⟨by cases A <;> rfl⟩, ⟨by cases A <;> rfl⟩, rfl, rfl⟩
  naturality _ := rfl
  unit_eq := rfl
  hexagon _ _ := rfl

def z2b (b : Bool) : RelHalfBraiding (regBimod discZ2) b where
  iso A := ⟨⟨by cases A <;> cases b <;> rfl⟩, ⟨by cases A <;> cases b <;> rfl⟩, rfl, rfl⟩
  naturality _ := rfl
  unit_eq := rfl
  hexagon _ _ := rfl

theorem part4 :
    ((∃ _ : RelHalfBraiding (regBimod discS3) S3.e, True) ∧
      (¬ ∃ _ : RelHalfBraiding (regBimod discS3) S3.s, True) ∧
      ¬ HasBalancingIso (regBimod discS3) (regBimod discS3) s3RevMulFunctor ∧
      (∃ _ : RelHalfBraiding (regBimod discZ2) false, True) ∧
      (∃ _ : RelHalfBraiding (regBimod discZ2) true, True)) := by
  refine ⟨⟨s3e, trivial⟩, ?_, ?_, ⟨z2b false, trivial⟩, ⟨z2b true, trivial⟩⟩
  · rintro ⟨b, -⟩
    have h : S3.mul S3.r S3.s = S3.mul S3.s S3.r := (b.iso S3.r).hom.down
    exact absurd h (by decide)
  · intro hb
    obtain ⟨i⟩ := hb S3.e S3.r S3.s
    have h : S3.mul S3.s (S3.mul S3.e S3.r) = S3.mul (S3.mul S3.r S3.s) S3.e := i.hom.down
    exact absurd h (by decide)

theorem solution_aux : type_of% @OMA.S_mo_285730.main := by
  refine ⟨fun CS C => ⟨ZC C, fun {MS} M => mkZM M, ⟨rfl, fun X Y => rfl, fun f g => HEq.rfl⟩,
    fun M X m => ⟨rfl, rfl⟩, fun M1 M2 N F => ⟨FZ F, fun x1 x2 => rfl, fun f1 f2 => HEq.rfl,
      fun x1 X x2 => HEq.rfl, fun D BZ hBZ => hBZ _ _ (FZ F)⟩⟩, part4⟩

end OMA.X285730

theorem OMA.solution : type_of% @OMA.S_mo_285730.main := OMA.X285730.solution_aux
