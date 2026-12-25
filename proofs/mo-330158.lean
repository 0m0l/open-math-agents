import OMAStatements.S_mo_330158
import Mathlib

open OMA.S_mo_330158

namespace OMA.P_mo_330158

open OMA.S_mo_330158


theorem cr_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

instance instCRz (R : CommRingData) : Zero R.carrier := ⟨R.zero⟩
instance instCRo (R : CommRingData) : One R.carrier := ⟨R.one⟩
instance instCRa (R : CommRingData) : Add R.carrier := ⟨R.add⟩
instance instCRn (R : CommRingData) : Neg R.carrier := ⟨R.neg⟩
instance instCRm (R : CommRingData) : Mul R.carrier := ⟨R.mul⟩
instance instCRc (R : CommRingData) : NatCast R.carrier := ⟨R.natCast⟩

instance instCR (R : CommRingData) : CommRing R.carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  neg_add_cancel := R.add_left_neg
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib a b c := by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul a := by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact cr_mul_zero R a
  mul_zero := cr_mul_zero R
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := rfl
  natCast_succ _ := rfl

instance instAGz (A : AbGroupData) : Zero A.carrier := ⟨A.zero⟩
instance instAGa (A : AbGroupData) : Add A.carrier := ⟨A.add⟩
instance instAGn (A : AbGroupData) : Neg A.carrier := ⟨A.neg⟩

instance instAG (A : AbGroupData) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem FM.ind {R : CommRingData} {α : Type} {P : FreeMod R α → Prop}
    (h : ∀ e : FreeExpr R α, P (Quot.mk _ e)) (x : FreeMod R α) : P x := Quot.ind h x

instance instFMz (R : CommRingData) (α : Type) : Zero (FreeMod R α) := ⟨FreeMod.zero R α⟩
instance instFMa (R : CommRingData) (α : Type) : Add (FreeMod R α) := ⟨FreeMod.add⟩
instance instFMn (R : CommRingData) (α : Type) : Neg (FreeMod R α) := ⟨FreeMod.neg⟩
instance instFMs (R : CommRingData) (α : Type) : SMul R.carrier (FreeMod R α) := ⟨FreeMod.smul⟩

instance instFMG (R : CommRingData) (α : Type) : AddCommGroup (FreeMod R α) where
  add_assoc a b c := by
    induction a using FM.ind with | h x => ?_
    induction b using FM.ind with | h y => ?_
    induction c using FM.ind with | h z => ?_
    exact Quot.sound (FreeRel.add_assoc _ _ _)
  zero_add a := by
    induction a using FM.ind with | h x => ?_
    exact Quot.sound (FreeRel.zero_add _)
  add_zero a := by
    induction a using FM.ind with | h x => ?_
    exact Quot.sound (FreeRel.add_zero _)
  neg_add_cancel a := by
    induction a using FM.ind with | h x => ?_
    exact Quot.sound (FreeRel.add_left_neg _)
  add_comm a b := by
    induction a using FM.ind with | h x => ?_
    induction b using FM.ind with | h y => ?_
    exact Quot.sound (FreeRel.add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem fm_zero_smul {R : CommRingData} {α : Type} (x : FreeMod R α) :
    FreeMod.smul R.zero x = (0 : FreeMod R α) := by
  have h : FreeMod.smul (R.add R.zero R.zero) x =
      FreeMod.smul R.zero x + FreeMod.smul R.zero x := by
    induction x using FM.ind with | h e => ?_
    exact Quot.sound (FreeRel.add_smul _ _ _)
  rw [R.zero_add] at h
  calc FreeMod.smul R.zero x
      = FreeMod.smul R.zero x + FreeMod.smul R.zero x - FreeMod.smul R.zero x :=
        (add_sub_cancel_right _ _).symm
    _ = FreeMod.smul R.zero x - FreeMod.smul R.zero x := by rw [← h]
    _ = 0 := sub_self _

instance instFMM (R : CommRingData) (α : Type) : Module R.carrier (FreeMod R α) where
  one_smul x := by
    induction x using FM.ind with | h e => ?_
    exact Quot.sound (FreeRel.one_smul _)
  mul_smul r s x := by
    induction x using FM.ind with | h e => ?_
    exact Quot.sound (FreeRel.mul_smul _ _ _)
  smul_zero r := Quot.sound (FreeRel.smul_zero r)
  smul_add r x y := by
    induction x using FM.ind with | h e => ?_
    induction y using FM.ind with | h e' => ?_
    exact Quot.sound (FreeRel.smul_add _ _ _)
  add_smul r s x := by
    induction x using FM.ind with | h e => ?_
    exact Quot.sound (FreeRel.add_smul _ _ _)
  zero_smul := fm_zero_smul

section FMlemmas
variable {R : CommRingData} {α β γ : Type}

theorem fm_single_eq (r : R.carrier) (a : α) :
    FreeMod.single r a = r • FreeMod.single (1 : R.carrier) a := by
  have h := FreeRel.smul_single r R.one a
  rw [R.mul_one] at h
  exact Quot.sound (FreeRel.symm h)

theorem map_single (g : α → β) (r : R.carrier) (a : α) :
    FreeMod.map g (FreeMod.single r a) = FreeMod.single r (g a) := rfl

def mapL (g : α → β) : FreeMod R α →ₗ[R.carrier] FreeMod R β where
  toFun := FreeMod.map g
  map_add' x y := by
    induction x using FM.ind with | h e => ?_
    induction y using FM.ind with | h e' => ?_
    rfl
  map_smul' r x := by
    induction x using FM.ind with | h e => ?_
    rfl

theorem mapL_apply (g : α → β) (x : FreeMod R α) : mapL g x = FreeMod.map g x := rfl

theorem map_comp' (g : β → γ) (h : α → β) (x : FreeMod R α) :
    FreeMod.map g (FreeMod.map h x) = FreeMod.map (g ∘ h) x := by
  induction x using FM.ind with | h e => ?_
  show Quot.mk _ ((e.map h).map g) = Quot.mk _ (e.map (g ∘ h))
  congr 1
  induction e with
  | zero => rfl
  | single r a => rfl
  | add x y ihx ihy => simp only [FreeExpr.map, ihx, ihy]
  | neg x ih => simp only [FreeExpr.map, ih]
  | smul r x ih => simp only [FreeExpr.map, ih]

theorem map_congr' {g h : α → β} (H : ∀ a, g a = h a) (x : FreeMod R α) :
    FreeMod.map g x = FreeMod.map h x := by
  have : g = h := funext H
  rw [this]

theorem map_id' {g : α → α} (H : ∀ a, g a = a) (x : FreeMod R α) : FreeMod.map g x = x := by
  induction x using FM.ind with | h e => ?_
  show Quot.mk _ (e.map g) = Quot.mk _ e
  congr 1
  induction e with
  | zero => rfl
  | single r a => simp only [FreeExpr.map, H]
  | add x y ihx ihy => simp only [FreeExpr.map, ihx, ihy]
  | neg x ih => simp only [FreeExpr.map, ih]
  | smul r x ih => simp only [FreeExpr.map, ih]

theorem freeSum_eq : ∀ {n : Nat} (f : Fin n → FreeMod R α), freeSum f = ∑ i, f i
  | 0, f => (Fin.sum_univ_zero f).symm
  | n + 1, f => by
    show FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last _)) = _
    rw [Fin.sum_univ_castSucc, freeSum_eq (fun i => f i.castSucc)]
    rfl

variable {M : Type} [AddCommGroup M] [Module R.carrier M]

def FE.eval (f : α → M) : FreeExpr R α → M
  | .zero => 0
  | .single r a => r • f a
  | .add x y => FE.eval f x + FE.eval f y
  | .neg x => - FE.eval f x
  | .smul r x => r • FE.eval f x

theorem FE.eval_rel (f : α → M) {x y : FreeExpr R α} (h : FreeRel R α x y) :
    FE.eval f x = FE.eval f y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => simp only [FE.eval, ih1, ih2]
  | neg_congr _ ih => simp only [FE.eval, ih]
  | smul_congr r _ ih => simp only [FE.eval, ih]
  | add_assoc => simp only [FE.eval, add_assoc]
  | zero_add => simp only [FE.eval, zero_add]
  | add_zero => simp only [FE.eval, add_zero]
  | add_left_neg => simp only [FE.eval, neg_add_cancel]
  | add_comm => simp only [FE.eval, add_comm]
  | single_zero a => simp only [FE.eval]; exact zero_smul R.carrier (f a)
  | single_add r s a => simp only [FE.eval]; exact add_smul r s (f a)
  | smul_single r s a => simp only [FE.eval]; exact (mul_smul r s (f a)).symm
  | smul_zero => simp only [FE.eval, smul_zero]
  | smul_add => simp only [FE.eval, smul_add]
  | smul_neg => simp only [FE.eval, smul_neg]
  | one_smul x => simp only [FE.eval]; exact one_smul R.carrier _
  | mul_smul r s x => simp only [FE.eval]; exact mul_smul r s _
  | add_smul r s x => simp only [FE.eval]; exact add_smul r s _

def FM.lift (f : α → M) : FreeMod R α →ₗ[R.carrier] M where
  toFun := Quot.lift (FE.eval f) (fun _ _ h => FE.eval_rel f h)
  map_add' x y := by
    induction x using FM.ind with | h e => ?_
    induction y using FM.ind with | h e' => ?_
    rfl
  map_smul' r x := by
    induction x using FM.ind with | h e => ?_
    rfl

theorem FM.lift_single (f : α → M) (r : R.carrier) (a : α) :
    FM.lift f (FreeMod.single r a) = r • f a := rfl

def FM.mk (e : FreeExpr R α) : FreeMod R α := Quot.mk _ e

theorem mapLI {g : β → α} {h : α → β} (H : ∀ a, g (h a) = a) (x : FreeMod R α) :
    FreeMod.map g (FreeMod.map h x) = x := by
  rw [map_comp']; exact map_id' H x

theorem FM.ext (φ ψ : FreeMod R α →ₗ[R.carrier] M)
    (h : ∀ a, φ (FreeMod.single (1 : R.carrier) a) = ψ (FreeMod.single (1 : R.carrier) a)) :
    φ = ψ := by
  apply LinearMap.ext
  intro x
  induction x using FM.ind with | h e => ?_
  induction e with
  | zero => exact (map_zero φ).trans (map_zero ψ).symm
  | single r a =>
    show φ (FreeMod.single r a) = ψ (FreeMod.single r a)
    rw [fm_single_eq r a, map_smul, map_smul, h]
  | add x y ihx ihy =>
    show φ (FM.mk x + FM.mk y) = ψ (FM.mk x + FM.mk y)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ihx ihy
  | neg x ih =>
    show φ (-(FM.mk x)) = ψ (-(FM.mk x))
    rw [map_neg, map_neg]
    exact congrArg Neg.neg ih
  | smul r x ih =>
    show φ (r • (FM.mk x)) = ψ (r • (FM.mk x))
    rw [map_smul, map_smul]
    exact congrArg (r • ·) ih

end FMlemmas

theorem altSign_zero (R : CommRingData) : altSign R 0 = 1 := rfl

theorem altSign_succ (R : CommRingData) (k : Nat) : altSign R (k + 1) = -altSign R k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h' : ¬ (k + 1) % 2 = 0 := by omega
    rw [if_neg h', if_pos h]; rfl
  · have h' : (k + 1) % 2 = 0 := by omega
    rw [if_pos h', if_neg h]; exact (neg_neg (1 : R.carrier)).symm

theorem altSign_one (R : CommRingData) : altSign R 1 = -1 := by
  rw [altSign_succ R 0, altSign_zero]


def bdL (R : CommRingData) (X : PointedSSet) (n : Nat) :
    FreeMod R (X.obj (n + 1)) →ₗ[R.carrier] FreeMod R (X.obj n) :=
  ∑ i : Fin (n + 2), altSign R i.val • mapL (X.face i)

theorem bdL_apply (R : CommRingData) (X : PointedSSet) (n : Nat) (c : FreeMod R (X.obj (n + 1))) :
    bdL R X n c = ∑ i : Fin (n + 2), altSign R i.val • FreeMod.map (X.face i) c := by
  unfold bdL
  rw [LinearMap.sum_apply]
  rfl

theorem bdry_eq_L (R : CommRingData) (X : PointedSSet) (n : Nat) (c : FreeMod R (X.obj (n + 1))) :
    bdry R X n c = bdL R X n c := by
  rw [bdL_apply]; exact freeSum_eq _

theorem bdL_nat (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y) (n : Nat)
    (c : FreeMod R (X.obj (n + 1))) :
    FreeMod.map (f.map n) (bdL R X n c) = bdL R Y n (FreeMod.map (f.map (n + 1)) c) := by
  rw [← mapL_apply, bdL_apply, bdL_apply, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, mapL_apply, map_comp', map_comp']
  congr 1
  exact map_congr' (fun a => f.map_face i a) c

theorem bd0_zero (R : CommRingData) {X : PointedSSet} (hX : ∀ u v : X.obj 0, u = v)
    (w : FreeMod R (X.obj 1)) : bdL R X 0 w = 0 := by
  rw [bdL_apply, Fin.sum_univ_two]
  have : FreeMod.map (X.face 1) w = FreeMod.map (X.face 0) w := map_congr' (fun a => hX _ _) w
  rw [this]
  simp only [Fin.val_zero, Fin.val_one, altSign_zero, altSign_one, neg_smul, one_smul,
    add_neg_cancel]


theorem H.ind {R : CommRingData} {X : PointedSSet} {n : Nat} {P : Homology R X n → Prop}
    (h : ∀ z, P (Quot.mk _ z)) (x : Homology R X n) : P x := Quot.ind h x

def Acyc (R : CommRingData) (X : PointedSSet) : Prop :=
  ∀ (n : Nat) (z : FreeMod R (X.obj (n + 1))), bdL R X n z = 0 →
    ∃ w : FreeMod R (X.obj (n + 2)), z = bdL R X (n + 1) w

theorem hom_sub {R : CommRingData} {X : PointedSSet} (hX : Acyc R X) (n : Nat)
    (h : Homology R X (n + 1)) : h = homologyZero R X (n + 1) := by
  induction h using H.ind with | h z => ?_
  obtain ⟨c, hc⟩ := z
  have hz : bdL R X n c = 0 := (bdry_eq_L R X n c).symm.trans hc
  obtain ⟨w, hw⟩ := hX n c hz
  apply Quot.sound
  refine ⟨w, ?_⟩
  show FreeMod.sub c (FreeMod.zero R _) = bdry R X (n + 1) w
  rw [bdry_eq_L, ← hw]
  exact @sub_zero (FreeMod R (X.obj (n + 1))) _ c

def V0 (R : CommRingData) (Z : PointedSSet) (hZ : ∀ u v : Z.obj 0, u = v) :
    Homology R Z 0 → FreeMod R (Z.obj 0) :=
  Quot.lift (fun z => z.1) (fun z1 z2 h => by
    obtain ⟨b, hb⟩ := h
    have h2 : FreeMod.sub z1.1 z2.1 = 0 := hb.trans ((bdry_eq_L R Z 0 b).trans (bd0_zero R hZ b))
    exact sub_eq_zero.mp h2)

theorem G (R : CommRingData) {X Y : PointedSSet} (hX0 : ∀ u v : X.obj 0, u = v)
    (hY0 : ∀ u v : Y.obj 0, u = v) (hX : Acyc R X) (hY : Acyc R Y) (f : PointedSSetMap X Y) :
    IsHREquiv R f := by
  intro n
  cases n with
  | succ n =>
    constructor
    · intro x y _; rw [hom_sub hX n x, hom_sub hX n y]
    · intro y; exact ⟨homologyZero R X (n + 1), (hom_sub hY n _).trans (hom_sub hY n y).symm⟩
  | zero =>
    constructor
    · intro x y hxy
      revert hxy
      induction x using H.ind with | h x => ?_
      induction y using H.ind with | h y => ?_
      intro hxy
      have h1 := congrArg (V0 R Y hY0) hxy
      change FreeMod.map (f.map 0) x.1 = FreeMod.map (f.map 0) y.1 at h1
      have h2 := congrArg (FreeMod.map (fun _ : Y.obj 0 => X.pt)) h1
      have h3 : x.1 = y.1 :=
        ((mapLI (fun a => hX0 _ _) x.1).symm.trans h2).trans (mapLI (fun a => hX0 _ _) y.1)
      exact congrArg _ (Subtype.ext h3)
    · intro y
      induction y using H.ind with | h y => ?_
      refine ⟨Quot.mk _ ⟨FreeMod.map (fun _ : Y.obj 0 => X.pt) y.1, trivial⟩, ?_⟩
      show Quot.mk (Homologous R Y 0)
        ⟨FreeMod.map (f.map 0) (FreeMod.map (fun _ : Y.obj 0 => X.pt) y.1), trivial⟩ =
          Quot.mk _ y
      apply congrArg
      apply Subtype.ext
      exact mapLI (fun a => hY0 _ _) y.1

theorem transfer (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y)
    (g : PointedSSetMap Y X) (hgf : ∀ n a, g.map n (f.map n a) = a) (hY : Acyc R Y) :
    Acyc R X := by
  intro n z hz
  obtain ⟨w, hw⟩ := hY n (FreeMod.map (f.map (n + 1)) z) (by
    rw [← bdL_nat, hz]; rfl)
  refine ⟨FreeMod.map (g.map (n + 2)) w, ?_⟩
  have : z = FreeMod.map (g.map (n + 1)) (FreeMod.map (f.map (n + 1)) z) := by
    rw [map_comp']; exact (map_id' (hgf (n + 1)) z).symm
  rw [this, hw, bdL_nat]

def toSub (X Y : PointedSSet) (hY : ∀ n (a b : Y.obj n), a = b) : PointedSSetMap X Y where
  map n _ := Y.ptAt n
  map_face _ _ := hY _ _ _
  map_degen _ _ := hY _ _ _
  map_pt := hY _ _ _

def mkIso {X Y : PointedSSet} (f : PointedSSetMap X Y) (g : ∀ n, Y.obj n → X.obj n)
    (hl : ∀ n x, g n (f.map n x) = x) (hr : ∀ n y, f.map n (g n y) = y) :
    PointedSSetIso X Y :=
  have inj : ∀ n a b, f.map n a = f.map n b → a = b := fun n a b h => by
    rw [← hl n a, ← hl n b, h]
  { toFun := f
    invFun :=
      { map := g
        map_face := fun i y => inj _ _ _ (by rw [hr, f.map_face, hr])
        map_degen := fun i y => inj _ _ _ (by rw [hr, f.map_degen, hr])
        map_pt := inj _ _ _ (by rw [hr, f.map_pt]) }
    left_inv := hl
    right_inv := hr }


theorem fdv {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (finDelta i j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold finDelta; split <;> rfl

theorem fsv {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (finSigma i j).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  unfold finSigma; split <;> rfl

theorem fd_zero {n : Nat} (j : Fin (n + 1)) : finDelta (0 : Fin (n + 2)) j = j.succ :=
  Fin.ext (by simp [fdv])

theorem fd_zero' {n : Nat} (h : 0 < n + 2) (j : Fin (n + 1)) : finDelta ⟨0, h⟩ j = j.succ :=
  Fin.ext (by simp only [fdv, Fin.val_succ]; (repeat' split) <;> omega)

theorem fd_one' {n : Nat} (h : 1 < n + 3) : finDelta (n := n + 1) ⟨1, h⟩ 0 = 0 :=
  Fin.ext (by simp [fdv])

theorem fd_one_succ {n : Nat} (h : 1 < n + 3) (j : Fin (n + 1)) :
    finDelta (n := n + 1) ⟨1, h⟩ j.succ = j.succ.succ :=
  Fin.ext (by simp only [fdv, Fin.val_succ]; (repeat' split) <;> omega)

theorem fd_succ_zero {n : Nat} (x : Fin (n + 1)) : finDelta x.succ (0 : Fin (n + 1)) = 0 :=
  Fin.ext (by simp [fdv])

theorem fd_succ_succ {n : Nat} (x : Fin (n + 2)) (j : Fin (n + 1)) :
    finDelta x.succ j.succ = (finDelta x j).succ :=
  Fin.ext (by simp only [fdv, Fin.val_succ]; (repeat' split) <;> omega)

theorem fs_zero {n : Nat} (x : Fin (n + 1)) : finSigma x (0 : Fin (n + 2)) = 0 :=
  Fin.ext (by simp [fsv])

theorem fs_succ_succ {n : Nat} (x : Fin (n + 1)) (j : Fin (n + 2)) :
    finSigma x.succ j.succ = (finSigma x j).succ :=
  Fin.ext (by simp only [fsv, Fin.val_succ]; (repeat' split) <;> omega)


section Coc
variable (A : AbGroupData)

theorem C1.ext {m : Nat} {c d : Cocycle1 A m} (h : ∀ i j, c.val i j = d.val i j) : c = d := by
  cases c; cases d; congr; funext i j; exact h i j

theorem C2.ext {m : Nat} {c d : Cocycle2 A m} (h : ∀ i j k, c.val i j k = d.val i j k) :
    c = d := by
  cases c; cases d; congr; funext i j k; exact h i j k

theorem K1face_val {m : Nat} (k : Fin (m + 2)) (c : (K1 A).obj (m + 1)) (i j : Fin (m + 1)) :
    Cocycle1.val ((K1 A).face k c) i j = Cocycle1.val c (finDelta k i) (finDelta k j) := rfl

theorem K2pt_val : ∀ n : Nat, Cocycle2.val ((K2 A).ptAt n) = fun _ _ _ => A.zero
  | 0 => rfl
  | n + 1 => by
    change (fun i j k => Cocycle2.val ((K2 A).ptAt n) (finSigma _ i) (finSigma _ j)
      (finSigma _ k)) = _
    rw [K2pt_val n]

theorem Opt_val : ∀ n : Nat,
    Cocycle2.val ((loopSpace (K2 A)).ptAt n).1 = fun _ _ _ => A.zero
  | 0 => K2pt_val A 1
  | n + 1 => by
    change (fun i j k => Cocycle2.val ((loopSpace (K2 A)).ptAt n).1 (finSigma _ i)
      (finSigma _ j) (finSigma _ k)) = _
    rw [Opt_val n]

theorem K1sub0 (a b : (K1 A).obj 0) : a = b :=
  C1.ext A (fun i j => by
    have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    subst hij
    exact (a.diag i).trans (b.diag i).symm)

/-- Vanishing of a loop-space simplex on the face opposite vertex 0. -/
theorem Z0s {n : Nat} (x : (loopSpace (K2 A)).obj n) (u v w : Fin (n + 1)) :
    x.1.val u.succ v.succ w.succ = A.zero := by
  have h := congrArg (fun c : Cocycle2 A n => c.val u v w) x.2
  change x.1.val (finDelta ⟨0, _⟩ u) (finDelta ⟨0, _⟩ v) (finDelta ⟨0, _⟩ w) =
    Cocycle2.val ((K2 A).ptAt n) u v w at h
  rw [K2pt_val, fd_zero', fd_zero', fd_zero'] at h
  exact h


def cone (a : A.carrier) {m : Nat} (b : Cocycle1 A m) : Cocycle1 A (m + 1) where
  val i j := Fin.cases (motive := fun _ => A.carrier)
    (Fin.cases (motive := fun _ => A.carrier) A.zero (fun j' => A.add a (b.val 0 j')) j)
    (fun i' => Fin.cases (motive := fun _ => A.carrier) A.zero (fun j' => b.val i' j') j) i
  diag i := by
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero]
    | succ i => simp only [Fin.cases_succ]; exact b.diag i
  cocycle i j k hij hjk := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]; exact A.zero_add _
      | succ j =>
        cases k using Fin.cases with
        | zero => simp only [Fin.val_succ, Fin.val_zero] at hjk; omega
        | succ k =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          simp only [Fin.val_succ] at hjk
          rw [A.add_assoc, b.cocycle 0 j k (by simp only [Fin.val_zero]; omega) (by omega)]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [Fin.val_succ, Fin.val_zero] at hij; omega
      | succ j =>
        cases k using Fin.cases with
        | zero => simp only [Fin.val_succ, Fin.val_zero] at hjk; omega
        | succ k =>
          simp only [Fin.cases_succ]
          simp only [Fin.val_succ] at hij hjk
          exact b.cocycle i j k (by omega) (by omega)
  nonmono i j h := by
    cases i using Fin.cases with
    | zero => simp only [Fin.val_zero] at h; omega
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, Fin.cases_succ]
      | succ j =>
        simp only [Fin.cases_succ]
        simp only [Fin.val_succ] at h
        exact b.nonmono i j (by omega)

theorem cone_00 (a : A.carrier) {m : Nat} (b : (K1 A).obj m) :
    (cone A a b).val 0 0 = A.zero := by simp [cone]
theorem cone_0s (a : A.carrier) {m : Nat} (b : (K1 A).obj m) (j : Fin (m + 1)) :
    (cone A a b).val 0 j.succ = A.add a (Cocycle1.val b 0 j) := by simp [cone]
theorem cone_s0 (a : A.carrier) {m : Nat} (b : (K1 A).obj m) (i : Fin (m + 1)) :
    (cone A a b).val i.succ 0 = A.zero := by simp [cone]
theorem cone_ss (a : A.carrier) {m : Nat} (b : (K1 A).obj m) (i j : Fin (m + 1)) :
    (cone A a b).val i.succ j.succ = Cocycle1.val b i j := by simp [cone]

def coneK (a : A.carrier) {m : Nat} (b : (K1 A).obj m) : (K1 A).obj (m + 1) := cone A a b

theorem cf0 (a : A.carrier) {m : Nat} (b : (K1 A).obj m) :
    (K1 A).face (0 : Fin (m + 2)) (coneK A a b) = b := by
  apply C1.ext; intro i j
  show (cone A a b).val (finDelta 0 i) (finDelta 0 j) = Cocycle1.val b i j
  rw [fd_zero, fd_zero, cone_ss]

theorem cf1 (a : A.carrier) {n : Nat} (b : (K1 A).obj (n + 1)) :
    (K1 A).face (Fin.succ (0 : Fin (n + 2))) (coneK A a b) =
      coneK A (A.add a (Cocycle1.val b 0 (Fin.succ 0))) ((K1 A).face 0 b) := by
  apply C1.ext; intro i j
  show (cone A a b).val (finDelta (Fin.succ 0) i) (finDelta (Fin.succ 0) j) =
    (cone A (A.add a (Cocycle1.val b 0 (Fin.succ 0))) ((K1 A).face 0 b)).val i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [fd_succ_zero, cone_00, cone_00]
    | succ j =>
      rw [fd_succ_zero, fd_succ_succ, fd_zero, cone_0s, cone_0s, K1face_val, fd_zero, fd_zero,
        A.add_assoc, b.cocycle 0 (Fin.succ 0) j.succ (by simp) (by simp)]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [fd_succ_zero, fd_succ_succ, cone_s0, cone_s0]
    | succ j => rw [fd_succ_succ, fd_succ_succ, fd_zero, fd_zero, cone_ss, cone_ss, K1face_val,
        fd_zero, fd_zero]

theorem cfS (a : A.carrier) {n : Nat} (b : (K1 A).obj (n + 1)) (k : Fin (n + 1)) :
    (K1 A).face k.succ.succ (coneK A a b) = coneK A a ((K1 A).face k.succ b) := by
  apply C1.ext; intro i j
  show (cone A a b).val (finDelta k.succ.succ i) (finDelta k.succ.succ j) =
    (cone A a ((K1 A).face k.succ b)).val i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [fd_succ_zero, cone_00, cone_00]
    | succ j => rw [fd_succ_zero, fd_succ_succ, cone_0s, cone_0s, K1face_val, fd_succ_zero]
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [fd_succ_zero, fd_succ_succ, cone_s0, cone_s0]
    | succ j => rw [fd_succ_succ, fd_succ_succ, cone_ss, cone_ss, K1face_val]

end Coc


section ConeAcyc
variable (A : AbGroupData) [Fintype A.carrier] (R : CommRingData)

def Tc {m : Nat} (b : (K1 A).obj m) : FreeMod R ((K1 A).obj (m + 1)) :=
  ∑ a : A.carrier, FreeMod.single (1 : R.carrier) (coneK A a b)

def sL (u : R.carrier) (m : Nat) : FreeMod R ((K1 A).obj m) →ₗ[R.carrier] FreeMod R ((K1 A).obj (m + 1)) :=
  FM.lift (fun b => u • Tc A R b)

theorem sL_single (u : R.carrier) (m : Nat) (c : (K1 A).obj m) :
    sL A R u m (FreeMod.single 1 c) = u • Tc A R c := by
  show (1 : R.carrier) • (u • Tc A R c) = _
  rw [one_smul]

theorem gen (u : R.carrier) (hu : (Fintype.card A.carrier : R.carrier) * u = 1) (n : Nat)
    (b : (K1 A).obj (n + 1)) :
    bdL R (K1 A) (n + 1) (sL A R u (n + 1) (FreeMod.single 1 b)) +
      sL A R u n (bdL R (K1 A) n (FreeMod.single 1 b)) = FreeMod.single 1 b := by
  have e1 : ∀ a : A.carrier, bdL R (K1 A) (n + 1) (FreeMod.single 1 (coneK A a b)) =
      FreeMod.single 1 b -
        FreeMod.single 1 (coneK A (A.add a (Cocycle1.val b 0 (Fin.succ 0))) ((K1 A).face 0 b)) +
        ∑ k : Fin (n + 1), altSign R k.val • FreeMod.single 1 (coneK A a ((K1 A).face k.succ b)) := by
    intro a
    rw [bdL_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [map_single, cf0, cf1, cfS, Fin.val_zero, Fin.val_succ, altSign_succ, altSign_zero,
      neg_neg, one_smul, neg_smul]
    abel
  have e2 : ∑ a : A.carrier,
      FreeMod.single (1 : R.carrier) (coneK A (A.add a (Cocycle1.val b 0 (Fin.succ 0)))
        ((K1 A).face 0 b)) = Tc A R ((K1 A).face 0 b) :=
    Fintype.sum_equiv (Equiv.addRight (Cocycle1.val b 0 (Fin.succ 0))) _ _ (fun a => rfl)
  have hA : bdL R (K1 A) (n + 1) (Tc A R b) =
      Fintype.card A.carrier • FreeMod.single 1 b - Tc A R ((K1 A).face 0 b) +
        ∑ k : Fin (n + 1), altSign R k.val • Tc A R ((K1 A).face k.succ b) := by
    show bdL R (K1 A) (n + 1) (∑ a : A.carrier, FreeMod.single (1 : R.carrier) (coneK A a b)) = _
    rw [map_sum]
    simp only [e1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, Finset.sum_const, Finset.card_univ]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.smul_sum]
    rfl
  have hB : sL A R u n (bdL R (K1 A) n (FreeMod.single 1 b)) =
      u • Tc A R ((K1 A).face 0 b) +
        ∑ k : Fin (n + 1), -(altSign R k.val • u • Tc A R ((K1 A).face k.succ b)) := by
    rw [bdL_apply, Fin.sum_univ_succ, map_add, map_sum]
    simp only [map_smul, map_neg, map_single, sL_single, Fin.val_zero, Fin.val_succ, altSign_succ,
      altSign_zero, one_smul, neg_smul]
  have hC : ∑ k : Fin (n + 1), -(altSign R k.val • u • Tc A R ((K1 A).face k.succ b)) =
      -(u • ∑ k : Fin (n + 1), altSign R k.val • Tc A R ((K1 A).face k.succ b)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_comm]
  have hx : u • (Fintype.card A.carrier • FreeMod.single (1 : R.carrier) b) =
      FreeMod.single 1 b := by
    rw [← Nat.cast_smul_eq_nsmul R.carrier, smul_smul, mul_comm, hu, one_smul]
  rw [sL_single, map_smul, hA, hB, hC, smul_add, smul_sub, hx]
  abel

theorem coneAcyc (u : R.carrier) (hu : (Fintype.card A.carrier : R.carrier) * u = 1) :
    Acyc R (K1 A) := by
  intro n z hz
  refine ⟨sL A R u (n + 1) z, ?_⟩
  have key : (bdL R (K1 A) (n + 1)).comp (sL A R u (n + 1)) +
      (sL A R u n).comp (bdL R (K1 A) n) = LinearMap.id :=
    FM.ext _ _ (fun b => gen A R u hu n b)
  have := LinearMap.congr_fun key z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
  rw [hz, map_zero, add_zero] at this
  exact this.symm

end ConeAcyc

theorem SubAcyc (R : CommRingData) (X : PointedSSet) (hX : ∀ n (a b : X.obj n), a = b) :
    Acyc R X := by
  let _ : Fintype (zmodAb 1 Nat.one_pos).carrier := inferInstanceAs (Fintype (Fin 1))
  have hKz : ∀ n (a b : (K1 (zmodAb 1 Nat.one_pos)).obj n), a = b := fun n a b =>
    C1.ext _ (fun i j => Subsingleton.elim (α := Fin 1) _ _)
  have hc : (Fintype.card (zmodAb 1 Nat.one_pos).carrier : R.carrier) * 1 = 1 := by
    rw [mul_one, show Fintype.card (zmodAb 1 Nat.one_pos).carrier = 1 from Fintype.card_fin 1,
      Nat.cast_one]
  exact transfer R (toSub X _ hKz) (toSub _ X hX) (fun n a => hX n _ _)
    (coneAcyc (zmodAb 1 Nat.one_pos) R 1 hc)



section Iso1
variable (A : AbGroupData)

theorem Z0full {n : Nat} (x : (loopSpace (K2 A)).obj n) (u : Fin (n + 1)) (v w : Fin (n + 2)) :
    Cocycle2.val x.1 u.succ v w = A.zero := by
  cases v using Fin.cases with
  | zero => exact Cocycle2.nonmono x.1 _ _ _ (Or.inl (by simp))
  | succ v =>
    cases w using Fin.cases with
    | zero => exact Cocycle2.nonmono x.1 _ _ _ (Or.inr (by simp))
    | succ w => exact Z0s A x u v w

def i1f (n : Nat) (x : (loopSpace (K2 A)).obj n) : (K1 A).obj n :=
  (show Cocycle1 A n from
  { val := fun i j => Cocycle2.val x.1 0 i.succ j.succ
    diag := fun i => Cocycle2.degen2 x.1 _ _
    cocycle := fun i j k hij hjk => by
      have h := Cocycle2.cocycle x.1 0 i.succ j.succ k.succ (by simp)
        (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
      rw [Z0s A x i j k, A.zero_add] at h
      show A.add (Cocycle2.val x.1 0 i.succ j.succ) (Cocycle2.val x.1 0 j.succ k.succ) =
        Cocycle2.val x.1 0 i.succ k.succ
      rw [h]; exact A.add_comm _ _
    nonmono := fun i j h =>
      Cocycle2.nonmono x.1 _ _ _ (Or.inr (by simp only [Fin.val_succ]; omega)) })

def I1 : PointedSSetMap (loopSpace (K2 A)) (K1 A) where
  map := i1f A
  map_face := fun {n} i x => by
    apply C1.ext; intro a b
    show Cocycle2.val x.1 (finDelta i.succ 0) (finDelta i.succ a.succ) (finDelta i.succ b.succ) =
      Cocycle2.val x.1 0 (finDelta i a).succ (finDelta i b).succ
    rw [fd_succ_zero, fd_succ_succ, fd_succ_succ]
  map_degen := fun {n} i x => by
    apply C1.ext; intro a b
    show Cocycle2.val x.1 (finSigma i.succ 0) (finSigma i.succ a.succ) (finSigma i.succ b.succ) =
      Cocycle2.val x.1 0 (finSigma i a).succ (finSigma i b).succ
    rw [fs_zero, fs_succ_succ, fs_succ_succ]
  map_pt := by
    apply C1.ext; intro a b
    show Cocycle2.val ((K2 A).ptAt 1) 0 a.succ b.succ = A.zero
    rw [K2pt_val]

def i1c (n : Nat) (b : (K1 A).obj n) : Cocycle2 A (n + 1) where
  val u v w := Fin.cases (motive := fun _ => A.carrier)
    (Fin.cases (motive := fun _ => A.carrier) A.zero
      (fun v' => Fin.cases (motive := fun _ => A.carrier) A.zero
        (fun w' => Cocycle1.val b v' w') w) v)
    (fun _ => A.zero) u
  degen1 i j := by
    cases i using Fin.cases with
    | zero => simp only [Fin.cases_zero]
    | succ i => simp only [Fin.cases_succ]
  degen2 i j := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]
      | succ j => simp only [Fin.cases_zero, Fin.cases_succ]; exact Cocycle1.diag b j
    | succ i => simp only [Fin.cases_succ]
  cocycle i j k l hij hjk hkl := by
    cases i using Fin.cases with
    | succ i =>
      cases j using Fin.cases with
      | zero => simp only [Fin.val_succ, Fin.val_zero] at hij; omega
      | succ j => simp only [Fin.cases_succ]
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]
      | succ j =>
        cases k using Fin.cases with
        | zero => simp only [Fin.val_succ, Fin.val_zero] at hjk; omega
        | succ k =>
          cases l using Fin.cases with
          | zero => simp only [Fin.val_succ, Fin.val_zero] at hkl; omega
          | succ l =>
            simp only [Fin.cases_zero, Fin.cases_succ]
            simp only [Fin.val_succ] at hjk hkl
            rw [A.zero_add, ← Cocycle1.cocycle b j k l (by omega) (by omega)]
            exact A.add_comm _ _
  nonmono i j k h := by
    cases i using Fin.cases with
    | succ i => simp only [Fin.cases_succ]
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero]
      | succ j =>
        cases k using Fin.cases with
        | zero => simp only [Fin.cases_zero, Fin.cases_succ]
        | succ k =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          simp only [Fin.val_succ, Fin.val_zero] at h
          exact Cocycle1.nonmono b j k (by omega)

theorem i1c_s (n : Nat) (b : (K1 A).obj n) (u : Fin (n + 1)) (v w : Fin (n + 2)) :
    (i1c A n b).val u.succ v w = A.zero := by simp [i1c]
theorem i1c_00 (n : Nat) (b : (K1 A).obj n) (w : Fin (n + 2)) :
    (i1c A n b).val 0 0 w = A.zero := by simp [i1c]
theorem i1c_0s0 (n : Nat) (b : (K1 A).obj n) (v : Fin (n + 1)) :
    (i1c A n b).val 0 v.succ 0 = A.zero := by simp [i1c]
theorem i1c_0ss (n : Nat) (b : (K1 A).obj n) (v w : Fin (n + 1)) :
    (i1c A n b).val 0 v.succ w.succ = Cocycle1.val b v w := by simp [i1c]

def i1g (n : Nat) (b : (K1 A).obj n) : (loopSpace (K2 A)).obj n :=
  ⟨i1c A n b, by
    apply C2.ext; intro u v w
    show (i1c A n b).val (finDelta ⟨0, by omega⟩ u) (finDelta ⟨0, by omega⟩ v) (finDelta ⟨0, by omega⟩ w) =
      Cocycle2.val ((K2 A).ptAt n) u v w
    rw [fd_zero', K2pt_val, i1c_s]⟩

theorem i1_left (n : Nat) (x : (loopSpace (K2 A)).obj n) : i1g A n ((I1 A).map n x) = x := by
  apply Subtype.ext
  apply C2.ext; intro u v w
  show (i1c A n (i1f A n x)).val u v w = Cocycle2.val x.1 u v w
  cases u using Fin.cases with
  | succ u => rw [i1c_s, Z0full A x u v w]
  | zero =>
    cases v using Fin.cases with
    | zero => rw [i1c_00, Cocycle2.degen1 x.1]
    | succ v =>
      cases w using Fin.cases with
      | zero => rw [i1c_0s0, Cocycle2.nonmono x.1 _ _ _ (Or.inr (by simp))]
      | succ w => rw [i1c_0ss]; rfl

theorem i1_right (n : Nat) (b : (K1 A).obj n) : (I1 A).map n (i1g A n b) = b := by
  apply C1.ext; intro i j
  exact i1c_0ss A n b i j

def iso1 : PointedSSetIso (loopSpace (K2 A)) (K1 A) :=
  mkIso (I1 A) (i1g A) (i1_left A) (i1_right A)

theorem OK2_sub0 (a b : (loopSpace (K2 A)).obj 0) : a = b := by
  have := congrArg ((iso1 A).invFun.map 0) (K1sub0 A ((iso1 A).toFun.map 0 a) ((iso1 A).toFun.map 0 b))
  rwa [(iso1 A).left_inv, (iso1 A).left_inv] at this

end Iso1


section Iso2
variable (A : AbGroupData)

theorem fd1_ne1 {m : Nat} (h : 1 < m + 2) (v : Fin (m + 1)) : (finDelta ⟨1, h⟩ v).val ≠ 1 := by
  rw [fdv]
  split
  · next hv => simp only [Fin.val_mk] at hv; omega
  · next hv => simp only [Fin.val_mk] at hv; omega

theorem Z1s {n : Nat} (y : (loopSpace2 (K2 A)).obj n) (v w : Fin (n + 1)) :
    Cocycle2.val y.1.1 0 v.succ.succ w.succ.succ = A.zero := by
  have h := congrArg (fun c : (loopSpace (K2 A)).obj n => Cocycle2.val c.1 0 v.succ w.succ) y.2
  change Cocycle2.val y.1.1 (finDelta ⟨1, _⟩ 0) (finDelta ⟨1, _⟩ v.succ)
    (finDelta ⟨1, _⟩ w.succ) = Cocycle2.val ((loopSpace (K2 A)).ptAt n).1 0 v.succ w.succ at h
  rw [fd_one', fd_one_succ, fd_one_succ, Opt_val] at h
  exact h

theorem Z1full {n : Nat} (y : (loopSpace2 (K2 A)).obj n) (v : Fin (n + 1)) (w : Fin (n + 3)) :
    Cocycle2.val y.1.1 0 v.succ.succ w = A.zero := by
  cases w using Fin.cases with
  | zero => exact Cocycle2.nonmono y.1.1 _ _ _ (Or.inr (by simp))
  | succ w =>
    cases w using Fin.cases with
    | zero => exact Cocycle2.nonmono y.1.1 _ _ _ (Or.inr (by simp))
    | succ w => exact Z1s A y v w

theorem key2 {n : Nat} (y : (loopSpace2 (K2 A)).obj n) (w : Fin (n + 1)) :
    Cocycle2.val y.1.1 0 (Fin.succ 0) w.succ.succ =
      Cocycle2.val y.1.1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) := by
  have h := Cocycle2.cocycle y.1.1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) w.succ.succ
    (by simp only [Fin.val_succ, Fin.val_zero]; omega)
    (by simp only [Fin.val_succ, Fin.val_zero]; omega)
    (by simp only [Fin.val_succ, Fin.val_zero]; omega)
  rw [Z0s A y.1 0 (Fin.succ 0) w.succ, Z1s A y 0 w, A.zero_add, A.zero_add] at h
  exact h

def i2f (n : Nat) (y : (loopSpace2 (K2 A)).obj n) : (K0 A).obj n :=
  Cocycle2.val y.1.1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))

def I2 : PointedSSetMap (loopSpace2 (K2 A)) (K0 A) where
  map := i2f A
  map_face := fun {n} i y => by
    show Cocycle2.val y.1.1 (finDelta i.succ.succ 0) (finDelta i.succ.succ (Fin.succ 0))
      (finDelta i.succ.succ (Fin.succ (Fin.succ 0))) =
        Cocycle2.val y.1.1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
    simp only [fd_succ_zero, fd_succ_succ]
    exact key2 A y (finDelta i 0)
  map_degen := fun {n} i y => by
    show Cocycle2.val y.1.1 (finSigma i.succ.succ 0) (finSigma i.succ.succ (Fin.succ 0))
      (finSigma i.succ.succ (Fin.succ (Fin.succ 0))) =
        Cocycle2.val y.1.1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
    simp only [fs_zero, fs_succ_succ]
  map_pt := by
    show Cocycle2.val ((loopSpace (K2 A)).ptAt 1).1 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) = A.zero
    rw [Opt_val]

def i2c (n : Nat) (a : A.carrier) : Cocycle2 A (n + 2) where
  val u v w := if u.val = 0 ∧ v.val = 1 ∧ 2 ≤ w.val then a else A.zero
  degen1 i j := if_neg (by omega)
  degen2 i j := if_neg (by omega)
  cocycle i j k l hij hjk hkl := by
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [A.zero_add, A.add_zero])
      | (rw [A.add_zero, A.zero_add])
  nonmono i j k h := if_neg (by omega)

def i2g (n : Nat) (a : (K0 A).obj n) : (loopSpace2 (K2 A)).obj n :=
  ⟨⟨i2c A n a, by
    apply C2.ext; intro u v w
    show (i2c A n a).val (finDelta ⟨0, by omega⟩ u) (finDelta ⟨0, by omega⟩ v) (finDelta ⟨0, by omega⟩ w) =
      Cocycle2.val ((K2 A).ptAt (n + 1)) u v w
    rw [K2pt_val, fd_zero', fd_zero', fd_zero']
    exact if_neg (t := a) (show ¬ ((Fin.succ u).val = 0 ∧ (Fin.succ v).val = 1 ∧ 2 ≤ (Fin.succ w).val) by
      simp only [Fin.val_succ]; omega)⟩, by
    apply Subtype.ext
    apply C2.ext; intro u v w
    show (i2c A n a).val (finDelta ⟨1, by omega⟩ u) (finDelta ⟨1, by omega⟩ v) (finDelta ⟨1, by omega⟩ w) =
      Cocycle2.val ((loopSpace (K2 A)).ptAt n).1 u v w
    rw [Opt_val]
    exact if_neg (fun ⟨_, h2, _⟩ => fd1_ne1 _ _ h2)⟩

theorem i2_left (n : Nat) (y : (loopSpace2 (K2 A)).obj n) : i2g A n ((I2 A).map n y) = y := by
  apply Subtype.ext; apply Subtype.ext
  apply C2.ext; intro u v w
  show (if u.val = 0 ∧ v.val = 1 ∧ 2 ≤ w.val then i2f A n y else A.zero) = Cocycle2.val y.1.1 u v w
  split_ifs with h
  · obtain ⟨hu, hv, hw⟩ := h
    have eu : u = 0 := Fin.ext hu
    have ev : v = Fin.succ 0 := Fin.ext (by simp [hv])
    have ew : w = (⟨w.val - 2, by omega⟩ : Fin (n + 1)).succ.succ := Fin.ext (by simp; omega)
    rw [eu, ev, ew]
    exact (key2 A y _).symm
  · cases u using Fin.cases with
    | succ u => exact (Z0full A y.1 u v w).symm
    | zero =>
      cases v using Fin.cases with
      | zero => exact (Cocycle2.degen1 y.1.1 _ _).symm
      | succ v =>
        cases v using Fin.cases with
        | succ v => exact (Z1full A y v w).symm
        | zero =>
          cases w using Fin.cases with
          | zero => exact (Cocycle2.nonmono y.1.1 _ _ _ (Or.inr (by simp))).symm
          | succ w =>
            cases w using Fin.cases with
            | zero => exact (Cocycle2.degen2 y.1.1 _ _).symm
            | succ w => exact absurd ⟨by simp, by simp, by simp⟩ h

theorem i2_right (n : Nat) (a : (K0 A).obj n) : (I2 A).map n (i2g A n a) = a := by
  show (i2c A n a).val 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) = a
  exact if_pos (t := a) (e := A.zero) (show (0 : Fin (n + 3)).val = 0 ∧ (Fin.succ (0 : Fin (n + 2))).val = 1 ∧
    2 ≤ (Fin.succ (Fin.succ (0 : Fin (n + 1)))).val from
    ⟨by simp only [Fin.val_zero], by simp only [Fin.val_succ, Fin.val_zero],
      by simp only [Fin.val_succ, Fin.val_zero]; omega⟩)

def iso2 : PointedSSetIso (loopSpace2 (K2 A)) (K0 A) :=
  mkIso (I2 A) (i2g A) (i2_left A) (i2_right A)

end Iso2


theorem fm_sub_eq {R : CommRingData} {α : Type} (a b : FreeMod R α) :
    FreeMod.sub a b = a - b := rfl
theorem fm_zero_eq {R : CommRingData} {α : Type} : FreeMod.zero R α = 0 := rfl

noncomputable def phiF (R : CommRingData) (A : AbGroupData) {X : PointedSSet} (τ : PointedSSetMap X (K0 A))
    (x : X.obj 0) : FreeMod R (X.obj 0) →ₗ[R.carrier] R.carrier :=
  FM.lift (fun z : X.obj 0 =>
    @ite _ (τ.map 0 z = τ.map 0 x) (Classical.propDecidable _) (1 : R.carrier) 0)

theorem phiF_single (R : CommRingData) (A : AbGroupData) {X : PointedSSet}
    (τ : PointedSSetMap X (K0 A)) (x : X.obj 0) (r : R.carrier) (z : X.obj 0) :
    phiF R A τ x (FreeMod.single r z) =
      r • @ite _ (τ.map 0 z = τ.map 0 x) (Classical.propDecidable _) (1 : R.carrier) 0 := rfl

theorem H0wit (R : CommRingData) (hR : R.Nontrivial) (A : AbGroupData) {X Y : PointedSSet}
    (f : PointedSSetMap X Y) (hY0 : ∀ u v : Y.obj 0, u = v) (τ : PointedSSetMap X (K0 A))
    (x y : X.obj 0) (hxy : τ.map 0 x ≠ τ.map 0 y) :
    ∃ c1 c2 : Homology R X 0, c1 ≠ c2 ∧ homologyMap R f 0 c1 = homologyMap R f 0 c2 := by
  refine ⟨Quot.mk _ ⟨FreeMod.single 1 x, trivial⟩, Quot.mk _ ⟨FreeMod.single 1 y, trivial⟩, ?_, ?_⟩
  · intro h
    have hφ : ∀ w : FreeMod R (X.obj 1), phiF R A τ x (bdL R X 0 w) = 0 := by
      intro w
      have : (phiF R A τ x).comp (bdL R X 0) = 0 := by
        apply FM.ext; intro w
        rw [LinearMap.comp_apply, LinearMap.zero_apply, bdL_apply, Fin.sum_univ_two]
        have e : ∀ i, τ.map 0 (X.face i w) = τ.map 1 w := fun i => τ.map_face i w
        simp only [map_add, map_neg, map_single, phiF_single, Fin.val_zero, Fin.val_one,
          altSign_zero, altSign_one, neg_smul, one_smul]
        have h01 := (e 0).trans (e 1).symm
        split_ifs with h0 h1 h1
        · exact add_neg_cancel _
        · exact absurd (h01.symm.trans h0) h1
        · exact absurd (h01.trans h1) h0
        · exact add_neg_cancel _
      exact LinearMap.congr_fun this w
    have wd : ∀ z1 z2 : Cycle R X 0, Homologous R X 0 z1 z2 → phiF R A τ x z1.1 = phiF R A τ x z2.1 := by
      intro z1 z2 hz
      obtain ⟨b, hb⟩ := hz
      have h1 := congrArg (phiF R A τ x) hb
      have h2 : phiF R A τ x (FreeMod.sub z1.1 z2.1) = 0 :=
        h1.trans ((congrArg (phiF R A τ x) (bdry_eq_L R X 0 b)).trans (hφ b))
      have h3 := LinearMap.map_sub (phiF R A τ x) z1.1 z2.1
      exact sub_eq_zero.mp (h3.symm.trans h2)
    have := congrArg (Quot.lift (fun z : Cycle R X 0 => phiF R A τ x z.1) wd) h
    change phiF R A τ x (FreeMod.single 1 x) = phiF R A τ x (FreeMod.single 1 y) at this
    rw [phiF_single, phiF_single, if_pos rfl, if_neg (Ne.symm hxy), smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero] at this
    exact hR this
  · show Quot.mk (Homologous R Y 0) ⟨FreeMod.single 1 (f.map 0 x), trivial⟩ =
      Quot.mk (Homologous R Y 0) ⟨FreeMod.single 1 (f.map 0 y), trivial⟩
    rw [hY0 (f.map 0 x) (f.map 0 y)]

def ringHomInt : intRing.carrier →+* ℤ where
  toFun := fun x => x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem psi_bd (A : AbGroupData) (c : Cocycle1 A 2) :
    c.val (Fin.succ 0) (Fin.succ (Fin.succ 0)) +
      (-(c.val 0 (Fin.succ (Fin.succ 0))) + c.val 0 (Fin.succ 0)) = 0 := by
  have hc : c.val 0 (Fin.succ 0) + c.val (Fin.succ 0) (Fin.succ (Fin.succ 0)) =
      c.val 0 (Fin.succ (Fin.succ 0)) :=
    c.cocycle 0 (Fin.succ 0) (Fin.succ (Fin.succ 0)) (by decide) (by decide)
  rw [← hc]
  abel

def psiF (A : AbGroupData) [Module intRing.carrier A.carrier] (X : PointedSSet)
    (τ : PointedSSetMap X (K1 A)) : FreeMod intRing (X.obj 1) →ₗ[intRing.carrier] A.carrier :=
  FM.lift (fun z : X.obj 1 => Cocycle1.val (τ.map 1 z) 0 (Fin.succ 0))

theorem psiF_single (A : AbGroupData) [Module intRing.carrier A.carrier] (X : PointedSSet)
    (τ : PointedSSetMap X (K1 A)) (r : intRing.carrier) (z : X.obj 1) :
    psiF A X τ (FreeMod.single r z) = r • Cocycle1.val (τ.map 1 z) 0 (Fin.succ 0) := rfl

theorem H1wit (A : AbGroupData) [Module intRing.carrier A.carrier] {X Y : PointedSSet}
    (f : PointedSSetMap X Y) (hY : ∀ n (u v : Y.obj n), u = v) (hX0 : ∀ u v : X.obj 0, u = v)
    (τ : PointedSSetMap X (K1 A)) (x : X.obj 1)
    (hx : Cocycle1.val (τ.map 1 x) 0 (Fin.succ 0) ≠ A.zero) : ¬ IsHREquiv intRing f := by
  intro hf
  have hψ : ∀ w : FreeMod intRing (X.obj 2), psiF A X τ (bdL intRing X 1 w) = 0 := by
    intro w
    have : (psiF A X τ).comp (bdL intRing X 1) = 0 := by
      apply FM.ext; intro w
      rw [LinearMap.comp_apply, LinearMap.zero_apply, bdL_apply, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [map_add, map_neg, map_smul, map_single, psiF_single, τ.map_face, Fin.val_zero,
        Fin.val_succ, altSign_succ, altSign_zero, neg_neg, one_smul, neg_smul, K1face_val,
        fd_zero, fd_succ_zero, fd_succ_succ]
      exact psi_bd A (τ.map 2 w)
    exact LinearMap.congr_fun this w
  have hcyc : IsCycle intRing X 1 (FreeMod.single 1 x) :=
    (bdry_eq_L intRing X 0 _).trans (bd0_zero intRing hX0 _)
  have himg : homologyMap intRing f 1 (Quot.mk _ ⟨FreeMod.single 1 x, hcyc⟩) =
      homologyMap intRing f 1 (homologyZero intRing X 1) := by
    show Quot.mk (Homologous intRing Y 1) ⟨FreeMod.single 1 (f.map 1 x), _⟩ =
      Quot.mk (Homologous intRing Y 1) ⟨FreeMod.zero intRing (Y.obj 1), _⟩
    apply Quot.sound
    refine ⟨FreeMod.single 1 (Y.ptAt 2), ?_⟩
    show FreeMod.sub (FreeMod.single (1 : intRing.carrier) (f.map 1 x))
      (FreeMod.zero intRing (Y.obj 1)) = bdry intRing Y 1 (FreeMod.single 1 (Y.ptAt 2))
    rw [bdry_eq_L, bdL_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one,
      fm_sub_eq, fm_zero_eq]
    simp only [map_single, Fin.val_zero, Fin.val_succ, altSign_succ, altSign_zero, neg_neg,
      one_smul, neg_smul]
    rw [hY 1 (Y.face _ _) (f.map 1 x), hY 1 (Y.face _ _) (f.map 1 x),
      hY 1 (Y.face _ _) (f.map 1 x)]
    abel
  have hinj := (hf 1).1 _ _ himg
  have wd : ∀ z1 z2 : Cycle intRing X 1, Homologous intRing X 1 z1 z2 →
      psiF A X τ z1.1 = psiF A X τ z2.1 := by
    intro z1 z2 hz
    obtain ⟨b, hb⟩ := hz
    have h1 := congrArg (psiF A X τ) hb
    have h2 : psiF A X τ (FreeMod.sub z1.1 z2.1) = 0 :=
      h1.trans ((congrArg (psiF A X τ) (bdry_eq_L intRing X 1 b)).trans (hψ b))
    have h3 := LinearMap.map_sub (psiF A X τ) z1.1 z2.1
    exact sub_eq_zero.mp (h3.symm.trans h2)
  have := congrArg (Quot.lift (fun z : Cycle intRing X 1 => psiF A X τ z.1) wd) hinj
  change psiF A X τ (FreeMod.single 1 x) = psiF A X τ (FreeMod.zero intRing (X.obj 1)) at this
  rw [psiF_single, one_smul, fm_zero_eq, map_zero] at this
  exact hx this

theorem notHR_of_wit (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y)
    (h : ∃ c1 c2 : Homology R X 0, c1 ≠ c2 ∧ homologyMap R f 0 c1 = homologyMap R f 0 c2) :
    ¬ IsHREquiv R f := fun hf => by
  obtain ⟨c1, c2, hne, heq⟩ := h
  exact hne ((hf 0).1 _ _ heq)


theorem hmzero (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y) (m : Nat) :
    homologyMap R f m (homologyZero R X m) = homologyZero R Y m := rfl

theorem perPos (p : Nat) (hp : 1 < p) (hh : Nat) {X Y : PointedSSet} (f : PointedSSetMap X Y)
    (H : IsHREquiv (zmodRing p hp) f) : IsPeriodicEquiv p hp hh f := by
  classical
  intro n
  constructor
  · intro s t hst
    apply Subtype.ext; funext k
    have := congrArg (fun s => s.1 k) hst
    exact (H _).1 _ _ this
  · intro t
    refine ⟨⟨fun k => if t.1 k = homologyZero _ Y _ then homologyZero _ X _
      else Classical.choose ((H _).2 (t.1 k)), ?_⟩, ?_⟩
    · obtain ⟨N, hN⟩ := t.2
      exact ⟨N, fun k hk => by
        show (if t.1 k = _ then _ else _) = _
        rw [if_pos (hN k hk)]⟩
    · apply Subtype.ext; funext k
      show homologyMap _ f _ (if t.1 k = _ then _ else _) = t.1 k
      split_ifs with h
      · exact (hmzero _ f _).trans h.symm
      · exact Classical.choose_spec ((H _).2 (t.1 k))

theorem perNeg (p : Nat) (hp : 1 < p) (hh : Nat) {X Y : PointedSSet} (f : PointedSSetMap X Y)
    (W : ∀ m : Nat, m = 0 → ∃ c1 c2 : Homology (zmodRing p hp) X m,
      c1 ≠ c2 ∧ homologyMap _ f m c1 = homologyMap _ f m c2) :
    ¬ IsPeriodicEquiv p hp hh f := by
  intro H
  have hm : intModNat 0 (2 * (p ^ hh - 1)) + 0 * (2 * (p ^ hh - 1)) = 0 := by
    simp [intModNat]
  obtain ⟨c1, c2, hne, heq⟩ := W _ hm
  let mk : Homology (zmodRing p hp) X (intModNat 0 (2 * (p ^ hh - 1)) + 0 * (2 * (p ^ hh - 1))) →
      PeriodicHomology p hp hh X 0 := fun c =>
    ⟨fun k => Nat.casesOn (motive := fun k => Homology (zmodRing p hp) X
        (intModNat 0 (2 * (p ^ hh - 1)) + k * (2 * (p ^ hh - 1)))) k c
        (fun k' => homologyZero _ X _),
      ⟨1, fun k hk => by
        cases k with
        | zero => omega
        | succ k => rfl⟩⟩
  have h1 : periodicHomologyMap p hp hh f 0 (mk c1) = periodicHomologyMap p hp hh f 0 (mk c2) := by
    apply Subtype.ext; funext k
    cases k with
    | zero => exact heq
    | succ k => rfl
  have h2 := (H 0).1 _ _ h1
  exact hne (congrArg (fun s => s.1 0) h2)


theorem ratNontriv : ratRing.Nontrivial := by
  intro h
  have key : ∀ a b : Int × Nat, RatRel a b → ((a.1 = 0) = (b.1 = 0)) := by
    intro a b hab
    unfold RatRel at hab
    apply propext
    constructor
    · intro h0
      rw [h0, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab.symm with h1 | h1
      · exact h1
      · exact absurd h1 (by simp only [Int.ofNat_eq_natCast]; omega)
    · intro h0
      rw [h0, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab with h1 | h1
      · exact h1
      · exact absurd h1 (by simp only [Int.ofNat_eq_natCast]; omega)
  have := congrArg (Quot.lift (fun a : Int × Nat => a.1 = 0) key) h
  have h10 : (1 : Int) = 0 := cast this.symm rfl
  exact absurd h10 (by decide)

theorem ratUnit : ratRing.IsUnit (ratRing.natCast 2) :=
  ⟨Quot.mk RatRel (1, 1), Quot.sound (a := ((2 : Int), (1 : Nat))) (b := ((1 : Int), (0 : Nat)))
    (by unfold RatRel; rfl)⟩

theorem zc_val (p : Nat) (hp : 1 < p) : ∀ n : Nat, ((zmodRing p hp).natCast n).val = n % p
  | 0 => (Nat.zero_mod p).symm
  | n + 1 => by
    show ((((zmodRing p hp).natCast n).val + 1) % p) = (n + 1) % p
    rw [zc_val p hp n, Nat.mod_add_mod]

theorem zUnit (p : Nat) (hp : 1 < p) : (zmodRing p hp).IsUnit ((zmodRing p hp).natCast (p + 1)) :=
  ⟨(zmodRing p hp).one, Fin.ext (by
    show ((((zmodRing p hp).natCast (p + 1)).val * 1) % p) = 1
    rw [zc_val, Nat.mul_one, Nat.mod_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hp])⟩

theorem zNontriv (p : Nat) (hp : 1 < p) : (zmodRing p hp).Nontrivial := fun h => by
  have := congrArg Fin.val h
  exact absurd this (by show (1 : Nat) ≠ 0; omega)


theorem Opt_sub : ∀ n (a b : (loopSpace ptSSet).obj n), a = b := fun _ _ _ => Subtype.ext rfl

theorem O2pt_sub : ∀ n (a b : (loopSpace2 ptSSet).obj n), a = b :=
  fun _ _ _ => Subtype.ext (Subtype.ext rfl)

theorem P2 (R : CommRingData) (hR : R.Nontrivial) (q : Nat) (hq : 2 ≤ q) (hq0 : 0 < q)
    (hu : R.IsUnit (R.natCast q)) :
    IsHREquiv R (loopMap (terminalMap (K2 (zmodAb q hq0)))) ∧
      ∃ c1 c2 : Homology R (loopSpace2 (K2 (zmodAb q hq0))) 0, c1 ≠ c2 ∧
        homologyMap R (loopMap2 (terminalMap (K2 (zmodAb q hq0)))) 0 c1 =
          homologyMap R (loopMap2 (terminalMap (K2 (zmodAb q hq0)))) 0 c2 := by
  obtain ⟨y, hy⟩ := hu
  constructor
  · let _ : Fintype (zmodAb q hq0).carrier := inferInstanceAs (Fintype (Fin q))
    have hc : (Fintype.card (zmodAb q hq0).carrier : R.carrier) * y = 1 := by
      rw [show Fintype.card (zmodAb q hq0).carrier = q from Fintype.card_fin q]; exact hy
    exact G R (OK2_sub0 _) (Opt_sub 0)
      (transfer R (iso1 _).toFun (iso1 _).invFun (iso1 _).left_inv (coneAcyc _ R y hc))
      (SubAcyc R _ Opt_sub) _
  · have e1 := (iso2 (zmodAb q hq0)).right_inv 0 ⟨1, by omega⟩
    have e0 := (iso2 (zmodAb q hq0)).right_inv 0 ⟨0, hq0⟩
    refine H0wit R hR (zmodAb q hq0) _ (O2pt_sub 0) (iso2 _).toFun
      ((iso2 _).invFun.map 0 ⟨1, by omega⟩) ((iso2 _).invFun.map 0 ⟨0, hq0⟩) ?_
    intro h
    have h2 : (⟨1, by omega⟩ : Fin q) = ⟨0, hq0⟩ := e1.symm.trans (h.trans e0)
    exact absurd (congrArg Fin.val h2) (by simp)

theorem P5 (A : AbGroupData) :
    (IsHREquiv intRing (loopMap (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero) ∧
    (IsHREquiv intRing (loopMap2 (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero) := by
  have hZ : intRing.Nontrivial := by show (1 : Int) ≠ 0; decide
  refine ⟨⟨fun hf => ?_, fun hA => ?_⟩, ⟨fun hf => ?_, fun hA => ?_⟩⟩
  · by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    letI : Module intRing.carrier A.carrier := Module.compHom A.carrier ringHomInt
    refine H1wit A _ Opt_sub (OK2_sub0 A) (iso1 A).toFun
      ((iso1 A).invFun.map 1 (coneK A a (K1 A).pt)) ?_ hf
    have e := congrArg (fun c : (K1 A).obj 1 => Cocycle1.val c 0 (Fin.succ 0))
      ((iso1 A).right_inv 1 (coneK A a (K1 A).pt))
    have hv : Cocycle1.val (coneK A a (K1 A).pt) 0 (Fin.succ 0) = a := by
      show (cone A a (K1 A).pt).val 0 (Fin.succ 0) = a
      rw [cone_0s]
      exact (congrArg (A.add a) (Cocycle1.diag _ 0)).trans (A.add_zero a)
    intro h
    exact ha (hv.symm.trans (e.symm.trans h))
  · have hs : ∀ n (a b : (loopSpace (K2 A)).obj n), a = b := fun n a b =>
      Subtype.ext (C2.ext A (fun _ _ _ => (hA _).trans (hA _).symm))
    exact G intRing (hs 0) (Opt_sub 0) (SubAcyc intRing _ hs) (SubAcyc intRing _ Opt_sub) _
  · by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := hne
    exact notHR_of_wit intRing _ (H0wit intRing hZ A _ (O2pt_sub 0) (iso2 A).toFun
      ((iso2 A).invFun.map 0 a) ((iso2 A).invFun.map 0 A.zero)
      (fun h => ha (((iso2 A).right_inv 0 a).symm.trans
        (h.trans ((iso2 A).right_inv 0 A.zero))))) hf
  · have hs : ∀ n (a b : (loopSpace2 (K2 A)).obj n), a = b := fun n a b =>
      Subtype.ext (Subtype.ext (C2.ext A (fun _ _ _ => (hA _).trans (hA _).symm)))
    exact G intRing (hs 0) (O2pt_sub 0) (SubAcyc intRing _ hs) (SubAcyc intRing _ O2pt_sub) _

end OMA.P_mo_330158

open OMA.S_mo_330158 OMA.P_mo_330158 in
theorem OMA.solution : type_of% @OMA.S_mo_330158.main := by
  refine ⟨fun A => ⟨⟨iso1 A⟩, ⟨iso2 A⟩⟩, ?_, ⟨?_, ?_⟩, ?_, fun A => P5 A⟩
  · intro R hR q hq hu
    have h := P2 R hR q hq (by omega) hu
    exact ⟨h.1, notHR_of_wit R _ h.2⟩
  · have h := P2 ratRing ratNontriv 2 le_rfl (by omega) ratUnit
    exact ⟨_, _, _, h.1, notHR_of_wit _ _ h.2⟩
  · intro p hp
    have h := P2 (zmodRing p hp) (zNontriv p hp) (p + 1) (by omega) (by omega) (zUnit p hp)
    exact ⟨_, _, _, h.1, notHR_of_wit _ _ h.2⟩
  · intro p hp hh _
    have h := P2 (zmodRing p hp) (zNontriv p hp) (p + 1) (by omega) (by omega) (zUnit p hp)
    exact ⟨_, _, _, perPos p hp hh _ h.1, perNeg p hp hh _ (fun m hm => by subst hm; exact h.2)⟩
