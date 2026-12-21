import OMAStatements.S_mo_481190
import Mathlib.Tactic.Abel

open OMA.S_mo_481190

namespace OMA.P_mo_481190

variable {k : OMA.S_mo_481190.CommRing}

instance instAddK (M : KMod k) : Add M.Carrier := ⟨M.add⟩
instance instZeroK (M : KMod k) : Zero M.Carrier := ⟨M.zero⟩
instance instNegK (M : KMod k) : Neg M.Carrier := ⟨M.neg⟩
instance instACG (M : KMod k) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem addE (M : KMod k) (x y : M.Carrier) : M.add x y = x + y := rfl
theorem zeroE (M : KMod k) : M.zero = 0 := rfl
theorem negE (M : KMod k) (x : M.Carrier) : M.neg x = -x := rfl

theorem lmap_add {M N : KMod k} (f : KLinMap M N) (x y : M.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem lmap_zero {M N : KMod k} (f : KLinMap M N) : f.toFun 0 = 0 := by
  have h : f.toFun (0 + 0) = f.toFun 0 + f.toFun 0 := f.map_add 0 0
  rw [add_zero] at h
  have h2 : f.toFun 0 + f.toFun 0 - f.toFun 0 = f.toFun 0 - f.toFun 0 := by rw [← h]
  simpa using h2

theorem lmap_neg {M N : KMod k} (f : KLinMap M N) (x : M.Carrier) : f.toFun (-x) = -f.toFun x := by
  have h : f.toFun (-x) + f.toFun x = 0 := by rw [← lmap_add, neg_add_cancel, lmap_zero]
  exact eq_neg_of_add_eq_zero_left h

theorem lmap_sub {M N : KMod k} (f : KLinMap M N) (x y : M.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, lmap_add, lmap_neg, ← sub_eq_add_neg]

theorem smul_zero' (M : KMod k) (r : k.Carrier) : M.smul r 0 = 0 := by
  have h : M.smul r (0 + 0) = M.smul r 0 + M.smul r 0 := M.smul_add r 0 0
  rw [add_zero] at h
  have h2 : M.smul r 0 + M.smul r 0 - M.smul r 0 = M.smul r 0 - M.smul r 0 := by rw [← h]
  simpa using h2

theorem smul_neg' (M : KMod k) (r : k.Carrier) (x : M.Carrier) : M.smul r (-x) = -M.smul r x := by
  have h : M.smul r (-x) + M.smul r x = 0 := by rw [← addE, ← M.smul_add, addE, neg_add_cancel, smul_zero']
  exact eq_neg_of_add_eq_zero_left h

/-! reidx -/

theorem reidx_trans {ι : Type} (F : ι → KMod k) {a b c : ι} (e1 : a = b) (e2 : b = c)
    (x : (F a).Carrier) : reidx F e2 (reidx F e1 x) = reidx F (e1.trans e2) x := by
  subst e1; subst e2; rfl

theorem reidx_self {ι : Type} (F : ι → KMod k) {a : ι} (e : a = a) (x : (F a).Carrier) :
    reidx F e x = x := rfl

theorem reidx_add {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (x y : (F a).Carrier) :
    reidx F e (x + y) = reidx F e x + reidx F e y := by subst e; rfl

theorem reidx_zero {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) :
    reidx F e (0 : (F a).Carrier) = 0 := by subst e; rfl

theorem reidx_neg {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (x : (F a).Carrier) :
    reidx F e (-x) = -reidx F e x := by subst e; rfl

theorem reidx_sub {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (x y : (F a).Carrier) :
    reidx F e (x - y) = reidx F e x - reidx F e y := by subst e; rfl

theorem reidx_smul {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (r : k.Carrier)
    (x : (F a).Carrier) : reidx F e ((F a).smul r x) = (F b).smul r (reidx F e x) := by subst e; rfl

theorem reidx_eq_iff {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (x : (F a).Carrier)
    (y : (F b).Carrier) : reidx F e x = y ↔ x = reidx F e.symm y := by subst e; rfl

theorem d_reidx (X : CochainComplex k) {a b : Int} (e : a = b) (x : (X.obj a).Carrier) :
    (X.d b).toFun (reidx X.obj e x) = reidx X.obj (congrArg (· + 1) e) ((X.d a).toFun x) := by
  subst e; rfl

theorem cm_reidx {X Y : CochainComplex k} (g : ChainMap X Y) {a b : Int} (e : a = b)
    (x : (X.obj a).Carrier) : (g.f b).toFun (reidx X.obj e x) = reidx Y.obj e ((g.f a).toFun x) := by
  subst e; rfl

theorem signAct_eq (M : KMod k) (m : Int) (x : M.Carrier) :
    signAct M m x = if m % 2 = 0 then x else -x := rfl

theorem sign_reidx {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (s : Int) (x : (F a).Carrier) :
    signAct (F b) s (reidx F e x) = reidx F e (signAct (F a) s x) := by subst e; rfl

theorem reidx_sign {ι : Type} (F : ι → KMod k) {a b : ι} (e : a = b) (s : Int) (x : (F a).Carrier) :
    reidx F e (signAct (F a) s x) = signAct (F b) s (reidx F e x) := by subst e; rfl

/-! opt modules -/

def optLin (M : KMod k) (x : M.Carrier) : (b : Bool) → KLinMap (optKMod k b) M
  | true => ⟨fun r => M.smul r x, fun r s => M.add_smul r s x, fun r s => M.mul_smul r s x⟩
  | false => KLinMap.zero _ _

def oneT (k : OMA.S_mo_481190.CommRing) : (optKMod k true).Carrier := k.one

def toK {k : OMA.S_mo_481190.CommRing} (x : (optKMod k true).Carrier) : k.Carrier := x

def oE (k : OMA.S_mo_481190.CommRing) {b : Bool} (hb : b = true) : (optKMod k b).Carrier :=
  reidx (optKMod k) hb.symm (oneT k)

theorem opt_true {b : Bool} (hb : b = true) (x : (optKMod k b).Carrier) :
    x = (optKMod k b).smul (toK (reidx (optKMod k) hb x)) (oE k hb) := by
  subst hb
  exact ((k.mul_comm _ _).trans (k.one_mul x)).symm

theorem opt_false {b : Bool} (hb : b = false) (x : (optKMod k b).Carrier) : x = 0 := by
  subst hb; rfl

theorem opt_ext {M : KMod k} {b : Bool} (g h : KLinMap (optKMod k b) M)
    (H : ∀ hb : b = true, g.toFun (oE k hb) = h.toFun (oE k hb)) (x : (optKMod k b).Carrier) :
    g.toFun x = h.toFun x := by
  cases b with
  | false => rw [opt_false rfl x, lmap_zero, lmap_zero]
  | true => rw [opt_true rfl x, g.map_smul, h.map_smul, H rfl]

theorem optLin_oE (M : KMod k) (x : M.Carrier) {b : Bool} (hb : b = true) :
    (optLin M x b).toFun (oE k hb) = x := by
  subst hb; exact M.one_smul x

/-! disks and spheres -/

theorem dB0 (n : Int) : (decide (n = n) || decide (n = n + 1)) = true := by simp
theorem dB1 (n : Int) : (decide (n + 1 = n) || decide (n + 1 = n + 1)) = true := by simp
theorem sB (n : Int) : decide (n + 1 = n + 1) = true := by simp

def dE0 (k : OMA.S_mo_481190.CommRing) (n : Int) : ((diskComplex k n).obj n).Carrier := oE k (dB0 n)
def dE1 (k : OMA.S_mo_481190.CommRing) (n : Int) : ((diskComplex k n).obj (n + 1)).Carrier :=
  oE k (dB1 n)
def sE (k : OMA.S_mo_481190.CommRing) (n : Int) : ((sphereComplex k n).obj (n + 1)).Carrier :=
  oE k (sB n)

theorem disk_d0 (n : Int) : ((diskComplex k n).d n).toFun (dE0 k n) = dE1 k n := by
  dsimp only [diskComplex, dE0, dE1, oE]
  rw [dif_pos rfl]
  dsimp only
  rw [reidx_trans, reidx_trans]

theorem disk_d_ne (n m : Int) (hm : m ≠ n) (r : ((diskComplex k n).obj m).Carrier) :
    ((diskComplex k n).d m).toFun r = 0 := by
  dsimp only [diskComplex]
  rw [dif_neg hm]; rfl

theorem sphereIncl_E (n : Int) : ((sphereInclDisk k n).f (n + 1)).toFun (sE k n) = dE1 k n := by
  dsimp only [sphereInclDisk, sE, dE1, oE]
  rw [dif_pos rfl]
  dsimp only
  rw [reidx_trans, reidx_trans]

theorem sphere_d (n m : Int) (r : ((sphereComplex k n).obj m).Carrier) :
    ((sphereComplex k n).d m).toFun r = 0 := rfl

theorem disk_other_zero {n m : Int} (h0 : m ≠ n) (h1 : m ≠ n + 1)
    (r : ((diskComplex k n).obj m).Carrier) : r = 0 :=
  opt_false (by simp [h0, h1]) r

theorem sphere_other_zero {n m : Int} (h1 : m ≠ n + 1)
    (r : ((sphereComplex k n).obj m).Carrier) : r = 0 :=
  opt_false (by simp [h1]) r

theorem diskObj_ext {M : KMod k} {n m : Int} (g h : KLinMap ((diskComplex k n).obj m) M)
    (H0 : ∀ e : n = m, g.toFun (reidx (diskComplex k n).obj e (dE0 k n)) =
      h.toFun (reidx (diskComplex k n).obj e (dE0 k n)))
    (H1 : ∀ e : n + 1 = m, g.toFun (reidx (diskComplex k n).obj e (dE1 k n)) =
      h.toFun (reidx (diskComplex k n).obj e (dE1 k n)))
    (r : ((diskComplex k n).obj m).Carrier) : g.toFun r = h.toFun r := by
  by_cases e0 : n = m
  · subst e0
    exact opt_ext g h (fun _ => H0 rfl) r
  · by_cases e1 : n + 1 = m
    · subst e1
      exact opt_ext g h (fun _ => H1 rfl) r
    · rw [disk_other_zero (Ne.symm e0) (Ne.symm e1) r, lmap_zero, lmap_zero]

theorem sphereObj_ext {M : KMod k} {n m : Int} (g h : KLinMap ((sphereComplex k n).obj m) M)
    (H : ∀ e : n + 1 = m, g.toFun (reidx (sphereComplex k n).obj e (sE k n)) =
      h.toFun (reidx (sphereComplex k n).obj e (sE k n)))
    (r : ((sphereComplex k n).obj m).Carrier) : g.toFun r = h.toFun r := by
  by_cases e1 : n + 1 = m
  · subst e1
    exact opt_ext g h (fun _ => H rfl) r
  · rw [sphere_other_zero (Ne.symm e1) r, lmap_zero, lmap_zero]

def dX (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) (m : Int) : (X.obj m).Carrier :=
  if h : m = n then reidx X.obj h.symm x
  else if h' : m = n + 1 then reidx X.obj h'.symm ((X.d n).toFun x) else 0

theorem dX_n (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) : dX X n x n = x := by
  rw [dX, dif_pos rfl]; rfl

theorem dX_n1 (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    dX X n x (n + 1) = (X.d n).toFun x := by
  rw [dX, dif_neg (by omega), dif_pos rfl]; rfl

def dLin (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) (m : Int) :
    KLinMap ((diskComplex k n).obj m) (X.obj m) :=
  optLin (X.obj m) (dX X n x m) _

theorem dLin_E0 (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    (dLin X n x n).toFun (dE0 k n) = x := by
  show (optLin (X.obj n) (dX X n x n) _).toFun (oE k (dB0 n)) = x
  rw [optLin_oE, dX_n]

theorem dLin_E1 (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    (dLin X n x (n + 1)).toFun (dE1 k n) = (X.d n).toFun x := by
  show (optLin (X.obj (n + 1)) (dX X n x (n + 1)) _).toFun (oE k (dB1 n)) = _
  rw [optLin_oE, dX_n1]

def diskMap (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    ChainMap (diskComplex k n) X where
  f := fun m => dLin X n x m
  comm := fun m r => by
    apply diskObj_ext (KLinMap.comp (X.d m) (dLin X n x m))
      (KLinMap.comp (dLin X n x (m + 1)) ((diskComplex k n).d m)) ?_ ?_ r
    · intro e; cases e
      show (X.d n).toFun ((dLin X n x n).toFun (dE0 k n)) =
        (dLin X n x (n + 1)).toFun (((diskComplex k n).d n).toFun (dE0 k n))
      rw [dLin_E0, disk_d0, dLin_E1]
    · intro e; cases e
      show (X.d (n + 1)).toFun ((dLin X n x (n + 1)).toFun (dE1 k n)) =
        (dLin X n x (n + 1 + 1)).toFun (((diskComplex k n).d (n + 1)).toFun (dE1 k n))
      rw [dLin_E1, X.d_sq, disk_d_ne n (n + 1) (by omega), lmap_zero]; rfl

theorem diskMap_E0 (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    ((diskMap X n x).f n).toFun (dE0 k n) = x := dLin_E0 X n x

theorem diskMap_E1 (X : CochainComplex k) (n : Int) (x : (X.obj n).Carrier) :
    ((diskMap X n x).f (n + 1)).toFun (dE1 k n) = (X.d n).toFun x := dLin_E1 X n x

theorem disk_ext {X : CochainComplex k} {n : Int} (g h : ChainMap (diskComplex k n) X)
    (H : (g.f n).toFun (dE0 k n) = (h.f n).toFun (dE0 k n)) : ChainMap.Eqv g h := by
  intro m r
  apply diskObj_ext (g.f m) (h.f m) ?_ ?_ r
  · intro e; cases e; exact H
  · intro e; cases e
    show (g.f (n + 1)).toFun (dE1 k n) = (h.f (n + 1)).toFun (dE1 k n)
    rw [← disk_d0, ← g.comm, ← h.comm, H]

def sX (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier) (m : Int) : (X.obj m).Carrier :=
  if h : m = n + 1 then reidx X.obj h.symm x else 0

theorem sX_n (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier) :
    sX X n x (n + 1) = x := by
  rw [sX, dif_pos rfl]; rfl

def sLin (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier) (m : Int) :
    KLinMap ((sphereComplex k n).obj m) (X.obj m) :=
  optLin (X.obj m) (sX X n x m) _

theorem sLin_E (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier) :
    (sLin X n x (n + 1)).toFun (sE k n) = x := by
  show (optLin (X.obj (n + 1)) (sX X n x (n + 1)) _).toFun (oE k (sB n)) = x
  rw [optLin_oE, sX_n]

def sphereMap (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier)
    (hx : IsCocycle X (n + 1) x) : ChainMap (sphereComplex k n) X where
  f := fun m => sLin X n x m
  comm := fun m r => by
    apply sphereObj_ext (KLinMap.comp (X.d m) (sLin X n x m))
      (KLinMap.comp (sLin X n x (m + 1)) ((sphereComplex k n).d m)) ?_ r
    intro e; cases e
    show (X.d (n + 1)).toFun ((sLin X n x (n + 1)).toFun (sE k n)) =
      (sLin X n x (n + 1 + 1)).toFun (((sphereComplex k n).d (n + 1)).toFun (sE k n))
    rw [sLin_E, sphere_d, lmap_zero]
    exact hx

theorem sphereMap_E (X : CochainComplex k) (n : Int) (x : (X.obj (n + 1)).Carrier)
    (hx : IsCocycle X (n + 1) x) : ((sphereMap X n x hx).f (n + 1)).toFun (sE k n) = x :=
  sLin_E X n x

theorem sphere_ext {X : CochainComplex k} {n : Int} (g h : ChainMap (sphereComplex k n) X)
    (H : (g.f (n + 1)).toFun (sE k n) = (h.f (n + 1)).toFun (sE k n)) :
    ChainMap.Eqv g h := by
  intro m r
  apply sphereObj_ext (g.f m) (h.f m) ?_ r
  intro e; cases e; exact H

theorem zero_src {X : CochainComplex k} (g : ChainMap (zeroComplex k) X) (m : Int)
    (r : ((zeroComplex k).obj m).Carrier) : (g.f m).toFun r = 0 := by
  have : r = 0 := rfl
  rw [this, lmap_zero]

/-! lifting -/

def LiftP {X Y : CochainComplex k} (p : ChainMap X Y) (n : Int) : Prop :=
  ∀ (x : (X.obj (n + 1)).Carrier) (y : (Y.obj n).Carrier), IsCocycle X (n + 1) x →
    (Y.d n).toFun y = (p.f (n + 1)).toFun x →
    ∃ a, (X.d n).toFun a = x ∧ (p.f n).toFun a = y

theorem rlp_zero_iff {X Y : CochainComplex k} (p : ChainMap X Y) (n : Int) :
    HasRLPChain (zeroInclDisk k n) p ↔ ∀ y : (Y.obj n).Carrier, ∃ x, (p.f n).toFun x = y := by
  constructor
  · intro h y
    obtain ⟨l, -, hl2⟩ := h (ChainMap.zero _ _) (diskMap Y n y)
      (fun m r => (zero_src _ m r).trans (zero_src _ m r).symm)
    exact ⟨(l.f n).toFun (dE0 k n), (hl2 n _).trans (diskMap_E0 Y n y)⟩
  · intro h u v _
    obtain ⟨x, hx⟩ := h ((v.f n).toFun (dE0 k n))
    refine ⟨diskMap X n x, fun m r => (zero_src _ m r).trans (zero_src _ m r).symm, ?_⟩
    apply disk_ext
    show (p.f n).toFun (((diskMap X n x).f n).toFun (dE0 k n)) = _
    rw [diskMap_E0, hx]

theorem rlp_sphere_iff {X Y : CochainComplex k} (p : ChainMap X Y) (n : Int) :
    HasRLPChain (sphereInclDisk k n) p ↔ LiftP p n := by
  constructor
  · intro h x y hx hy
    obtain ⟨l, hl1, hl2⟩ := h (sphereMap X n x hx) (diskMap Y n y) (sphere_ext _ _ (by
      show (p.f (n + 1)).toFun (((sphereMap X n x hx).f (n + 1)).toFun (sE k n)) =
        ((diskMap Y n y).f (n + 1)).toFun (((sphereInclDisk k n).f (n + 1)).toFun (sE k n))
      rw [sphereMap_E, sphereIncl_E, diskMap_E1, hy]))
    refine ⟨(l.f n).toFun (dE0 k n), ?_, (hl2 n _).trans (diskMap_E0 Y n y)⟩
    rw [l.comm, disk_d0, ← sphereIncl_E]
    exact (hl1 (n + 1) _).trans (sphereMap_E X n x hx)
  · intro h u v hsq
    have hx : IsCocycle X (n + 1) ((u.f (n + 1)).toFun (sE k n)) := by
      show (X.d (n + 1)).toFun ((u.f (n + 1)).toFun (sE k n)) = 0
      rw [u.comm, sphere_d, lmap_zero]
    have hy : (Y.d n).toFun ((v.f n).toFun (dE0 k n)) =
        (p.f (n + 1)).toFun ((u.f (n + 1)).toFun (sE k n)) := by
      rw [v.comm, disk_d0, ← sphereIncl_E]
      exact (hsq (n + 1) _).symm
    obtain ⟨a, ha1, ha2⟩ := h _ _ hx hy
    refine ⟨diskMap X n a, sphere_ext _ _ ?_, disk_ext _ _ ?_⟩
    · show ((diskMap X n a).f (n + 1)).toFun (((sphereInclDisk k n).f (n + 1)).toFun (sE k n)) = _
      rw [sphereIncl_E, diskMap_E1, ha1]
    · show (p.f n).toFun (((diskMap X n a).f n).toFun (dE0 k n)) = _
      rw [diskMap_E0, ha2]

theorem lift_iff {X Y : CochainComplex k} (p : ChainMap X Y) :
    (∀ n, LiftP p n) ↔ IsDegSurj p ∧ IsQuasiIso p := by
  constructor
  · intro h
    have hs : IsDegSurj p := by
      intro n y
      obtain ⟨a1, ha1, hpa1⟩ := h (n + 1) 0 ((Y.d n).toFun y) (lmap_zero _)
        (by rw [Y.d_sq, lmap_zero]; rfl)
      obtain ⟨a, -, hpa⟩ := h n a1 y ha1 hpa1.symm
      exact ⟨a, hpa⟩
    refine ⟨hs, ?_, ?_⟩
    · intro n y hy
      obtain ⟨a, ha, hpa⟩ := h (n + 1) 0 y (lmap_zero _) (by rw [hy, lmap_zero]; rfl)
      refine ⟨a, ha, 0, ?_⟩
      show (p.f (n + 1)).toFun a + (Y.d n).toFun 0 = y
      rw [lmap_zero, add_zero, hpa]
    · rintro n x hx ⟨b, hb⟩
      obtain ⟨a, ha, -⟩ := h n x b hx hb
      exact ⟨a, ha⟩
  · rintro ⟨hs, hq1, hq2⟩ n
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro x y hx hy
    obtain ⟨a0, ha0⟩ := hq2 (m + 1) x hx ⟨y, hy⟩
    have hz : IsCocycle Y (m + 1) ((p.f (m + 1)).toFun a0 - y) := by
      show (Y.d (m + 1)).toFun ((p.f (m + 1)).toFun a0 - y) = 0
      rw [lmap_sub, p.comm, ha0, hy, sub_self]
    obtain ⟨w, hw, c, hc⟩ := hq1 m _ hz
    obtain ⟨c', hc'⟩ := hs m c
    have hw' : (X.d (m + 1)).toFun w = 0 := hw
    have hc2 : (p.f (m + 1)).toFun w + (Y.d m).toFun c = (p.f (m + 1)).toFun a0 - y := hc
    refine ⟨a0 - w - (X.d m).toFun c', ?_, ?_⟩
    · rw [lmap_sub, lmap_sub, ha0, X.d_sq, hw']
      show x - 0 - 0 = x
      abel
    · rw [lmap_sub, lmap_sub, ← p.comm, hc']
      have : (p.f (m + 1)).toFun a0 - (p.f (m + 1)).toFun w - (Y.d m).toFun c =
        (p.f (m + 1)).toFun a0 - ((p.f (m + 1)).toFun w + (Y.d m).toFun c) := by abel
      rw [this, hc2]; abel


theorem cocyc {X Y : CochainComplex k} (f : ChainMap X Y) {n : Int} {x : (X.obj n).Carrier}
    (hx : IsCocycle X n x) : IsCocycle Y n ((f.f n).toFun x) := by
  show (Y.d n).toFun ((f.f n).toFun x) = (Y.obj (n + 1)).zero
  rw [f.comm, hx]; exact lmap_zero _

theorem qiso_comp {X Y Z : CochainComplex k} (f : ChainMap X Y) (g : ChainMap Y Z)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) : IsQuasiIso (ChainMap.comp g f) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  constructor
  · intro n z hz
    obtain ⟨y, hy, c, hc⟩ := hg1 n z hz
    obtain ⟨x, hx, b, hb⟩ := hf1 n y hy
    refine ⟨x, hx, c + (g.f n).toFun b, ?_⟩
    have hc' : (g.f (n + 1)).toFun y + (Z.d n).toFun c = z := hc
    have hb' : (f.f (n + 1)).toFun x + (Y.d n).toFun b = y := hb
    show (g.f (n + 1)).toFun ((f.f (n + 1)).toFun x) + (Z.d n).toFun (c + (g.f n).toFun b) = z
    rw [lmap_add, g.comm, ← hc', ← hb', lmap_add]; abel
  · rintro n x hx ⟨c, hc⟩
    obtain ⟨a, ha⟩ := hg2 n _ (cocyc f hx) ⟨c, hc⟩
    exact hf2 n x hx ⟨a, ha⟩

theorem qiso_left {X Y Z : CochainComplex k} (f : ChainMap X Y) (g : ChainMap Y Z)
    (hf : IsQuasiIso f) (hgf : IsQuasiIso (ChainMap.comp g f)) : IsQuasiIso g := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨h1, h2⟩ := hgf
  constructor
  · intro n z hz
    obtain ⟨x, hx, c, hc⟩ := h1 n z hz
    exact ⟨(f.f (n + 1)).toFun x, cocyc f hx, c, hc⟩
  · rintro n y hy ⟨c, hc⟩
    obtain ⟨x, hx, b, hb⟩ := hf1 n y hy
    have hb' : (f.f (n + 1)).toFun x + (Y.d n).toFun b = y := hb
    have hex : ∃ c', (Z.d n).toFun c' = (g.f (n + 1)).toFun ((f.f (n + 1)).toFun x) :=
      ⟨c - (g.f n).toFun b, by
        rw [lmap_sub, hc, g.comm, ← lmap_sub, ← hb']; congr 1; abel⟩
    obtain ⟨a, ha⟩ := h2 n x hx hex
    refine ⟨(f.f n).toFun a + b, ?_⟩
    rw [lmap_add, f.comm, ha, hb']

theorem qiso_right {X Y Z : CochainComplex k} (f : ChainMap X Y) (g : ChainMap Y Z)
    (hg : IsQuasiIso g) (hgf : IsQuasiIso (ChainMap.comp g f)) : IsQuasiIso f := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨h1, h2⟩ := hgf
  constructor
  · intro n y hy
    obtain ⟨x, hx, c, hc⟩ := h1 n _ (cocyc g hy)
    have hc' : (g.f (n + 1)).toFun ((f.f (n + 1)).toFun x) + (Z.d n).toFun c =
      (g.f (n + 1)).toFun y := hc
    have hcoc : IsCocycle Y (n + 1) (y - (f.f (n + 1)).toFun x) := by
      show (Y.d (n + 1)).toFun (y - (f.f (n + 1)).toFun x) = 0
      have hy' : (Y.d (n + 1)).toFun y = 0 := hy
      have hx' : (X.d (n + 1)).toFun x = 0 := hx
      rw [lmap_sub, f.comm, hy', hx', lmap_zero, sub_zero]
    obtain ⟨b, hb⟩ := hg2 n _ hcoc ⟨c, by rw [lmap_sub, ← hc']; abel⟩
    refine ⟨x, hx, b, ?_⟩
    show (f.f (n + 1)).toFun x + (Y.d n).toFun b = y
    rw [hb]; abel
  · rintro n x hx ⟨b, hb⟩
    exact h2 n x hx ⟨(g.f n).toFun b, by rw [g.comm, hb]; rfl⟩

theorem retract_prop {X Y X' Y' : CochainComplex k} (f : ChainMap X Y) (g : ChainMap X' Y')
    (H : IsChainRetract f g) : (IsDegSurj g → IsDegSurj f) ∧ (IsQuasiIso g → IsQuasiIso f) := by
  obtain ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ := H
  have h1' : ∀ n x, (r₁.f n).toFun ((i₁.f n).toFun x) = x := h1
  have h2' : ∀ n y, (r₂.f n).toFun ((i₂.f n).toFun y) = y := h2
  have h3' : ∀ n x, (g.f n).toFun ((i₁.f n).toFun x) = (i₂.f n).toFun ((f.f n).toFun x) := h3
  have h4' : ∀ n x, (f.f n).toFun ((r₁.f n).toFun x) = (r₂.f n).toFun ((g.f n).toFun x) := h4
  refine ⟨fun hg n y => ?_, fun hg => ?_⟩
  · obtain ⟨x', hx'⟩ := hg n ((i₂.f n).toFun y)
    exact ⟨(r₁.f n).toFun x', by rw [h4', hx', h2']⟩
  · obtain ⟨hg1, hg2⟩ := hg
    constructor
    · intro n y hy
      obtain ⟨x', hx', b', hb'⟩ := hg1 n ((i₂.f (n + 1)).toFun y) (cocyc i₂ hy)
      have hb'' : (g.f (n + 1)).toFun x' + (Y'.d n).toFun b' = (i₂.f (n + 1)).toFun y := hb'
      refine ⟨(r₁.f (n + 1)).toFun x', cocyc r₁ hx', (r₂.f n).toFun b', ?_⟩
      show (f.f (n + 1)).toFun ((r₁.f (n + 1)).toFun x') + (Y.d n).toFun ((r₂.f n).toFun b') = y
      rw [r₂.comm, h4', ← lmap_add, hb'', h2']
    · rintro n x hx ⟨b, hb⟩
      have hex : ∃ b', (Y'.d n).toFun b' = (g.f (n + 1)).toFun ((i₁.f (n + 1)).toFun x) :=
        ⟨(i₂.f n).toFun b, by rw [i₂.comm, hb, h3']⟩
      obtain ⟨a', ha'⟩ := hg2 n _ (cocyc i₁ hx) hex
      exact ⟨(r₁.f n).toFun a', by rw [r₁.comm, ha', h1']⟩

/-! signs -/

theorem sign_add (M : KMod k) (s : Int) (x y : M.Carrier) :
    signAct M s (x + y) = signAct M s x + signAct M s y := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · show -(x + y) = -x + -y; abel

theorem sign_zero (M : KMod k) (s : Int) : signAct M s 0 = 0 := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · show -(0 : M.Carrier) = 0; abel

theorem sign_neg (M : KMod k) (s : Int) (x : M.Carrier) : signAct M s (-x) = -signAct M s x := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · rfl

theorem sign_smul (M : KMod k) (s : Int) (r : k.Carrier) (x : M.Carrier) :
    signAct M s (M.smul r x) = M.smul r (signAct M s x) := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · exact (smul_neg' M r x).symm

theorem sign_sign (M : KMod k) (s : Int) (x : M.Carrier) : signAct M s (signAct M s x) = x := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · show -(-x) = x; abel

theorem sign_cancel (M : KMod k) (s t : Int) (h : s + 1 = t) (x : M.Carrier) :
    signAct M s x + signAct M t x = 0 := by
  simp only [signAct_eq]; split_ifs <;> first | omega | (show _ = (0 : M.Carrier); abel)

theorem sign_congr (M : KMod k) {s t : Int} (h : s = t) (x : M.Carrier) :
    signAct M s x = signAct M t x := by rw [h]

theorem lmap_sign {M N : KMod k} (f : KLinMap M N) (s : Int) (x : M.Carrier) :
    f.toFun (signAct M s x) = signAct N s (f.toFun x) := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · exact lmap_neg f x

/-! contraction of `H ⊗ D` -/

def diskHtpy (H : CochainComplex k) (n : Int) (m : Int) :
    KLinMap ((tensorDiskComplex H n).obj (m + 1)) ((tensorDiskComplex H n).obj m) where
  toFun := fun p => (reidx H.obj (by omega : m + 1 - (n + 1) = m - n)
    (signAct (H.obj (m + 1 - (n + 1))) (m - n) p.2), 0)
  map_add := fun p q => by
    refine Prod.ext ?_ (add_zero (0 : (H.obj (m - (n + 1))).Carrier)).symm
    show reidx H.obj _ (signAct _ _ (p.2 + q.2)) = reidx H.obj _ (signAct _ _ p.2) + reidx H.obj _ (signAct _ _ q.2)
    rw [sign_add, reidx_add]
  map_smul := fun r p => by
    refine Prod.ext ?_ (smul_zero' _ r).symm
    show reidx H.obj _ (signAct _ _ ((H.obj _).smul r p.2)) = (H.obj _).smul r (reidx H.obj _ (signAct _ _ p.2))
    rw [sign_smul, reidx_smul]

theorem diskContr (H : CochainComplex k) (n : Int) : IsContractible (tensorDiskComplex H n) := by
  refine ⟨⟨diskHtpy H n, fun m x => ?_⟩⟩
  refine Prod.ext ?_ ?_
  · show x.1 + -(0 : (H.obj (m + 1 - n)).Carrier) = _ + _
    simp only [tensorDiskComplex, diskHtpy, KMod.prod, addE, d_reidx, reidx_trans, lmap_sign,
      sign_add, reidx_add, sign_reidx, sign_sign, reidx_self]
    rw [← add_assoc, ← reidx_add, sign_cancel _ _ _ (by omega), reidx_zero]
    abel
  · show x.2 + -(0 : (H.obj (m + 1 - (n + 1))).Carrier) = _ + _
    simp only [tensorDiskComplex, diskHtpy, KMod.prod, addE, d_reidx, reidx_trans, lmap_sign,
      sign_add, reidx_add, sign_reidx, sign_sign, reidx_self, lmap_zero, reidx_zero]
    abel

theorem eq_zero_of_eq_add {G : Type} [AddCommGroup G] {a : G} (h : a = a + a) : a = 0 := by
  calc a = a + a - a := by abel
    _ = a - a := by rw [← h]
    _ = 0 := sub_self a

theorem sign_even (M : KMod k) {s : Int} (h : s % 2 = 0) (x : M.Carrier) : signAct M s x = x := by
  rw [signAct_eq, if_pos h]

theorem prod_add_fst (A B : KMod k) (u v : (KMod.prod A B).Carrier) : (u + v).1 = u.1 + v.1 := rfl
theorem prod_add_snd (A B : KMod k) (u v : (KMod.prod A B).Carrier) : (u + v).2 = u.2 + v.2 := rfl

section DG
variable {C : DgCat k}

theorem act_reidx_left (M : DgMod C) {a b : C.Ob} {p p' : Int} (e : p = p') (q : Int)
    (f : ((C.hom a b).obj p).Carrier) (x : ((M.eval a).obj q).Carrier) :
    M.act p' q (reidx (C.hom a b).obj e f) x =
      reidx (M.eval b).obj (congrArg (· + q) e) (M.act p q f x) := by subst e; rfl

theorem act_reidx_right (M : DgMod C) {a b : C.Ob} (p : Int) {q q' : Int} (e : q = q')
    (f : ((C.hom a b).obj p).Carrier) (x : ((M.eval a).obj q).Carrier) :
    M.act p q' f (reidx (M.eval a).obj e x) =
      reidx (M.eval b).obj (congrArg (p + ·) e) (M.act p q f x) := by subst e; rfl

theorem comp_reidx_right {a b c : C.Ob} (p : Int) {q q' : Int} (e : q = q')
    (f : ((C.hom b c).obj p).Carrier) (g : ((C.hom a b).obj q).Carrier) :
    C.comp p q' f (reidx (C.hom a b).obj e g) =
      reidx (C.hom a c).obj (congrArg (p + ·) e) (C.comp p q f g) := by subst e; rfl

theorem act_addL (M : DgMod C) {a b : C.Ob} (p q : Int) (f₁ f₂ : ((C.hom a b).obj p).Carrier)
    (x : ((M.eval a).obj q).Carrier) : M.act p q (f₁ + f₂) x = M.act p q f₁ x + M.act p q f₂ x :=
  M.act_add_left p q f₁ f₂ x

theorem act_addR (M : DgMod C) {a b : C.Ob} (p q : Int) (f : ((C.hom a b).obj p).Carrier)
    (x₁ x₂ : ((M.eval a).obj q).Carrier) : M.act p q f (x₁ + x₂) = M.act p q f x₁ + M.act p q f x₂ :=
  M.act_add_right p q f x₁ x₂

theorem act_zero_right (M : DgMod C) {a b : C.Ob} (p q : Int) (f : ((C.hom a b).obj p).Carrier) :
    M.act (a := a) p q f 0 = 0 := by
  have h : M.act (a := a) p q f (0 + 0) = M.act p q f 0 + M.act p q f 0 := act_addR M p q f 0 0
  rw [add_zero] at h
  exact eq_zero_of_eq_add h

theorem act_zero_left (M : DgMod C) {a b : C.Ob} (p q : Int) (x : ((M.eval a).obj q).Carrier) :
    M.act (b := b) p q 0 x = 0 := by
  have h : M.act (b := b) p q (0 + 0) x = M.act p q 0 x + M.act p q 0 x := act_addL M p q 0 0 x
  rw [add_zero] at h
  exact eq_zero_of_eq_add h

theorem act_neg_left (M : DgMod C) {a b : C.Ob} (p q : Int) (f : ((C.hom a b).obj p).Carrier)
    (x : ((M.eval a).obj q).Carrier) : M.act p q (-f) x = -M.act p q f x := by
  have h : M.act p q (-f) x + M.act p q f x = 0 := by
    rw [← act_addL, neg_add_cancel, act_zero_left]
  exact eq_neg_of_add_eq_zero_left h

theorem act_sign_left (M : DgMod C) {a b : C.Ob} (p q s : Int) (f : ((C.hom a b).obj p).Carrier)
    (x : ((M.eval a).obj q).Carrier) :
    M.act p q (signAct _ s f) x = signAct _ s (M.act p q f x) := by
  simp only [signAct_eq]; split_ifs
  · rfl
  · exact act_neg_left M p q f x

theorem comp_zero_right {a b c : C.Ob} (p q : Int) (f : ((C.hom b c).obj p).Carrier) :
    C.comp (a := a) p q f 0 = 0 := by
  have h : C.comp (a := a) p q f (0 + 0) = C.comp p q f 0 + C.comp p q f 0 :=
    C.comp_add_right p q f 0 0
  rw [add_zero] at h
  exact eq_zero_of_eq_add h

theorem ts_reidx (H : CochainComplex k) (n : Int) {u v : Int} (e : u = v)
    (z : (H.obj (u - (n + 1))).Carrier) :
    reidx (tensorSphereComplex H n).obj e z = reidx H.obj (congrArg (· - (n + 1)) e) z := by
  subst e; rfl

theorem td_reidx (H : CochainComplex k) (n : Int) {u v : Int} (e : u = v)
    (z : ((tensorDiskComplex H n).obj u).Carrier) :
    reidx (tensorDiskComplex H n).obj e z =
      (reidx H.obj (congrArg (· - n) e) z.1, reidx H.obj (congrArg (· - (n + 1)) e) z.2) := by
  subst e; rfl

def idE (C : DgCat k) (a : C.Ob) (n : Int) : (((freeSphereDgMod C a n).eval a).obj (n + 1)).Carrier :=
  reidx (C.hom a a).obj (by omega : (0 : Int) = n + 1 - (n + 1)) (C.idMor a)

def idD (C : DgCat k) (a : C.Ob) (n : Int) : (((freeDiskDgMod C a n).eval a).obj n).Carrier :=
  (reidx (C.hom a a).obj (by omega : (0 : Int) = n - n) (C.idMor a), 0)

def idD1 (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeDiskDgMod C a n).eval a).obj (n + 1)).Carrier :=
  (0, reidx (C.hom a a).obj (by omega : (0 : Int) = n + 1 - (n + 1)) (C.idMor a))

theorem dS_idE (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeSphereDgMod C a n).eval a).d (n + 1)).toFun (idE C a n) = 0 := by
  show reidx (C.hom a a).obj _ (((C.hom a a).d (n + 1 - (n + 1))).toFun
    (reidx (C.hom a a).obj _ (C.idMor a))) = 0
  rw [d_reidx, C.id_closed, reidx_trans]
  exact reidx_zero _ _

theorem dD_idD (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeDiskDgMod C a n).eval a).d n).toFun (idD C a n) = idD1 C a n := by
  refine Prod.ext ?_ ?_
  · show reidx (C.hom a a).obj _ (((C.hom a a).d (n - n)).toFun
      (reidx (C.hom a a).obj _ (C.idMor a))) = 0
    rw [d_reidx, C.id_closed, reidx_trans]
    exact reidx_zero _ _
  · show reidx (C.hom a a).obj _ (((C.hom a a).d (n - (n + 1))).toFun 0) +
      reidx (C.hom a a).obj _ (signAct _ (n - n) (reidx (C.hom a a).obj _ (C.idMor a))) =
      reidx (C.hom a a).obj _ (C.idMor a)
    rw [lmap_zero, reidx_zero, zero_add, sign_even _ (by omega), reidx_trans]

theorem incl_idE (C : DgCat k) (a : C.Ob) (n : Int) :
    (((freeSphereInclDisk C a n).atObj a).f (n + 1)).toFun (idE C a n) = idD1 C a n := rfl

/-! maps out of free modules -/

def sLinM (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj (n + 1)).Carrier) (b : C.Ob)
    (m : Int) : KLinMap ((C.hom a b).obj (m - (n + 1))) ((M.eval b).obj m) where
  toFun := fun y => reidx (M.eval b).obj (by omega : m - (n + 1) + (n + 1) = m)
    (M.act (m - (n + 1)) (n + 1) y x0)
  map_add := fun y₁ y₂ => by
    rw [M.act_add_left]; exact reidx_add _ _ _ _
  map_smul := fun r y => by
    rw [M.act_smul_left]; exact reidx_smul _ _ _ _

def sFrom (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj (n + 1)).Carrier)
    (hx0 : IsCocycle (M.eval a) (n + 1) x0) : DgModMor (freeSphereDgMod C a n) M where
  atObj := fun b =>
    { f := fun m => sLinM M a n x0 b m
      comm := fun m => by
        have hx0' : ((M.eval a).d (n + 1)).toFun x0 = 0 := hx0
        show ∀ y : ((C.hom a b).obj (m - (n + 1))).Carrier,
          ((M.eval b).d m).toFun (reidx (M.eval b).obj _ (M.act (m - (n + 1)) (n + 1) y x0)) =
          reidx (M.eval b).obj _ (M.act (m + 1 - (n + 1)) (n + 1)
            (reidx (C.hom a b).obj _ (((C.hom a b).d (m - (n + 1))).toFun y)) x0)
        intro y
        rw [d_reidx, M.act_leibniz, hx0', act_zero_right, sign_zero, reidx_zero, addE, add_zero,
          act_reidx_left]
        simp only [reidx_trans] }
  map_act := fun {b c} p q => by
    show ∀ (f : ((C.hom b c).obj p).Carrier) (y : ((C.hom a b).obj (q - (n + 1))).Carrier),
      reidx (M.eval c).obj _ (M.act (p + q - (n + 1)) (n + 1)
        (reidx (C.hom a c).obj _ (C.comp p (q - (n + 1)) f y)) x0) =
      M.act p q f (reidx (M.eval b).obj _ (M.act (q - (n + 1)) (n + 1) y x0))
    intro f y
    rw [act_reidx_left, M.comp_act, act_reidx_right]
    simp only [reidx_trans]

theorem sFrom_E (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj (n + 1)).Carrier)
    (hx0 : IsCocycle (M.eval a) (n + 1) x0) :
    (((sFrom M a n x0 hx0).atObj a).f (n + 1)).toFun (idE C a n) = x0 := by
  show reidx (M.eval a).obj _ (M.act (n + 1 - (n + 1)) (n + 1)
    (reidx (C.hom a a).obj _ (C.idMor a)) x0) = x0
  rw [act_reidx_left, M.id_act]
  simp only [reidx_trans, reidx_self]

theorem sFrom_congr (M : DgMod C) (a : C.Ob) (n : Int) {x0 x0' : ((M.eval a).obj (n + 1)).Carrier}
    (h : x0 = x0') (hx : IsCocycle (M.eval a) (n + 1) x0) (hx' : IsCocycle (M.eval a) (n + 1) x0') :
    DgModMor.Eqv (sFrom M a n x0 hx) (sFrom M a n x0' hx') := by
  subst h; intro b m y; rfl

theorem s_cocycle {M : DgMod C} {a : C.Ob} {n : Int} (φ : DgModMor (freeSphereDgMod C a n) M) :
    IsCocycle (M.eval a) (n + 1) (((φ.atObj a).f (n + 1)).toFun (idE C a n)) := by
  show ((M.eval a).d (n + 1)).toFun _ = (0 : ((M.eval a).obj (n + 1 + 1)).Carrier)
  rw [(φ.atObj a).comm, dS_idE]; exact lmap_zero _

theorem s_ext {M : DgMod C} {a : C.Ob} {n : Int} (φ : DgModMor (freeSphereDgMod C a n) M) :
    DgModMor.Eqv φ (sFrom M a n _ (s_cocycle φ)) := by
  intro b m
  show ∀ y : ((C.hom a b).obj (m - (n + 1))).Carrier, ((φ.atObj b).f m).toFun y = reidx (M.eval b).obj _
    (M.act (m - (n + 1)) (n + 1) y (((φ.atObj a).f (n + 1)).toFun (idE C a n)))
  intro y
  rw [← φ.map_act]
  have hw : (freeSphereDgMod C a n).act (m - (n + 1)) (n + 1) y (idE C a n) =
      reidx ((freeSphereDgMod C a n).eval b).obj (by omega : m = m - (n + 1) + (n + 1)) y := by
    show reidx (C.hom a b).obj _ (C.comp (m - (n + 1)) (n + 1 - (n + 1)) y
      (reidx (C.hom a a).obj _ (C.idMor a))) = reidx (tensorSphereComplex (C.hom a b) n).obj _ y
    rw [comp_reidx_right, C.comp_id, ts_reidx]
    simp only [reidx_trans]
  rw [hw]
  erw [cm_reidx]
  simp only [reidx_trans, reidx_self]

def dLinM (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj n).Carrier) (b : C.Ob)
    (m : Int) : KLinMap (KMod.prod ((C.hom a b).obj (m - n)) ((C.hom a b).obj (m - (n + 1))))
      ((M.eval b).obj m) where
  toFun := fun yz => reidx (M.eval b).obj (by omega : m - n + n = m) (M.act (m - n) n yz.1 x0) +
    reidx (M.eval b).obj (by omega : m - (n + 1) + (n + 1) = m)
      (M.act (m - (n + 1)) (n + 1) yz.2 (((M.eval a).d n).toFun x0))
  map_add := fun u v => by
    show reidx _ _ (M.act _ _ (u.1 + v.1) x0) + reidx _ _ (M.act _ _ (u.2 + v.2) _) =
      (reidx _ _ (M.act _ _ u.1 x0) + reidx _ _ (M.act _ _ u.2 _)) +
      (reidx _ _ (M.act _ _ v.1 x0) + reidx _ _ (M.act _ _ v.2 _))
    rw [act_addL, act_addL, reidx_add, reidx_add]; abel
  map_smul := fun r u => by
    show reidx _ _ (M.act _ _ (((C.hom a b).obj (m - n)).smul r u.1) x0) +
      reidx _ _ (M.act _ _ (((C.hom a b).obj (m - (n + 1))).smul r u.2) _) =
      ((M.eval b).obj m).smul r (reidx _ _ (M.act _ _ u.1 x0) + reidx _ _ (M.act _ _ u.2 _))
    rw [M.act_smul_left, M.act_smul_left, reidx_smul, reidx_smul]
    exact (((M.eval b).obj m).smul_add r _ _).symm

def dFrom (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj n).Carrier) :
    DgModMor (freeDiskDgMod C a n) M where
  atObj := fun b =>
    { f := fun m => dLinM M a n x0 b m
      comm := fun m => by
        show ∀ yz : ((C.hom a b).obj (m - n)).Carrier × ((C.hom a b).obj (m - (n + 1))).Carrier,
          ((M.eval b).d m).toFun (reidx (M.eval b).obj _ (M.act (m - n) n yz.1 x0) +
            reidx (M.eval b).obj _ (M.act (m - (n + 1)) (n + 1) yz.2 (((M.eval a).d n).toFun x0))) =
          reidx (M.eval b).obj _ (M.act (m + 1 - n) n
            (reidx (C.hom a b).obj _ (((C.hom a b).d (m - n)).toFun yz.1)) x0) +
          reidx (M.eval b).obj _ (M.act (m + 1 - (n + 1)) (n + 1)
            (reidx (C.hom a b).obj _ (((C.hom a b).d (m - (n + 1))).toFun yz.2) +
              reidx (C.hom a b).obj _ (signAct ((C.hom a b).obj (m - n)) (m - n) yz.1))
            (((M.eval a).d n).toFun x0))
        intro yz
        have hdd : ((M.eval a).d (n + 1)).toFun (((M.eval a).d n).toFun x0) = 0 := (M.eval a).d_sq n x0
        rw [lmap_add, d_reidx, d_reidx, M.act_leibniz, M.act_leibniz, hdd, act_zero_right,
          sign_zero, reidx_zero, addE, addE, add_zero, act_addL, act_reidx_left, act_reidx_left,
          act_reidx_left, act_sign_left]
        simp only [reidx_add, reidx_trans, reidx_sign]
        abel }
  map_act := fun {b c} p q => by
    show ∀ (f : ((C.hom b c).obj p).Carrier)
        (yz : ((C.hom a b).obj (q - n)).Carrier × ((C.hom a b).obj (q - (n + 1))).Carrier),
      reidx (M.eval c).obj _ (M.act (p + q - n) n
        (reidx (C.hom a c).obj _ (C.comp p (q - n) f yz.1)) x0) +
      reidx (M.eval c).obj _ (M.act (p + q - (n + 1)) (n + 1)
        (reidx (C.hom a c).obj _ (C.comp p (q - (n + 1)) f yz.2)) (((M.eval a).d n).toFun x0)) =
      M.act p q f (reidx (M.eval b).obj _ (M.act (q - n) n yz.1 x0) +
        reidx (M.eval b).obj _ (M.act (q - (n + 1)) (n + 1) yz.2 (((M.eval a).d n).toFun x0)))
    intro f yz
    rw [act_reidx_left, act_reidx_left, M.comp_act, M.comp_act, act_addR, act_reidx_right,
      act_reidx_right]
    simp only [reidx_trans]

theorem dFrom_E (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj n).Carrier) :
    (((dFrom M a n x0).atObj a).f n).toFun (idD C a n) = x0 := by
  show reidx (M.eval a).obj _ (M.act (n - n) n (reidx (C.hom a a).obj _ (C.idMor a)) x0) +
    reidx (M.eval a).obj _ (M.act (n - (n + 1)) (n + 1) 0 (((M.eval a).d n).toFun x0)) = x0
  rw [act_reidx_left, M.id_act, act_zero_left, reidx_zero, add_zero]
  simp only [reidx_trans, reidx_self]

theorem dFrom_E1 (M : DgMod C) (a : C.Ob) (n : Int) (x0 : ((M.eval a).obj n).Carrier) :
    (((dFrom M a n x0).atObj a).f (n + 1)).toFun (idD1 C a n) = ((M.eval a).d n).toFun x0 := by
  show reidx (M.eval a).obj _ (M.act (n + 1 - n) n 0 x0) +
    reidx (M.eval a).obj _ (M.act (n + 1 - (n + 1)) (n + 1)
      (reidx (C.hom a a).obj _ (C.idMor a)) (((M.eval a).d n).toFun x0)) = _
  rw [act_reidx_left, M.id_act, act_zero_left, reidx_zero, zero_add]
  simp only [reidx_trans, reidx_self]

theorem dFrom_congr (M : DgMod C) (a : C.Ob) (n : Int) {x0 x0' : ((M.eval a).obj n).Carrier}
    (h : x0 = x0') : DgModMor.Eqv (dFrom M a n x0) (dFrom M a n x0') := by
  subst h; intro b m y; rfl

theorem d_ext {M : DgMod C} {a : C.Ob} {n : Int} (ψ : DgModMor (freeDiskDgMod C a n) M) :
    DgModMor.Eqv ψ (dFrom M a n (((ψ.atObj a).f n).toFun (idD C a n))) := by
  intro b m yz
  have hyz : yz = reidx ((freeDiskDgMod C a n).eval b).obj (by omega : m - n + n = m)
        ((freeDiskDgMod C a n).act (m - n) n yz.1 (idD C a n)) +
      reidx ((freeDiskDgMod C a n).eval b).obj (by omega : m - (n + 1) + (n + 1) = m)
        ((freeDiskDgMod C a n).act (m - (n + 1)) (n + 1) yz.2 (idD1 C a n)) := by
    show yz = reidx (tensorDiskComplex (C.hom a b) n).obj _ _ +
      reidx (tensorDiskComplex (C.hom a b) n).obj _ _
    erw [td_reidx, td_reidx]
    refine Prod.ext ?_ ?_
    · show yz.1 = reidx (C.hom a b).obj _ (reidx (C.hom a b).obj _ (C.comp (m - n) (n - n) yz.1
          (reidx (C.hom a a).obj _ (C.idMor a)))) +
        reidx (C.hom a b).obj _ (reidx (C.hom a b).obj _ (C.comp (m - (n + 1)) (n + 1 - n) yz.2 0))
      rw [comp_reidx_right, C.comp_id, comp_zero_right, reidx_zero, reidx_zero, add_zero]
      simp only [reidx_trans, reidx_self]
    · show yz.2 = reidx (C.hom a b).obj _ (reidx (C.hom a b).obj _ (C.comp (m - n) (n - (n + 1)) yz.1 0)) +
        reidx (C.hom a b).obj _ (reidx (C.hom a b).obj _ (C.comp (m - (n + 1)) (n + 1 - (n + 1)) yz.2
          (reidx (C.hom a a).obj _ (C.idMor a))))
      rw [comp_reidx_right, C.comp_id, comp_zero_right, reidx_zero, reidx_zero, zero_add]
      simp only [reidx_trans, reidx_self]
  conv_lhs => rw [hyz]
  rw [lmap_add, cm_reidx, cm_reidx, ψ.map_act, ψ.map_act, ← dD_idD]
  erw [← (ψ.atObj a).comm]
  rfl

theorem eqv_trans {M N : DgMod C} {φ ψ χ : DgModMor M N} (h1 : DgModMor.Eqv φ ψ)
    (h2 : DgModMor.Eqv ψ χ) : DgModMor.Eqv φ χ := fun a n x => (h1 a n x).trans (h2 a n x)

theorem eqv_symm {M N : DgMod C} {φ ψ : DgModMor M N} (h : DgModMor.Eqv φ ψ) :
    DgModMor.Eqv ψ φ := fun a n x => (h a n x).symm

theorem u_cocycle {X : CochainComplex k} {n : Int} (u : ChainMap (sphereComplex k n) X) :
    IsCocycle X (n + 1) ((u.f (n + 1)).toFun (sE k n)) := by
  show (X.d (n + 1)).toFun ((u.f (n + 1)).toFun (sE k n)) = (0 : (X.obj (n + 1 + 1)).Carrier)
  rw [u.comm, sphere_d, lmap_zero]

theorem adj_sphere (M : DgMod C) (a : C.Ob) (n : Int) :
    ∃ (toAdj : DgModMor (freeSphereDgMod C a n) M → ChainMap (sphereComplex k n) (M.eval a))
      (fromAdj : ChainMap (sphereComplex k n) (M.eval a) → DgModMor (freeSphereDgMod C a n) M),
      (∀ φ, DgModMor.Eqv (fromAdj (toAdj φ)) φ) ∧ (∀ u, ChainMap.Eqv (toAdj (fromAdj u)) u) := by
  refine ⟨fun φ => sphereMap (M.eval a) n _ (s_cocycle φ),
    fun u => sFrom M a n ((u.f (n + 1)).toFun (sE k n)) (u_cocycle u), ?_, ?_⟩
  · intro φ
    exact eqv_trans (sFrom_congr M a n (sphereMap_E _ _ _ _) _ _) (eqv_symm (s_ext φ))
  · intro u
    apply sphere_ext
    rw [sphereMap_E, sFrom_E]

theorem adj_disk (M : DgMod C) (a : C.Ob) (n : Int) :
    ∃ (toAdj : DgModMor (freeDiskDgMod C a n) M → ChainMap (diskComplex k n) (M.eval a))
      (fromAdj : ChainMap (diskComplex k n) (M.eval a) → DgModMor (freeDiskDgMod C a n) M),
      (∀ ψ, DgModMor.Eqv (fromAdj (toAdj ψ)) ψ) ∧ (∀ v, ChainMap.Eqv (toAdj (fromAdj v)) v) := by
  refine ⟨fun ψ => diskMap (M.eval a) n (((ψ.atObj a).f n).toFun (idD C a n)),
    fun v => dFrom M a n ((v.f n).toFun (dE0 k n)), ?_, ?_⟩
  · intro ψ
    exact eqv_trans (dFrom_congr M a n (diskMap_E0 _ _ _)) (eqv_symm (d_ext ψ))
  · intro v
    apply disk_ext
    rw [diskMap_E0, dFrom_E]

theorem zeroDg_src {M : DgMod C} (φ ψ : DgModMor (zeroDgMod C) M) : DgModMor.Eqv φ ψ :=
  fun b m r => (zero_src (φ.atObj b) m r).trans (zero_src (ψ.atObj b) m r).symm

theorem rlpDg_zero_iff {M N : DgMod C} (p : DgModMor M N) (a : C.Ob) (n : Int) :
    HasRLPDgMod (freeZeroInclDisk C a n) p ↔
      ∀ y : ((N.eval a).obj n).Carrier, ∃ x, ((p.atObj a).f n).toFun x = y := by
  constructor
  · intro h y
    obtain ⟨l, -, hl2⟩ := h (DgModMor.zero _ _) (dFrom N a n y) (zeroDg_src _ _)
    exact ⟨((l.atObj a).f n).toFun (idD C a n), (hl2 a n _).trans (dFrom_E N a n y)⟩
  · intro h u v _
    obtain ⟨x, hx⟩ := h (((v.atObj a).f n).toFun (idD C a n))
    refine ⟨dFrom M a n x, zeroDg_src _ _, ?_⟩
    refine eqv_trans (d_ext _) (eqv_trans (dFrom_congr N a n ?_) (eqv_symm (d_ext v)))
    show ((p.atObj a).f n).toFun ((((dFrom M a n x).atObj a).f n).toFun (idD C a n)) = _
    rw [dFrom_E, hx]

theorem rlpDg_sphere_iff {M N : DgMod C} (p : DgModMor M N) (a : C.Ob) (n : Int) :
    HasRLPDgMod (freeSphereInclDisk C a n) p ↔ LiftP (p.atObj a) n := by
  constructor
  · intro h x y hx hy
    obtain ⟨l, hl1, hl2⟩ := h (sFrom M a n x hx) (dFrom N a n y)
      (eqv_trans (s_ext _) (eqv_trans (sFrom_congr N a n (by
        show ((p.atObj a).f (n + 1)).toFun ((((sFrom M a n x hx).atObj a).f (n + 1)).toFun (idE C a n)) =
          (((dFrom N a n y).atObj a).f (n + 1)).toFun
            ((((freeSphereInclDisk C a n).atObj a).f (n + 1)).toFun (idE C a n))
        rw [sFrom_E, incl_idE, dFrom_E1, hy]) _ _) (eqv_symm (s_ext _))))
    refine ⟨((l.atObj a).f n).toFun (idD C a n), ?_, (hl2 a n _).trans (dFrom_E N a n y)⟩
    rw [(l.atObj a).comm, dD_idD, ← incl_idE]
    exact (hl1 a (n + 1) _).trans (sFrom_E M a n x hx)
  · intro h u v hsq
    have hy : ((N.eval a).d n).toFun (((v.atObj a).f n).toFun (idD C a n)) =
        ((p.atObj a).f (n + 1)).toFun (((u.atObj a).f (n + 1)).toFun (idE C a n)) := by
      rw [(v.atObj a).comm, dD_idD, ← incl_idE]
      exact (hsq a (n + 1) _).symm
    obtain ⟨a0, ha1, ha2⟩ := h _ _ (s_cocycle u) hy
    refine ⟨dFrom M a n a0, ?_, ?_⟩
    · refine eqv_trans (s_ext _) (eqv_trans (sFrom_congr M a n ?_ _ _) (eqv_symm (s_ext u)))
      show (((dFrom M a n a0).atObj a).f (n + 1)).toFun
        ((((freeSphereInclDisk C a n).atObj a).f (n + 1)).toFun (idE C a n)) = _
      rw [incl_idE, dFrom_E1, ha1]
    · refine eqv_trans (d_ext _) (eqv_trans (dFrom_congr N a n ?_) (eqv_symm (d_ext v)))
      show ((p.atObj a).f n).toFun ((((dFrom M a n a0).atObj a).f n).toFun (idD C a n)) = _
      rw [dFrom_E, ha2]

def projC (M N : DgMod C) (b : C.Ob) : ChainMap ((directSumDgMod M N).eval b) (M.eval b) where
  f := fun _ => ⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩
  comm := fun _ _ => rfl

def htpyC (M N : DgMod C) (b : C.Ob)
    (hT : ChainHomotopy (ChainMap.id (N.eval b)) (ChainMap.zero (N.eval b) (N.eval b))) (n : Int) :
    KLinMap (((directSumDgMod M N).eval b).obj (n + 1)) (((directSumDgMod M N).eval b).obj n) where
  toFun := fun p => (0, -((hT.h n).toFun p.2))
  map_add := fun p q => Prod.ext (add_zero (0 : ((M.eval b).obj n).Carrier)).symm (by
    show -((hT.h n).toFun (p.2 + q.2)) = -((hT.h n).toFun p.2) + -((hT.h n).toFun q.2)
    rw [lmap_add]; abel)
  map_smul := fun r p => Prod.ext (smul_zero' _ r).symm (by
    show -((hT.h n).toFun (((N.eval b).obj (n + 1)).smul r p.2)) =
      ((N.eval b).obj n).smul r (-((hT.h n).toFun p.2))
    rw [(hT.h n).map_smul, smul_neg'])

theorem inl_heq (M N : DgMod C) (b : C.Ob) (hN : IsContractible (N.eval b)) :
    IsChainHomotopyEquiv ((inlDgMod M N).atObj b) := by
  obtain ⟨hT⟩ := hN
  refine ⟨projC M N b, ⟨⟨fun n => KLinMap.zero _ _, fun m x => ?_⟩⟩,
    ⟨⟨htpyC M N b hT, fun m x => ?_⟩⟩⟩
  · show x + -x = ((M.eval b).d m).toFun 0 + 0
    rw [lmap_zero]; abel
  · have hc : x.2 + -0 = ((N.eval b).d m).toFun ((hT.h m).toFun x.2) +
        (hT.h (m + 1)).toFun (((N.eval b).d (m + 1)).toFun x.2) := hT.homotopy_eq m x.2
    refine Prod.ext ?_ ?_
    · show x.1 + -x.1 = ((M.eval b).d m).toFun 0 + 0
      rw [lmap_zero]; abel
    · show (0 : ((N.eval b).obj (m + 1)).Carrier) + -x.2 =
        ((N.eval b).d m).toFun (-((hT.h m).toFun x.2)) +
          -((hT.h (m + 1)).toFun (((N.eval b).d (m + 1)).toFun x.2))
      rw [neg_zero, add_zero] at hc
      rw [lmap_neg]
      conv_lhs => rw [hc]
      abel

theorem inl_qiso (M N : DgMod C) (b : C.Ob) (hN : IsContractible (N.eval b)) :
    IsQuasiIso ((inlDgMod M N).atObj b) := by
  obtain ⟨hT⟩ := hN
  constructor
  · intro n yt hyt
    have hy : IsCocycle (M.eval b) (n + 1) yt.1 := congrArg Prod.fst hyt
    have ht : ((N.eval b).d (n + 1)).toFun yt.2 = 0 := congrArg Prod.snd hyt
    have hc : yt.2 + -0 = ((N.eval b).d n).toFun ((hT.h n).toFun yt.2) +
        (hT.h (n + 1)).toFun (((N.eval b).d (n + 1)).toFun yt.2) := hT.homotopy_eq n yt.2
    rw [ht, lmap_zero, add_zero, neg_zero, add_zero] at hc
    refine ⟨yt.1, hy, (0, (hT.h n).toFun yt.2), Prod.ext ?_ ?_⟩
    · show yt.1 + ((M.eval b).d n).toFun 0 = yt.1
      rw [lmap_zero, add_zero]
    · show (0 : ((N.eval b).obj (n + 1)).Carrier) + ((N.eval b).d n).toFun ((hT.h n).toFun yt.2) = yt.2
      rw [← hc, zero_add]
  · rintro n x hx ⟨bb, hb⟩
    exact ⟨bb.1, congrArg Prod.fst hb⟩

end DG

def sphIso (H : CochainComplex k) (n m : Int) :
    ChainMap (tensorSphereComplex (tensorSphereComplex H n) m) (tensorSphereComplex H (m + n + 1)) where
  f := fun j => ⟨fun x => reidx H.obj (by omega : j - (m + 1) - (n + 1) = j - (m + n + 1 + 1)) x,
    fun x y => reidx_add H.obj _ x y, fun r x => reidx_smul H.obj _ r x⟩
  comm := fun j => by
    show ∀ x : (H.obj (j - (m + 1) - (n + 1))).Carrier,
      reidx H.obj _ ((H.d (j - (m + n + 1 + 1))).toFun (reidx H.obj _ x)) =
      reidx H.obj _ (reidx (tensorSphereComplex H n).obj _
        (reidx H.obj _ ((H.d (j - (m + 1) - (n + 1))).toFun x)))
    intro x
    rw [d_reidx, ts_reidx]
    simp only [reidx_trans]

def sphIsoInv (H : CochainComplex k) (n m : Int) :
    ChainMap (tensorSphereComplex H (m + n + 1)) (tensorSphereComplex (tensorSphereComplex H n) m) where
  f := fun j => ⟨fun x => reidx H.obj (by omega : j - (m + n + 1 + 1) = j - (m + 1) - (n + 1)) x,
    fun x y => reidx_add H.obj _ x y, fun r x => reidx_smul H.obj _ r x⟩
  comm := fun j => by
    show ∀ x : (H.obj (j - (m + n + 1 + 1))).Carrier,
      reidx (tensorSphereComplex H n).obj _ (reidx H.obj _
        ((H.d (j - (m + 1) - (n + 1))).toFun (reidx H.obj _ x))) =
      reidx H.obj _ (reidx H.obj _ ((H.d (j - (m + n + 1 + 1))).toFun x))
    intro x
    rw [d_reidx, ts_reidx]
    simp only [reidx_trans]
    rfl

theorem dual_not_qiso (n : Int) :
    ¬ IsDgQuasiIso (freeSphereInclDisk (dgaToDgCat dualNumDga) PUnit.unit n) := by
  intro h
  have hq := (h PUnit.unit).2 n (idE (dgaToDgCat dualNumDga) PUnit.unit n)
    (dS_idE (dgaToDgCat dualNumDga) PUnit.unit n)
  have hb : ∃ b : (((freeDiskDgMod (dgaToDgCat dualNumDga) PUnit.unit n).eval PUnit.unit).obj n).Carrier,
      (((freeDiskDgMod (dgaToDgCat dualNumDga) PUnit.unit n).eval PUnit.unit).d n).toFun b =
      (((freeSphereInclDisk (dgaToDgCat dualNumDga) PUnit.unit n).atObj PUnit.unit).f (n + 1)).toFun
        (idE (dgaToDgCat dualNumDga) PUnit.unit n) :=
    ⟨idD (dgaToDgCat dualNumDga) PUnit.unit n, (dD_idD (dgaToDgCat dualNumDga) PUnit.unit n).trans
      (incl_idE (dgaToDgCat dualNumDga) PUnit.unit n).symm⟩
  obtain ⟨a0, ha⟩ := hq hb
  have h1 : reidx dualNumDga.complex.obj (by omega : n - (n + 1) + 1 = n + 1 - (n + 1))
      (dualNumDga.complex.obj (n - (n + 1) + 1)).zero =
      reidx dualNumDga.complex.obj (by omega : (0 : Int) = n + 1 - (n + 1)) dualNumDga.one := ha
  have h2 := congrArg (reidx dualNumDga.complex.obj (by omega : n + 1 - (n + 1) = 0)) h1
  rw [reidx_trans, reidx_trans, zeroE, reidx_zero, reidx_self] at h2
  change (0 : Int) = 1 at h2
  exact absurd h2 (by decide)

end OMA.P_mo_481190

theorem OMA.solution : type_of% @OMA.S_mo_481190.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k X Y p
    exact forall_congr' fun n => OMA.P_mo_481190.rlp_zero_iff p n
  · intro k X Y p
    rw [← OMA.P_mo_481190.lift_iff]
    exact forall_congr' fun n => OMA.P_mo_481190.rlp_sphere_iff p n
  · intro k X Y Z f g
    exact ⟨OMA.P_mo_481190.qiso_comp f g, OMA.P_mo_481190.qiso_left f g,
      OMA.P_mo_481190.qiso_right f g⟩
  · intro k X Y X' Y' f g H
    exact OMA.P_mo_481190.retract_prop f g H
  · intro k C a n M
    exact ⟨OMA.P_mo_481190.adj_sphere M a n, OMA.P_mo_481190.adj_disk M a n⟩
  · intro k C M N p
    constructor
    · exact forall_congr' fun a => forall_congr' fun n => OMA.P_mo_481190.rlpDg_zero_iff p a n
    · have h : ∀ a, (∀ n, HasRLPDgMod (freeSphereInclDisk C a n) p) ↔
          IsDegSurj (p.atObj a) ∧ IsQuasiIso (p.atObj a) := fun a => by
        rw [← OMA.P_mo_481190.lift_iff]
        exact forall_congr' fun n => OMA.P_mo_481190.rlpDg_sphere_iff p a n
      exact (forall_congr' h).trans forall_and
  · intro k C a n M
    exact ⟨fun b => OMA.P_mo_481190.diskContr _ _,
      fun b => OMA.P_mo_481190.inl_heq M _ b (OMA.P_mo_481190.diskContr _ _),
      fun b => OMA.P_mo_481190.inl_qiso M _ b (OMA.P_mo_481190.diskContr _ _)⟩
  · intro k C L M N φ ψ
    exact ⟨fun h1 h2 a => OMA.P_mo_481190.qiso_comp _ _ (h1 a) (h2 a),
      fun h1 h2 a => OMA.P_mo_481190.qiso_left _ _ (h1 a) (h2 a),
      fun h1 h2 a => OMA.P_mo_481190.qiso_right _ _ (h1 a) (h2 a)⟩
  · intro k C M N M' N' φ ψ H
    obtain ⟨i₁, r₁, i₂, r₂, h1, h2, h3, h4⟩ := H
    have R : ∀ a, IsChainRetract (φ.atObj a) (ψ.atObj a) :=
      fun a => ⟨i₁.atObj a, r₁.atObj a, i₂.atObj a, r₂.atObj a, h1 a, h2 a, h3 a, h4 a⟩
    exact ⟨fun hψ a => (OMA.P_mo_481190.retract_prop _ _ (R a)).1 (hψ a),
      fun hψ a => (OMA.P_mo_481190.retract_prop _ _ (R a)).2 (hψ a)⟩
  · intro k C a b m n
    refine ⟨OMA.P_mo_481190.diskContr _ _, OMA.P_mo_481190.sphIso (C.hom a b) n m,
      OMA.P_mo_481190.sphIsoInv (C.hom a b) n m, ?_, ?_⟩
    · intro j x
      exact (OMA.P_mo_481190.reidx_trans (C.hom a b).obj _ _ x).trans rfl
    · intro j x
      exact (OMA.P_mo_481190.reidx_trans (C.hom a b).obj _ _ x).trans rfl
  · intro n C
    exact ⟨OMA.P_mo_481190.diskContr _ _, OMA.P_mo_481190.dual_not_qiso n⟩
