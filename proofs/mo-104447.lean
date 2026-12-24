import OMAStatements.S_mo_104447
import Mathlib
-- Credit: @pankajarm

namespace X104447

open OMA.S_mo_104447 (RMod RModHom ChainComplex koszulComplex koszulStep InIdealMul IdealGen
  LocalRing ringRMod prodRMod IsAcyclicPositive IsMinimalComplex IsRegularSeq koszulToRing
  baseComplex DGAlgebra IsMinimalDGA tateAdjoinOdd DivPowerCarrier divPowerMod tateDivPowerDiff
  divPowerEmbed intCommRing intPrincipalIdeal zeroRMod)

abbrev OR := OMA.S_mo_104447.CommRing

noncomputable instance crI (R : OR) : CommRing R.carrier :=
  @CommRing.ofMinimalAxioms R.carrier ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩ R.add_assoc
    R.zero_add R.add_left_neg R.mul_assoc R.mul_comm R.one_mul R.left_distrib

noncomputable instance agM {R : OR} (M : RMod R) : AddCommGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add M.add_left_neg with add_comm := M.add_comm }

noncomputable instance smM {R : OR} (M : RMod R) : SMul R.carrier M.carrier := ⟨M.smul⟩

noncomputable instance mdM {R : OR} (M : RMod R) : Module R.carrier M.carrier :=
  Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul

section
variable {R : OR}
@[simp] theorem radd (a b : R.carrier) : R.add a b = a + b := rfl
@[simp] theorem rmul (a b : R.carrier) : R.mul a b = a * b := rfl
@[simp] theorem rneg (a : R.carrier) : R.neg a = -a := rfl
@[simp] theorem rzero : R.zero = (0 : R.carrier) := rfl
@[simp] theorem rone : R.one = (1 : R.carrier) := rfl
@[simp] theorem madd (M : RMod R) (a b : M.carrier) : M.add a b = a + b := rfl
@[simp] theorem mneg (M : RMod R) (a : M.carrier) : M.neg a = -a := rfl
@[simp] theorem mzero (M : RMod R) : M.zero = (0 : M.carrier) := rfl
@[simp] theorem msmul (M : RMod R) (r : R.carrier) (a : M.carrier) : M.smul r a = r • a := rfl

def toLin {M N : RMod R} (φ : RModHom M N) : M.carrier →ₗ[R.carrier] N.carrier :=
  ⟨⟨φ.toFun, φ.map_add⟩, φ.map_smul⟩

@[simp] theorem hadd {M N : RMod R} (φ : RModHom M N) (a b : M.carrier) :
    φ.toFun (a + b) = φ.toFun a + φ.toFun b := φ.map_add a b
@[simp] theorem hsmul {M N : RMod R} (φ : RModHom M N) (r : R.carrier) (a : M.carrier) :
    φ.toFun (r • a) = r • φ.toFun a := φ.map_smul r a
@[simp] theorem hneg {M N : RMod R} (φ : RModHom M N) (a : M.carrier) :
    φ.toFun (-a) = -φ.toFun a := (toLin φ).map_neg a
@[simp] theorem hzero {M N : RMod R} (φ : RModHom M N) :
    φ.toFun 0 = 0 := (toLin φ).map_zero
@[simp] theorem hsub {M N : RMod R} (φ : RModHom M N) (a b : M.carrier) :
    φ.toFun (a - b) = φ.toFun a - φ.toFun b := (toLin φ).map_sub a b

@[simp] theorem padd (M N : RMod R) (a b : (prodRMod M N).carrier) :
    a + b = ((a.1 + b.1 : M.carrier), (a.2 + b.2 : N.carrier)) := rfl

end

section
variable {R : OR}

/-! ### InIdealMul closure -/

theorem iim_add {I : OMA.S_mo_104447.Ideal R} {M : RMod R} {a b : M.carrier} (ha : InIdealMul I M a)
    (hb : InIdealMul I M b) : InIdealMul I M (a + b) := by
  induction ha with
  | zero => convert hb using 1; simp
  | smul_add r hr m y _ ih =>
    convert InIdealMul.smul_add r hr m (y + b) ih using 1
    simp [add_assoc]

theorem iim_map {I : OMA.S_mo_104447.Ideal R} {M N : RMod R} (φ : M.carrier → N.carrier)
    (hφa : ∀ a b, φ (a + b) = φ a + φ b) (hφs : ∀ (r : R.carrier) a, φ (r • a) = r • φ a)
    {v : M.carrier} (hv : InIdealMul I M v) : InIdealMul I N (φ v) := by
  have h0 : φ 0 = 0 := by
    have := hφs 0 0
    rw [zero_smul, zero_smul] at this
    exact this
  induction hv with
  | zero => convert (InIdealMul.zero : InIdealMul I N N.zero) using 1; exact h0
  | smul_add r hr m y _ ih =>
    convert InIdealMul.smul_add r hr (φ m) (φ y) ih using 1
    simp only [madd, msmul]
    rw [hφa, hφs]

theorem iim_neg {I : OMA.S_mo_104447.Ideal R} {M : RMod R} {a : M.carrier} (ha : InIdealMul I M a) :
    InIdealMul I M (-a) :=
  iim_map (fun x => -x) (fun a b => neg_add a b) (fun r a => (smul_neg r a).symm) ha

theorem iim_smul {I : OMA.S_mo_104447.Ideal R} {M : RMod R} (s : R.carrier) {a : M.carrier}
    (ha : InIdealMul I M a) : InIdealMul I M (s • a) :=
  iim_map (fun x => s • x) (fun a b => smul_add s a b) (fun r a => smul_comm s r a) ha

theorem iim_of {I : OMA.S_mo_104447.Ideal R} {M : RMod R} {r : R.carrier} (hr : I.mem r) (a : M.carrier) :
    InIdealMul I M (r • a) := by
  convert InIdealMul.smul_add r hr a M.zero InIdealMul.zero using 1
  simp

theorem iim_pair {I : OMA.S_mo_104447.Ideal R} {M N : RMod R} {a : M.carrier} {b : N.carrier}
    (ha : InIdealMul I M a) (hb : InIdealMul I N b) :
    InIdealMul I (prodRMod M N) (((a, b) : M.carrier × N.carrier)) := by
  have h1 : InIdealMul I (prodRMod M N) (((a, 0) : M.carrier × N.carrier)) :=
    iim_map (N := prodRMod M N) (fun x => ((x, 0) : M.carrier × N.carrier))
      (fun a b => by
        show _ = ((a + b, (0 : N.carrier) + 0) : M.carrier × N.carrier)
        rw [add_zero])
      (fun r a => by
        show _ = ((r • a, r • (0 : N.carrier)) : M.carrier × N.carrier)
        rw [smul_zero]) ha
  have h2 : InIdealMul I (prodRMod M N) (((0, b) : M.carrier × N.carrier)) :=
    iim_map (N := prodRMod M N) (fun x => ((0, x) : M.carrier × N.carrier))
      (fun a b => by
        show _ = (((0 : M.carrier) + 0, a + b) : M.carrier × N.carrier)
        rw [add_zero])
      (fun r a => by
        show _ = ((r • (0 : M.carrier), r • a) : M.carrier × N.carrier)
        rw [smul_zero]) hb
  have e : (((a, b) : M.carrier × N.carrier) : (prodRMod M N).carrier) =
      (((a, 0) : M.carrier × N.carrier) : (prodRMod M N).carrier) +
      (((0, b) : M.carrier × N.carrier) : (prodRMod M N).carrier) := by
    show ((a, b) : M.carrier × N.carrier) = (((a + 0 : M.carrier), (0 + b : N.carrier)))
    rw [add_zero, zero_add]
  rw [e]; exact iim_add h1 h2

theorem mem_mul_left (I : OMA.S_mo_104447.Ideal R) (r a : R.carrier) (hr : I.mem r) :
    I.mem (R.mul r a) := by
  rw [R.mul_comm]; exact I.mul_mem a hr

theorem iim_cast {I : OMA.S_mo_104447.Ideal R} {M : RMod R} (h0 : M = ringRMod R)
    {v : M.carrier} (hv : InIdealMul I M v) : I.mem (Eq.mp (congrArg RMod.carrier h0) v) := by
  induction hv with
  | zero => subst h0; exact I.zero_mem
  | smul_add r hr m y _ ih =>
    subst h0
    exact I.add_mem (mem_mul_left I r m hr) ih

theorem iim_ring {I : OMA.S_mo_104447.Ideal R} {v : R.carrier}
    (hv : InIdealMul I (ringRMod R) v) : I.mem v := iim_cast rfl hv

/-! ### IdealGen -/

theorem ig_add {r : Nat} {f : Fin r → R.carrier} {a b : R.carrier} (ha : IdealGen f a)
    (hb : IdealGen f b) : IdealGen f (a + b) := by
  induction ha with
  | zero => convert hb using 1; simp
  | smul_add i c x _ ih =>
    convert IdealGen.smul_add i c (x + b) ih using 1
    simp [add_assoc]

theorem ig_gen {r : Nat} (f : Fin r → R.carrier) (i : Fin r) (c : R.carrier) :
    IdealGen f (c * f i) := by
  convert IdealGen.smul_add i c R.zero IdealGen.zero using 1
  simp

theorem ig_mul {r : Nat} {f : Fin r → R.carrier} {a : R.carrier} (s : R.carrier)
    (ha : IdealGen f a) : IdealGen f (s * a) := by
  induction ha with
  | zero => convert (IdealGen.zero : IdealGen f R.zero) using 1; simp
  | smul_add i c x _ ih =>
    convert ig_add (ig_gen f i (s * c)) ih using 1
    simp [mul_add, mul_assoc]

theorem ig_neg {r : Nat} {f : Fin r → R.carrier} {a : R.carrier}
    (ha : IdealGen f a) : IdealGen f (-a) := by
  convert ig_mul (-1) ha using 1; ring

abbrev tl {X : Type} {r : Nat} (f : Fin (r + 1) → X) : Fin r → X :=
  fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

theorem ig_lift {r : Nat} {f : Fin (r + 1) → R.carrier} {a : R.carrier}
    (ha : IdealGen (tl f) a) : IdealGen f a := by
  induction ha with
  | zero => exact IdealGen.zero
  | smul_add i c x _ ih => exact IdealGen.smul_add ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ c x ih

/-! ### koszulToRing -/

theorem kTR_add : ∀ {r : Nat} (f : Fin r → R.carrier) (a b : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (a + b) = koszulToRing f a + koszulToRing f b
  | 0, _, _, _ => rfl
  | _ + 1, f, a, b => kTR_add (tl f) a b

theorem kTR_smul : ∀ {r : Nat} (f : Fin r → R.carrier) (c : R.carrier)
    (a : ((koszulComplex f).deg 0).carrier),
    koszulToRing f (c • a) = c * koszulToRing f a
  | 0, _, _, _ => rfl
  | _ + 1, f, c, a => kTR_smul (tl f) c a

def kSec : ∀ {r : Nat} (f : Fin r → R.carrier), R.carrier → ((koszulComplex f).deg 0).carrier
  | 0, _, x => x
  | _ + 1, f, x => kSec (tl f) x

theorem kTR_kSec : ∀ {r : Nat} (f : Fin r → R.carrier) (c : R.carrier),
    koszulToRing f (kSec f c) = c
  | 0, _, _ => rfl
  | _ + 1, f, c => kTR_kSec (tl f) c

theorem kSec_kTR : ∀ {r : Nat} (f : Fin r → R.carrier) (a : ((koszulComplex f).deg 0).carrier),
    kSec f (koszulToRing f a) = a
  | 0, _, _ => rfl
  | _ + 1, f, a => kSec_kTR (tl f) a

theorem kTR_inj {r : Nat} (f : Fin r → R.carrier) {a b : ((koszulComplex f).deg 0).carrier}
    (h : koszulToRing f a = koszulToRing f b) : a = b := by
  rw [← kSec_kTR f a, ← kSec_kTR f b, h]

theorem kTR_zero {r : Nat} (f : Fin r → R.carrier) : koszulToRing f 0 = 0 := by
  have := kTR_smul f 0 0
  rw [zero_smul, zero_mul] at this
  exact this

theorem exists_e : ∀ {r : Nat} (f : Fin r → R.carrier) (i : Fin r),
    ∃ e : ((koszulComplex f).deg 1).carrier,
      koszulToRing f (((koszulComplex f).d 0).toFun e) = f i
  | 0, _, i => i.elim0
  | r + 1, f, i => by
    by_cases hi : i.val < r
    · obtain ⟨e', he'⟩ := exists_e (tl f) ⟨i.val, hi⟩
      refine ⟨((e', 0) : ((koszulComplex (tl f)).deg 1).carrier ×
        ((koszulComplex (tl f)).deg 0).carrier), ?_⟩
      show koszulToRing (tl f) (((koszulComplex (tl f)).d 0).toFun e' +
        f ⟨r, Nat.lt_succ_self r⟩ • (0 : ((koszulComplex (tl f)).deg 0).carrier)) = f i
      rw [smul_zero, add_zero, he']
    · have hi' : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := i.isLt; simp; omega)
      refine ⟨((0, kSec (tl f) 1) : ((koszulComplex (tl f)).deg 1).carrier ×
        ((koszulComplex (tl f)).deg 0).carrier), ?_⟩
      show koszulToRing (tl f) (((koszulComplex (tl f)).d 0).toFun 0 +
        f ⟨r, Nat.lt_succ_self r⟩ • kSec (tl f) 1) = f i
      rw [hzero, zero_add, kTR_smul, kTR_kSec, mul_one, hi']

theorem img_fwd : ∀ {r : Nat} (f : Fin r → R.carrier) (y : ((koszulComplex f).deg 1).carrier),
    IdealGen f (koszulToRing f (((koszulComplex f).d 0).toFun y))
  | 0, _, _ => IdealGen.zero
  | r + 1, f, y => by
    obtain ⟨y1, y2⟩ := (y : ((koszulComplex (tl f)).deg 1).carrier ×
        ((koszulComplex (tl f)).deg 0).carrier)
    show IdealGen f (koszulToRing (tl f) (((koszulComplex (tl f)).d 0).toFun y1 +
        f ⟨r, Nat.lt_succ_self r⟩ • y2))
    rw [kTR_add, kTR_smul]
    exact ig_add (ig_lift (img_fwd (tl f) y1)) (by rw [mul_comm]; exact ig_gen f _ _)

theorem img_bwd {r : Nat} (f : Fin r → R.carrier) {x : R.carrier} (hx : IdealGen f x) :
    ∃ y : ((koszulComplex f).deg 1).carrier,
      koszulToRing f (((koszulComplex f).d 0).toFun y) = x := by
  induction hx with
  | zero => exact ⟨0, by rw [hzero, kTR_zero]; rfl⟩
  | smul_add i c x _ ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨e, he⟩ := exists_e f i
    exact ⟨c • e + y, by rw [hadd, hsmul, kTR_add, kTR_smul, he, hy]; rfl⟩

/-! ### cone -/

theorem cone_acyc (C : ChainComplex R) (f : R.carrier) (hC : IsAcyclicPositive C)
    (hreg : ∀ u : (C.deg 0).carrier, (∃ y, (C.d 0).toFun y = f • u) →
      ∃ w, (C.d 0).toFun w = u) : IsAcyclicPositive (koszulStep C f) := by
  intro n x hx
  cases n with
  | zero =>
    obtain ⟨x1, x2⟩ := (x : (C.deg 1).carrier × (C.deg 0).carrier)
    change (C.d 0).toFun x1 + f • x2 = 0 at hx
    have hfx : f • x2 = -(C.d 0).toFun x1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
    obtain ⟨w, hw⟩ := hreg x2 ⟨-x1, by rw [hneg, hfx]⟩
    have h2 : (C.d 0).toFun (x1 + f • w) = 0 := by rw [hadd, hsmul, hw]; exact hx
    obtain ⟨v, hv⟩ := hC 0 (x1 + f • w) h2
    refine ⟨((v, -w) : (C.deg 2).carrier × (C.deg 1).carrier), ?_⟩
    show ((((C.d 1).toFun v + f • -w : (C.deg 1).carrier), -(C.d 0).toFun (-w)) :
      (C.deg 1).carrier × (C.deg 0).carrier) = (x1, x2)
    rw [hv, hneg, hw, neg_neg, smul_neg, add_neg_cancel_right]
  | succ k =>
    obtain ⟨x1, x2⟩ := (x : (C.deg (k + 2)).carrier × (C.deg (k + 1)).carrier)
    change ((((C.d (k + 1)).toFun x1 + f • x2 : (C.deg (k + 1)).carrier),
      -(C.d k).toFun x2) : (C.deg (k + 1)).carrier × (C.deg k).carrier) = (0, 0) at hx
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
    rw [neg_eq_zero] at hx2
    obtain ⟨w, hw⟩ := hC k x2 hx2
    have h2 : (C.d (k + 1)).toFun (x1 + f • w) = 0 := by rw [hadd, hsmul, hw]; exact hx1
    obtain ⟨v, hv⟩ := hC (k + 1) (x1 + f • w) h2
    refine ⟨((v, -w) : (C.deg (k + 3)).carrier × (C.deg (k + 2)).carrier), ?_⟩
    show ((((C.d (k + 2)).toFun v + f • -w : (C.deg (k + 2)).carrier),
      -(C.d (k + 1)).toFun (-w)) : (C.deg (k + 2)).carrier × (C.deg (k + 1)).carrier) = (x1, x2)
    rw [hv, hneg, hw, neg_neg, smul_neg, add_neg_cancel_right]

theorem kos_acyc : ∀ {r : Nat} (f : Fin r → R.carrier), IsRegularSeq f →
    IsAcyclicPositive (koszulComplex f)
  | 0, _, _ => fun n x _ => ⟨(), by cases x; rfl⟩
  | r + 1, f, hf => by
    have hf' : IsRegularSeq (tl f) := fun k x hx => hf ⟨k.val, by omega⟩ x hx
    apply cone_acyc _ _ (kos_acyc (tl f) hf')
    rintro u ⟨y, hy⟩
    have h1 := img_fwd (tl f) y
    rw [hy, kTR_smul] at h1
    have h2 := hf ⟨r, Nat.lt_succ_self r⟩ (koszulToRing (tl f) u) h1
    obtain ⟨w, hw⟩ := img_bwd (tl f) h2
    exact ⟨w, kTR_inj _ hw⟩

end

section
variable {R : OR}

theorem step_min {I : OMA.S_mo_104447.Ideal R} (C : ChainComplex R) (f : R.carrier)
    (hC : IsMinimalComplex I C) (hf : I.mem f) : IsMinimalComplex I (koszulStep C f) := by
  intro n x
  cases n with
  | zero =>
    obtain ⟨x1, x2⟩ := (x : (C.deg 1).carrier × (C.deg 0).carrier)
    show InIdealMul I (C.deg 0) ((C.d 0).toFun x1 + f • x2)
    exact iim_add (hC 0 x1) (iim_of hf x2)
  | succ k =>
    obtain ⟨x1, x2⟩ := (x : (C.deg (k + 2)).carrier × (C.deg (k + 1)).carrier)
    show InIdealMul I (prodRMod (C.deg (k + 1)) (C.deg k))
      ((((C.d (k + 1)).toFun x1 + f • x2 : (C.deg (k + 1)).carrier), -(C.d k).toFun x2) :
        (C.deg (k + 1)).carrier × (C.deg k).carrier)
    exact iim_pair (iim_add (hC (k + 1) x1) (iim_of hf x2)) (iim_neg (hC k x2))

theorem kos_min_of {I : OMA.S_mo_104447.Ideal R} : ∀ {r : Nat} (f : Fin r → R.carrier),
    (∀ i, I.mem (f i)) → IsMinimalComplex I (koszulComplex f)
  | 0, _, _ => fun n _ => by
    cases n with
    | zero => exact InIdealMul.zero
    | succ k => exact InIdealMul.zero
  | _ + 1, f, hf => step_min _ _ (kos_min_of (tl f) (fun i => hf _)) (hf _)

theorem iim_kTR {I : OMA.S_mo_104447.Ideal R} : ∀ {r : Nat} (f : Fin r → R.carrier)
    {v : ((koszulComplex f).deg 0).carrier}, InIdealMul I ((koszulComplex f).deg 0) v →
    I.mem (koszulToRing f v)
  | 0, _, _, h => iim_ring h
  | _ + 1, f, _, h => iim_kTR (tl f) h

theorem kos_min_to {I : OMA.S_mo_104447.Ideal R} {r : Nat} (f : Fin r → R.carrier)
    (h : IsMinimalComplex I (koszulComplex f)) (i : Fin r) : I.mem (f i) := by
  obtain ⟨e, he⟩ := exists_e f i
  rw [← he]
  exact iim_kTR f (h 0 e)

/-! ### DG algebras -/

noncomputable def mL (A : DGAlgebra R) (a : A.mod.carrier) : A.mod.carrier →+ A.mod.carrier :=
  AddMonoidHom.mk' (A.mul a) (A.left_distrib a)
noncomputable def mR (A : DGAlgebra R) (b : A.mod.carrier) : A.mod.carrier →+ A.mod.carrier :=
  AddMonoidHom.mk' (fun a => A.mul a b) (fun x y => A.right_distrib x y b)
noncomputable def pH (A : DGAlgebra R) : A.mod.carrier →+ A.mod.carrier :=
  AddMonoidHom.mk' A.parity A.parity_add
noncomputable def dH (A : DGAlgebra R) : A.mod.carrier →+ A.mod.carrier :=
  AddMonoidHom.mk' A.d A.d_add

@[simp] theorem mul_zr (A : DGAlgebra R) (a : A.mod.carrier) : A.mul a 0 = 0 := (mL A a).map_zero
@[simp] theorem mul_zl (A : DGAlgebra R) (a : A.mod.carrier) : A.mul 0 a = 0 := (mR A a).map_zero
@[simp] theorem mul_nr (A : DGAlgebra R) (a b : A.mod.carrier) : A.mul a (-b) = -A.mul a b :=
  (mL A a).map_neg b
@[simp] theorem mul_nl (A : DGAlgebra R) (a b : A.mod.carrier) : A.mul (-a) b = -A.mul a b :=
  (mR A b).map_neg a
@[simp] theorem par_z (A : DGAlgebra R) : A.parity 0 = 0 := (pH A).map_zero
@[simp] theorem d_z (A : DGAlgebra R) : A.d 0 = 0 := (dH A).map_zero

theorem d_one (A : DGAlgebra R) : A.d A.one = 0 := by
  have h := A.d_mul A.one A.one
  rw [A.one_mul, A.mul_one, A.parity_one, A.one_mul] at h
  exact left_eq_add.mp h

theorem iim_mulL {I : OMA.S_mo_104447.Ideal R} (A : DGAlgebra R) (b : A.mod.carrier)
    {z : A.mod.carrier} (hz : InIdealMul I A.mod z) : InIdealMul I A.mod (A.mul b z) :=
  iim_map (A.mul b) (A.left_distrib b) (fun r a => A.mul_smul r b a) hz

def dsingle (A : DGAlgebra R) (k : Nat) (a : A.mod.carrier) : DivPowerCarrier A :=
  ⟨fun m => if m = k then a else A.mod.zero, ⟨k, fun m hm => if_neg (by omega)⟩⟩

theorem div_iim (I : OMA.S_mo_104447.Ideal R) (A : DGAlgebra R) : ∀ (N : Nat)
    (g : DivPowerCarrier A), (∀ m, N ≤ m → g.1 m = A.mod.zero) →
    (∀ m, InIdealMul I A.mod (g.1 m)) → InIdealMul I (divPowerMod A) g
  | 0, g, hN, _ => by
    have : g = (divPowerMod A).zero := Subtype.ext (funext fun m => hN m (Nat.zero_le m))
    rw [this]; exact InIdealMul.zero
  | N + 1, g, hN, hg => by
    let g' : DivPowerCarrier A := ⟨fun m => if m = N then A.mod.zero else g.1 m,
      ⟨N, fun m hm => by
        show (if m = N then A.mod.zero else g.1 m) = A.mod.zero
        rw [if_neg (by omega)]; exact hN m (by omega)⟩⟩
    have e : g = (divPowerMod A).add g' (dsingle A N (g.1 N)) := Subtype.ext (funext fun m => by
      show g.1 m = A.mod.add (if m = N then A.mod.zero else g.1 m)
        (if m = N then g.1 N else A.mod.zero)
      by_cases h : m = N
      · subst h; simp
      · simp [h])
    rw [e]
    refine iim_add (M := divPowerMod A) (div_iim I A N g' ?_ ?_) ?_
    · intro m hm
      show (if m = N then A.mod.zero else g.1 m) = A.mod.zero
      by_cases h : m = N
      · rw [if_pos h]
      · rw [if_neg h]; exact hN m (by omega)
    · intro m
      show InIdealMul I A.mod (if m = N then A.mod.zero else g.1 m)
      by_cases h : m = N
      · rw [if_pos h]; exact InIdealMul.zero
      · rw [if_neg h]; exact hg m
    · refine iim_map (M := A.mod) (N := divPowerMod A) (dsingle A N) ?_ ?_ (hg N)
      · intro a b
        apply Subtype.ext; funext m
        show (if m = N then A.mod.add a b else A.mod.zero) =
          A.mod.add (if m = N then a else A.mod.zero) (if m = N then b else A.mod.zero)
        split_ifs <;> simp
      · intro r a
        apply Subtype.ext; funext m
        show (if m = N then A.mod.smul r a else A.mod.zero) =
          A.mod.smul r (if m = N then a else A.mod.zero)
        split_ifs <;> simp

end

theorem part3 (R : OR) (m I : OMA.S_mo_104447.Ideal R) (C : ChainComplex R)
    (h0 : C.deg 0 = ringRMod R)
    (hI : ∀ x : R.carrier,
        (∃ y : (C.deg 1).carrier, Eq.mp (congrArg RMod.carrier h0) ((C.d 0).toFun y) = x) ↔
        I.mem x)
    (hmin : IsMinimalComplex m C) : ∀ x, I.mem x → m.mem x := by
  intro x hx
  obtain ⟨y, rfl⟩ := (hI x).2 hx
  exact iim_cast h0 (hmin 0 y)

theorem ig_empty {R : OR} {f : Fin 0 → R.carrier} {x : R.carrier} (h : IdealGen f x) :
    x = R.zero := by
  cases h with
  | zero => rfl
  | smul_add i _ _ _ => exact i.elim0

theorem reg2 : IsRegularSeq (R := intCommRing) (fun _ : Fin 1 => (2 : Int)) := by
  intro k (x : Int) hx
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = 0 := by omega
  have h := ig_empty hx
  have hx0 : x = 0 := by
    have h' : (2 : Int) * x = 0 := h
    omega
  subst hx0
  exact IdealGen.zero

end X104447

theorem OMA.solution : type_of% @OMA.S_mo_104447.main := by
  refine ⟨fun R r f => ⟨fun x => ⟨?_, ?_⟩, fun hf => X104447.kos_acyc f hf⟩,
    fun L r f => ⟨fun h i => X104447.kos_min_to f h i, fun h => X104447.kos_min_of f h⟩,
    ?_, ?_, X104447.part3, ⟨X104447.kos_acyc _ X104447.reg2, ?_⟩⟩
  · rintro ⟨y, rfl⟩; exact X104447.img_fwd f y
  · exact X104447.img_bwd f
  · intro L A z hz_d hz_even hz_comm
    refine ⟨⟨((A.mod.zero, A.one) : A.mod.carrier × A.mod.carrier), ?_⟩, ?_⟩
    · show ((A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.one) z), A.d A.one) :
        A.mod.carrier × A.mod.carrier) = (z, A.mod.zero)
      rw [X104447.d_one, A.parity_one, A.one_mul]
      simp
    · intro hA hz a
      show OMA.S_mo_104447.InIdealMul L.maxIdeal (OMA.S_mo_104447.prodRMod A.mod A.mod)
        (((A.mod.add (A.d a.1) (A.mul (A.parity a.2) z)), A.d a.2) : A.mod.carrier × A.mod.carrier)
      exact X104447.iim_pair (X104447.iim_add (hA a.1) (X104447.iim_mulL A _ hz)) (hA a.2)
  · intro L A z hz_d hz_par hzz
    refine ⟨?_, ?_, ?_⟩
    · intro f
      apply Subtype.ext; funext m
      show A.mod.add (A.d (A.mod.add (A.d (f.1 m)) (A.mul (A.parity (f.1 (m + 1))) z)))
        (A.mul (A.parity (A.mod.add (A.d (f.1 (m + 1)))
          (A.mul (A.parity (f.1 (m + 1 + 1))) z))) z) = A.mod.zero
      rw [A.d_add, A.d_d, A.d_mul, A.d_parity, hz_d, A.parity_add, A.parity_mul, A.parity_inv,
        hz_par, A.right_distrib, A.mul_assoc]
      simp only [X104447.madd, X104447.mneg, X104447.mzero, X104447.mul_nl, X104447.mul_nr,
        X104447.mul_zr]
      rw [hzz]
      simp
    · refine ⟨⟨fun k => match k with | 1 => A.one | _ => A.mod.zero,
        ⟨1, fun k hk => by match k, hk with | k + 2, _ => rfl⟩⟩, ?_⟩
      apply Subtype.ext; funext k
      rcases k with _ | _ | k
      · show A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.one) z) = z
        rw [A.parity_one, A.one_mul]; simp
      · show A.mod.add (A.d A.one) (A.mul (A.parity A.mod.zero) z) = A.mod.zero
        rw [X104447.d_one]; simp
      · show A.mod.add (A.d A.mod.zero) (A.mul (A.parity A.mod.zero) z) = A.mod.zero
        simp
    · intro hA hz f
      obtain ⟨N, hN⟩ := f.2
      apply X104447.div_iim L.maxIdeal A (N + 1)
      · intro k hk
        show A.mod.add (A.d (f.1 k)) (A.mul (A.parity (f.1 (k + 1))) z) = A.mod.zero
        rw [hN k (by omega), hN (k + 1) (by omega)]
        simp
      · intro k
        exact X104447.iim_add (hA _) (X104447.iim_mulL A _ hz)
  · intro C h0 hI hmin
    have h2 : (OMA.S_mo_104447.intPrincipalIdeal 2).mem (2 : Int) := ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := X104447.part3 _ _ _ C h0 hI hmin 2 h2
    have hk' : (2 : Int) = 3 * k := hk
    omega
