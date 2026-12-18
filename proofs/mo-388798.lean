import OMAStatements.S_mo_388798
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_388798
namespace TwistProof

variable {k : Type} [CommRing k] {A : KAlg k}
  {M N : RightMod k A} {C D E : CochainComplex k A}

local instance (M : RightMod k A) : Zero M.carrier := ⟨M.zero⟩
local instance (M : RightMod k A) : Add M.carrier := ⟨M.add⟩
local instance (M : RightMod k A) : Neg M.carrier := ⟨M.neg⟩
local instance group (M : RightMod k A) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg_cancel x)
  nsmul := nsmulRec
  zsmul := zsmulRec

def additive (f : RightModHom M N) : M.carrier →+ N.carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_zero' := by
    have h : f.toFun 0 + 0 = f.toFun 0 + f.toFun 0 :=
      (add_zero _).trans ((congrArg f.toFun (zero_add (0 : M.carrier))).symm.trans (f.map_add _ _))
    exact (add_left_cancel h).symm

lemma mz (f : RightModHom M N) : f.toFun 0 = 0 := map_zero (additive f)
lemma mn (f : RightModHom M N) (x : M.carrier) : f.toFun (-x) = -f.toFun x :=
  map_neg (additive f) x
lemma ms (f : RightModHom M N) (x y : M.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := map_sub (additive f) x y
lemma ma (f : RightModHom M N) (x y : M.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add _ _

lemma hext {f g : RightModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

lemma rel (C : CochainComplex k A) (m : Int) (x y : Cocycle C (m+1)) :
    CohomRel C (m+1) x y ↔
      ∃ z, x.val - y.val = (C.d m).toFun z := by
  suffices ∀ t : Int, ∀ h : t + 1 = m + 1,
      (∃ z, x.val - y.val = cast (congrArg (fun j => (C.obj j).carrier) h)
        ((C.d t).toFun z)) ↔ ∃ z, x.val - y.val = (C.d m).toFun z from
    this _ (Int.sub_add_cancel (m+1) 1)
  intro t h
  have ht : t = m := by omega
  subst t
  rfl

lemma classes (C : CochainComplex k A) (m : Int) (x y : Cocycle C (m+1)) :
    Quot.mk (CohomRel C (m+1)) x = Quot.mk _ y ↔
      ∃ z, x.val - y.val = (C.d m).toFun z := by
  have eqv : Equivalence (CohomRel C (m+1)) := by
    constructor
    · intro a
      exact (rel C m a a).mpr ⟨0, (sub_self _).trans (mz _).symm⟩
    · intro a b h
      obtain ⟨z,hz⟩ := (rel C m a b).mp h
      apply (rel C m b a).mpr
      exact ⟨-z, by rw [mn, ← hz, neg_sub]⟩
    · intro a b c h g
      obtain ⟨z,hz⟩ := (rel C m a b).mp h
      obtain ⟨w,hw⟩ := (rel C m b c).mp g
      apply (rel C m a c).mpr
      exact ⟨z+w, by rw [ma, ← hz, ← hw, sub_add_sub_cancel]⟩
  rw [← rel]
  exact ⟨fun h => eqv.eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

def cyc (f : CochainMap C D) {n : Int} (x : Cocycle C n) : Cocycle D n :=
  ⟨(f.f n).toFun x.val, by rw [← f.comm, x.property]; exact mz _⟩

lemma vanishes (f : CochainMap C D) (m : Int) (x : Cocycle C (m+1)) :
    cohomologyMap f (m+1) (Quot.mk _ x) = cohomZero D (m+1) ↔
    ∃ z, (f.f (m+1)).toFun x.val = (D.d m).toFun z := by
  let y : Cocycle D (m+1) := ⟨0, mz _⟩
  change Quot.mk _ (cyc f x) = Quot.mk (CohomRel D (m+1)) y ↔ _
  rw [classes]
  change (∃ z, (f.f (m+1)).toFun x.val - 0 = (D.d m).toFun z) ↔ _
  rw [sub_zero]

def diff {n : Int} (x y : Cocycle C n) : Cocycle C n :=
  ⟨x.val - y.val, by rw [ms, x.property, y.property, sub_self]; rfl⟩

def bd (C : CochainComplex k A) (m : Int) (z : (C.obj m).carrier) : Cocycle C (m+1) :=
  ⟨(C.d m).toFun z, C.d_sq m z⟩

lemma second (f : CochainMap C D) {n : Int} (x : Cocycle (mappingCone f) n) :
    (f.f (n+1)).toFun x.val.1 + (D.d n).toFun x.val.2 = 0 :=
  congrArg Prod.snd x.property

lemma firstExact (f : CochainMap C D) (m : Int) (x : Cohomology D (m+1)) :
    cohomologyMap (coneIn2 f) (m+1) x = cohomZero (mappingCone f) (m+1) ↔
      ∃ y, cohomologyMap f (m+1) y = x := by
  induction x using Quot.ind with | _ b =>
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (vanishes _ _ b).mp h
    have hu : (C.d (m+1)).toFun p.1 = 0 := by
      have hh : (0 : (C.obj (m+1+1)).carrier) = -(C.d (m+1)).toFun p.1 :=
        congrArg Prod.fst hp
      exact neg_eq_zero.mp hh.symm
    have hv : b.val = (f.f (m+1)).toFun p.1 + (D.d m).toFun p.2 :=
      congrArg Prod.snd hp
    let a : Cocycle C (m+1) := ⟨p.1, hu⟩
    refine ⟨Quot.mk _ a, Eq.symm ((classes D m b (cyc f a)).mpr ⟨p.2, ?_⟩)⟩
    change b.val - (f.f (m+1)).toFun p.1 = _
    rw [hv, add_sub_cancel_left]
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Quot.ind with | _ a =>
    apply (vanishes (coneIn2 f) m (cyc f a)).mpr
    refine ⟨(a.val, (D.obj m).zero), Prod.ext ?_ ?_⟩
    · change (0 : (C.obj (m+1+1)).carrier) = -(C.d (m+1)).toFun a.val
      rw [a.property]
      exact neg_zero.symm
    · change (f.f (m+1)).toFun a.val = (f.f (m+1)).toFun a.val + (D.d m).toFun 0
      rw [mz, add_zero]

lemma nextExact (f : CochainMap C D) (m : Int) (x : Cohomology (mappingCone f) (m+1)) :
    cohomologyMap (conePr1 f) (m+1) x = cohomZero (shiftComplex C) (m+1) ↔
      ∃ y, cohomologyMap (coneIn2 f) (m+1) y = x := by
  induction x using Quot.ind with | _ p =>
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (vanishes _ _ p).mp h
    let z := bd (mappingCone f) m (a, (D.obj m).zero)
    let w := diff p z
    have hw : w.val.1 = (C.obj (m+1+1)).zero := by
      change p.val.1 - z.val.1 = 0
      exact sub_eq_zero.mpr ha
    have hb := second f w
    rw [hw, show (f.f (m+1+1)).toFun (C.obj (m+1+1)).zero = 0 from mz _, zero_add] at hb
    let b : Cocycle D (m+1) := ⟨w.val.2, hb⟩
    have he : cyc (coneIn2 f) b = w := Subtype.ext (Prod.ext hw.symm rfl)
    refine ⟨Quot.mk _ b, Eq.symm ((classes _ m p (cyc (coneIn2 f) b)).mpr ?_)⟩
    rw [he]
    exact ⟨(a, (D.obj m).zero), sub_sub_cancel _ _⟩
  · rintro ⟨y, hy⟩
    rw [← hy]
    induction y using Quot.ind with | _ b =>
    rfl

section Cone
variable (f : CochainMap C D) (r : CochainMap D E)

def project (kill : ∀ n a, (r.f n).toFun ((f.f n).toFun a) = 0) :
    CochainMap (mappingCone f) E where
  f n := {
    toFun := fun p => (r.f n).toFun p.2
    map_add := fun p q => (r.f n).map_add p.2 q.2
    map_smul := fun c p => (r.f n).map_smul c p.2
    map_act := fun p s => (r.f n).map_act p.2 s }
  comm n p := by
    change (r.f (n+1)).toFun ((f.f (n+1)).toFun p.1 + (D.d n).toFun p.2) = _
    rw [ma, kill, zero_add, r.comm]

lemma determined (inj : ∀ n, Function.Injective (f.f n).toFun)
    {n : Int} (p q : Cocycle (mappingCone f) n) (h : p.val.2 = q.val.2) :
    p.val = q.val := by
  refine Prod.ext (inj _ (add_right_cancel (b := (D.d n).toFun p.val.2) ?_)) h
  exact (second f p).trans (by rw [h]; exact (second f q).symm)

lemma quasi (inj : ∀ n, Function.Injective (f.f n).toFun)
    (ker : ∀ n b, (r.f n).toFun b = 0 → ∃ a, (f.f n).toFun a = b)
    (sur : ∀ n, Function.Surjective (r.f n).toFun)
    (kill : ∀ n a, (r.f n).toFun ((f.f n).toFun a) = 0) :
    IsQuasiIso (project f r kill) := by
  intro n
  let t := project f r kill
  constructor
  · obtain ⟨m,rfl⟩ : ∃ m : Int, n = m+1 := ⟨n-1, (Int.sub_add_cancel n 1).symm⟩
    intro x y
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    intro h
    obtain ⟨z,hz⟩ := (classes E m (cyc t p) (cyc t q)).mp h
    obtain ⟨b,hb⟩ := sur m z
    let w := diff p q
    have hw : (r.f (m+1)).toFun w.val.2 = (E.d m).toFun z := by
      change (r.f (m+1)).toFun (p.val.2 - q.val.2) = _
      rw [ms]
      exact hz
    obtain ⟨a,ha⟩ := ker (m+1) (w.val.2 - (D.d m).toFun b) (by
      rw [ms, hw, r.comm, hb, sub_self])
    apply (classes _ m p q).mpr
    refine ⟨(a,b), determined f inj w (bd _ m (a,b)) ?_⟩
    change w.val.2 = (f.f (m+1)).toFun a + (D.d m).toFun b
    rw [ha, sub_add_cancel]
  · intro x
    induction x using Quot.ind with | _ y =>
    obtain ⟨b,hb⟩ := sur n y.val
    obtain ⟨a,ha⟩ := ker (n+1) (-(D.d n).toFun b) (by
      rw [mn, r.comm, hb, y.property]; exact neg_zero)
    have hd : (C.d (n+1)).toFun a = 0 := by
      apply inj (n+1+1)
      rw [f.comm, ha, mn, D.d_sq, mz]
      exact neg_zero
    have hp : ((mappingCone f).d n).toFun (a,b) = ((mappingCone f).obj (n+1)).zero := by
      apply Prod.ext
      · change -(C.d (n+1)).toFun a = 0
        rw [hd, neg_zero]
      · change (f.f (n+1)).toFun a + (D.d n).toFun b = 0
        rw [ha, neg_add_cancel]
    let p : Cocycle (mappingCone f) n := ⟨(a,b),hp⟩
    exact ⟨Quot.mk _ p, congrArg (Quot.mk (CohomRel E n))
      (show cyc t p = y from Subtype.ext hb)⟩
end Cone

noncomputable section

def isoOfBij (f : CochainMap C D) (h : ∀ n, Function.Bijective (f.f n).toFun) :
    CochainIso C D :=
  let g := fun n y => Classical.choose ((h n).2 y)
  have hg : ∀ n y, (f.f n).toFun (g n y) = y := fun n y => Classical.choose_spec ((h n).2 y)
  { toMap := f
    invMap := {
      f := fun n => {
        toFun := g n
        map_add := fun x y => (h n).1 (by rw [hg, (f.f n).map_add, hg, hg])
        map_smul := fun c x => (h n).1 (by rw [hg, (f.f n).map_smul, hg])
        map_act := fun x r => (h n).1 (by rw [hg, (f.f n).map_act, hg]) }
      comm := fun n y => (h (n+1)).1 (by
        change (f.f (n+1)).toFun (g (n+1) _) = (f.f (n+1)).toFun ((C.d n).toFun (g n y))
        rw [hg, f.comm, hg]) }
    left_inv := fun n x => (h n).1 (hg _ _)
    right_inv := hg }

def flipIso (u : CochainIso C D) : CochainIso D C :=
  ⟨u.invMap, u.toMap, u.right_inv, u.left_inv⟩

def cones {C' D' : CochainComplex k A} (f : CochainMap C D) (g : CochainMap C' D')
    (u : CochainIso C C') (v : CochainIso D D')
    (h : ∀ n x, (v.toMap.f n).toFun ((f.f n).toFun x) =
      (g.f n).toFun ((u.toMap.f n).toFun x)) :
    CochainIso (mappingCone f) (mappingCone g) := by
  let l : CochainMap (mappingCone f) (mappingCone g) := {
    f := fun n => {
      toFun := fun p => ((u.toMap.f (n+1)).toFun p.1, (v.toMap.f n).toFun p.2)
      map_add := fun p q => Prod.ext ((u.toMap.f _).map_add p.1 q.1)
        ((v.toMap.f _).map_add p.2 q.2)
      map_smul := fun c p => Prod.ext ((u.toMap.f _).map_smul c p.1)
        ((v.toMap.f _).map_smul c p.2)
      map_act := fun p r => Prod.ext ((u.toMap.f _).map_act p.1 r)
        ((v.toMap.f _).map_act p.2 r) }
    comm := fun n p => Prod.ext
      ((mn (u.toMap.f (n+1+1)) ((C.d (n+1)).toFun p.1)).trans
        (congrArg (C'.obj (n+1+1)).neg (u.toMap.comm (n+1) p.1)))
      (((v.toMap.f (n+1)).map_add _ _).trans
        (congrArg₂ (D'.obj (n+1)).add (h (n+1) p.1) (v.toMap.comm n p.2))) }
  apply isoOfBij l
  intro n
  let j : ((mappingCone g).obj n).carrier → ((mappingCone f).obj n).carrier :=
    fun p => ((u.invMap.f (n+1)).toFun p.1, (v.invMap.f n).toFun p.2)
  have hj : Function.LeftInverse j (l.f n).toFun := fun p =>
    Prod.ext (u.left_inv _ p.1) (v.left_inv _ p.2)
  exact ⟨hj.injective, fun p => ⟨j p, Prod.ext (u.right_inv _ p.1) (v.right_inv _ p.2)⟩⟩

def orbit (M : RightMod k A) (b : M.carrier) : RightModHom (regRightMod A) M :=
  ⟨M.act b, M.add_act b, fun c r => M.act_smul_right c b r, M.act_mul b⟩

lemma atOne (f : RightModHom (regRightMod A) M) (r : A.carrier) :
    M.act (f.toFun A.one) r = f.toFun r :=
  (f.map_act A.one r).symm.trans (congrArg f.toFun (A.one_mul r))

def alpha (F : CochainComplex k A) : CochainIso (homRegComplex A F) F where
  toMap := {
    f := fun _ => {
      toFun := fun f => f.toFun A.one
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun f r => (congrArg f.toFun (A.mul_one r)).trans (atOne f r).symm }
    comm := fun _ _ => rfl }
  invMap := {
    f := fun n => {
      toFun := orbit (F.obj n)
      map_add := fun x y => hext ((F.obj n).act_add x y)
      map_smul := fun c x => hext ((F.obj n).act_smul_left c x)
      map_act := fun x r => hext (fun s => ((F.obj n).act_mul x r s).symm) }
    comm := fun n x => hext (fun r => ((F.d n).map_act x r).symm) }
  left_inv := fun _ f => hext (atOne f)
  right_inv := fun n x => (F.obj n).act_one x

variable (e : Augmentation k A)

def put (M : RightMod k A) : RightModHom (homFromSimple e M) (tensorSimpleMod e M) where
  toFun := fun f => Quot.mk _ (.pure f 1)
  map_add := fun x y => Quot.sound (.pure_add_left x y 1)
  map_smul := fun c x => Quot.sound (.pure_smul c x 1)
  map_act := fun f r => by
    have h : (homFromSimple e M).act f r = (homFromSimple e M).smul (e.eps r) f :=
      hext (fun c => f.map_smul (e.eps r) c)
    change Quot.mk (TensorRel e M) (.pure ((homFromSimple e M).act f r) 1) =
      Quot.mk _ (.pure f (1 * e.eps r))
    rw [h, mul_comm (1 : k)]
    exact Quot.sound (.pure_smul _ _ _)

lemma onto (M : RightMod k A) : Function.Surjective (put e M).toFun := by
  intro q
  induction q using Quot.ind with | _ a =>
  induction a with
  | zero => exact ⟨0, mz _⟩
  | pure f c =>
    refine ⟨(homFromSimple e M).smul c f, ?_⟩
    exact (Quot.sound (TensorRel.pure_smul (aug := e) (M := M) c f 1)).trans
      (congrArg (fun t => Quot.mk (TensorRel e M) (.pure f t)) (mul_one c))
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y, (ma (put e M) x y).trans (congrArg₂ (tensorSimpleMod e M).add hx hy)⟩
  | neg a ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨-x, (mn (put e M) x).trans (congrArg (tensorSimpleMod e M).neg hx)⟩

lemma scalarOne (f : RightModHom (augSimpleMod e) M) (c : k) :
    f.toFun c = M.smul c (f.toFun (1 : k)) :=
  (congrArg f.toFun (mul_one c).symm).trans (f.map_smul c (1 : k))

lemma evalInj (M : RightMod k A) : Function.Injective (evalHom e M).toFun := by
  intro p q
  obtain ⟨f,rfl⟩ := onto e M p
  obtain ⟨g,rfl⟩ := onto e M q
  intro h
  change f.toFun (1 : k) = g.toFun (1 : k) at h
  apply congrArg (put e M).toFun
  apply hext
  intro c
  exact (scalarOne e f c).trans ((congrArg (M.smul c) h).trans (scalarOne e g c).symm)

def psi (F : CochainComplex k A) :
    CochainIso (tensorSimpleComplex e F) (homSimpleComplex e F) :=
  flipIso (isoOfBij
    (C := homSimpleComplex e F) (D := tensorSimpleComplex e F)
    ⟨fun n => put e (F.obj n), fun _ _ => rfl⟩
    (fun n => ⟨by
      intro f g h
      have hh := congrArg (evalHom e (F.obj n)).toFun h
      exact hext (fun c => (scalarOne e f c).trans
        ((congrArg ((F.obj n).smul c) hh).trans (scalarOne e g c).symm)), onto e _⟩))

lemma identify (F : CochainComplex k A) (n : Int) (q : (tensorSimpleMod e (F.obj n)).carrier) :
    ((alpha F).toMap.f n).toFun
      (((epsPullComplexMap e F).f n).toFun (((psi e F).toMap.f n).toFun q)) =
    ((evalComplexMap e F).f n).toFun q := by
  let f := ((psi e F).toMap.f n).toFun q
  change f.toFun (e.eps A.one) = _
  rw [e.map_one]
  exact congrArg (evalHom e (F.obj n)).toFun ((psi e F).left_inv n q)

def gamma (F : CochainComplex k A) :
    CochainIso (sphericalTwist e F) (mappingCone (epsPullComplexMap e F)) :=
  cones (evalComplexMap e F) (epsPullComplexMap e F) (psi e F) (flipIso (alpha F))
    (fun n q => (congrArg ((alpha F).invMap.f n).toFun (identify e F n q).symm).trans
      ((alpha F).left_inv _ _))

def restrict (F : CochainComplex k A) : CochainMap F (homIdealComplex e F) where
  f n := {
    toFun := fun b => (iotaPullHom e (F.obj n)).toFun (orbit (F.obj n) b)
    map_add := fun x y => hext (fun i => (F.obj n).act_add x y i.val)
    map_smul := fun c x => hext (fun i => (F.obj n).act_smul_left c x i.val)
    map_act := fun x r => hext (fun i => ((F.obj n).act_mul x r i.val).symm) }
  comm n b := hext (fun i => ((F.d n).map_act b i.val).symm)

lemma kills (F : CochainComplex k A) (n : Int) (q : (tensorSimpleMod e (F.obj n)).carrier) :
    ((restrict e F).f n).toFun (((evalComplexMap e F).f n).toFun q) = 0 := by
  obtain ⟨f,rfl⟩ := onto e (F.obj n) q
  apply hext
  intro i
  change (F.obj n).act (f.toFun (1 : k)) i.val = (F.obj n).zero
  refine (f.map_act (1 : k) i.val).symm.trans ?_
  change f.toFun ((1 : k) * e.eps i.val) = _
  exact (congrArg f.toFun ((one_mul (e.eps i.val)).trans i.property)).trans (mz f)

lemma kernel (F : CochainComplex k A) (n : Int) (b : (F.obj n).carrier)
    (h : ((restrict e F).f n).toFun b = 0) :
    ∃ a, ((evalComplexMap e F).f n).toFun a = b := by
  let M := F.obj n
  let π : RightModHom (regRightMod A) (augSimpleMod e) :=
    ⟨e.eps, e.map_add, e.map_smul, e.map_mul⟩
  have act (r : A.carrier) : M.act b r = M.smul (e.eps r) b := by
    let s := A.smul (e.eps r) A.one
    let t := @Sub.sub (regRightMod A).carrier inferInstance r s
    have ht : e.eps t = 0 := by
      have hh : π.toFun r = π.toFun s := by
        change e.eps r = e.eps (A.smul (e.eps r) A.one)
        rw [e.map_smul, e.map_one, mul_one]
      exact (ms π r s).trans (sub_eq_zero.mpr hh)
    have hz : (orbit M b).toFun t = M.zero :=
      congrArg (fun u : RightModHom (idealRightMod e) M => u.toFun ⟨t,ht⟩) h
    have he : M.act b r = M.act b s :=
      sub_eq_zero.mp ((ms (orbit M b) r s).symm.trans hz)
    exact he.trans ((M.act_smul_right _ _ _).trans (congrArg (M.smul _) (M.act_one b)))
  let f : RightModHom (augSimpleMod e) M := {
    toFun := fun c => M.smul c b
    map_add := fun c d => M.add_smul c d b
    map_smul := fun c d => M.mul_smul c d b
    map_act := fun (c : k) r => by
      change M.smul (c * e.eps r) b = M.act (M.smul c b) r
      rw [M.mul_smul, M.act_smul_left, act] }
  exact ⟨(put e M).toFun f, M.one_smul b⟩

lemma ontoRestrict (F : CochainComplex k A) (inj : ∀ n, IsInjectiveMod (F.obj n))
    (n : Int) : Function.Surjective ((restrict e F).f n).toFun := by
  intro f
  let j : RightModHom (idealRightMod e) (regRightMod A) :=
    ⟨fun x => x.val, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨g,hg⟩ := inj n _ _ j (fun _ _ h => Subtype.ext h) f
  exact ⟨g.toFun A.one, hext (fun i => (atOne g i.val).trans (hg i))⟩

def theta (F : CochainComplex k A) : CochainMap (sphericalTwist e F) (homIdealComplex e F) :=
  project (evalComplexMap e F) (restrict e F) (kills e F)

variable {G : FinGraph}

def value (i : Fin G.V) : PrePathExpr k G → k
  | .zero => 0
  | .one => 1
  | .basis (.nil j) => if j.val = i.val then 1 else 0
  | .basis (.cons _ _) => 0
  | .add x y => value i x + value i y
  | .neg x => -value i x
  | .mul x y => value i x * value i y
  | .smul c x => c * value i x

lemma sumZero (i : Fin G.V) (n : Nat) (f : Fin n → PrePathExpr k G)
    (h : ∀ j, value i (f j) = 0) : value i (finSumExpr n f) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumExpr, value, ih _ (fun j => h _), h, add_zero]

lemma sumOne (i : Fin G.V) (n : Nat) (f : Fin n → PrePathExpr k G)
    (hi : i.val < n) (h : ∀ j, value i (f j) = if j.val = i.val then 1 else 0) :
    value i (finSumExpr n f) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [finSumExpr, value, h]
    by_cases hn : n = i.val
    · rw [sumZero, if_pos hn, zero_add]
      intro j
      rw [h, if_neg]
      exact fun he => (Nat.ne_of_lt j.isLt) (he.trans hn.symm)
    · rw [ih _ (by omega) (fun j => h _), if_neg hn, add_zero]

lemma validValue (i : Fin G.V) {x y : PrePathExpr k G} (h : PreprojRel k G x y) :
    value i x = value i y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | add_congr _ _ h1 h2 => exact congrArg₂ (· + ·) h1 h2
  | neg_congr _ h => exact congrArg Neg.neg h
  | mul_congr _ _ h1 h2 => exact congrArg₂ (· * ·) h1 h2
  | smul_congr c _ h => exact congrArg (c * ·) h
  | add_assoc => exact add_assoc (value i _) (value i _) (value i _)
  | zero_add => exact zero_add (value i _)
  | add_zero => exact add_zero (value i _)
  | add_comm => exact add_comm (value i _) (value i _)
  | add_neg_cancel => exact add_neg_cancel (value i _)
  | mul_assoc => exact mul_assoc (value i _) (value i _) (value i _)
  | one_mul => exact one_mul (value i _)
  | mul_one => exact mul_one (value i _)
  | zero_mul => exact zero_mul (value i _)
  | mul_zero => exact mul_zero (value i _)
  | left_distrib => exact mul_add (value i _) (value i _) (value i _)
  | right_distrib => exact add_mul (value i _) (value i _) (value i _)
  | smul_add c x y => exact mul_add c (value i x) (value i y)
  | add_smul c d x => exact add_mul c d (value i x)
  | mul_smul c d x => exact mul_assoc c d (value i x)
  | one_smul x => exact one_mul (value i x)
  | smul_mul_left c x y => exact (mul_assoc c (value i x) (value i y)).symm
  | smul_mul_right c x y => exact mul_left_comm c (value i x) (value i y)
  | invalid_path p hp =>
    cases p with
    | nil => exact False.elim (hp trivial)
    | cons => rfl
  | mul_path_match p q _ _ he =>
    cases p with
    | cons => simp [value, pathConcat]
    | nil v =>
      cases q with
      | cons => simp [value, pathConcat]
      | nil w =>
        change v = w at he
        subst w
        by_cases h : v.val = i.val <;> simp [value, pathConcat, h]
  | mul_path_mismatch p q he =>
    cases p with
    | cons => simp [value]
    | nil v =>
      cases q with
      | cons => simp [value]
      | nil w =>
        change v ≠ w at he
        by_cases hv : v.val = i.val
        · have hw : w.val ≠ i.val := fun h => he (Fin.ext (hv.trans h.symm))
          simp [value, hw]
        · simp [value, hv]
  | one_eq_sum => exact (sumOne i G.V _ i.isLt (fun _ => rfl)).symm
  | preproj_rel v =>
    unfold preprojRelExpr
    apply sumZero
    intro a
    by_cases h : G.tgt a = v <;> by_cases g : G.src a = v <;> simp [h,g,value]

def vertex (k : Type) [CommRing k] (i : Fin G.V) : Augmentation k (preprojAlg k G) where
  eps := Quot.lift (value i) (fun _ _ => validValue i)
  map_zero := rfl
  map_one := rfl
  map_add := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  map_mul := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    rfl
  map_smul := by
    intro c x
    induction x using Quot.ind
    rfl

end
end TwistProof

open TwistProof

theorem OMA.solution : type_of% @OMA.S_mo_388798.main := by
  intro k inst
  constructor
  · intro A e
    refine ⟨psi e, alpha, gamma e, theta e, identify e, ?_, ?_, ?_, ?_⟩
    · intro F n b
      exact Prod.ext (mz ((psi e F).toMap.f (n+1))) rfl
    · intro F h
      exact ⟨quasi (evalComplexMap e F) (restrict e F) (fun n => evalInj e (F.obj n))
        (kernel e F) (ontoRestrict e F h) (kills e F), fun _ _ => rfl⟩
    · intro F H g n p
      exact hext (fun i => ((g.f n).map_act p.2 i.val).symm)
    · intro F n
      obtain ⟨m,rfl⟩ : ∃ m : Int, n = m+1 := ⟨n-1, (Int.sub_add_cancel n 1).symm⟩
      exact ⟨firstExact (evalComplexMap e F) m, nextExact (evalComplexMap e F) m⟩
  · intro G i
    refine ⟨vertex k i, ?_, ?_, fun _ _ => rfl⟩
    · exact if_pos (Eq.refl i.val)
    · intro j h
      exact if_neg (show j.val ≠ i.val from fun he => h (Fin.ext he))
