import OMAStatements.S_mo_168056
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_168056

/-! ### Group structure on module carriers -/

instance SMod.instZero {S : OMA.S_mo_168056.Ring} (M : SMod S) : Zero M.Carrier := ⟨M.zero⟩
instance SMod.instAdd {S : OMA.S_mo_168056.Ring} (M : SMod S) : Add M.Carrier := ⟨M.add⟩
instance SMod.instNeg {S : OMA.S_mo_168056.Ring} (M : SMod S) : Neg M.Carrier := ⟨M.neg⟩

instance SMod.instACG {S : OMA.S_mo_168056.Ring} (M : SMod S) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

section SModLemmas
variable {S : OMA.S_mo_168056.Ring}

lemma smod_add (M : SMod S) (x y : M.Carrier) : M.add x y = x + y := rfl
lemma smod_zero (M : SMod S) : M.zero = (0 : M.Carrier) := rfl
lemma smod_neg (M : SMod S) (x : M.Carrier) : M.neg x = -x := rfl
lemma smod_sub (M : SMod S) (x y : M.Carrier) : M.sub x y = x - y :=
  (sub_eq_add_neg x y).symm

def actHom (M : SMod S) (s : S.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (M.act s) (M.act_add s)

lemma act_sub' (M : SMod S) (s : S.Carrier) (x y : M.Carrier) :
    M.act s (x - y) = M.act s x - M.act s y :=
  map_sub (actHom M s) x y

lemma act_zero' (M : SMod S) (s : S.Carrier) : M.act s 0 = 0 :=
  map_zero (actHom M s)

def SModHom.toAdd {M N : SMod S} (h : SModHom M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' h.toFun h.map_add

lemma hom_add {M N : SMod S} (h : SModHom M N) (x y : M.Carrier) :
    h.toFun (x + y) = h.toFun x + h.toFun y := h.map_add x y

lemma hom_sub {M N : SMod S} (h : SModHom M N) (x y : M.Carrier) :
    h.toFun (x - y) = h.toFun x - h.toFun y := map_sub h.toAdd x y

lemma hom_zero {M N : SMod S} (h : SModHom M N) : h.toFun 0 = 0 := map_zero h.toAdd

/-- Kernel submodule of a homomorphism. -/
def kerMod {M T : SMod S} (h : SModHom M T) : SMod S where
  Carrier := {x : M.Carrier // h.toFun x = 0}
  zero := ⟨0, hom_zero h⟩
  add := fun x y => ⟨x.1 + y.1, by rw [hom_add, x.2, y.2, add_zero]⟩
  neg := fun x => ⟨-x.1, by
    rw [show h.toFun (-x.1) = -h.toFun x.1 from map_neg h.toAdd x.1, x.2, neg_zero]⟩
  act := fun s x => ⟨M.act s x.1, by rw [h.map_act, x.2]; exact act_zero' T s⟩
  add_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (zero_add a.1)
  add_zero := fun a => Subtype.ext (add_zero a.1)
  add_left_neg := fun a => Subtype.ext (neg_add_cancel a.1)
  add_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
  act_add := fun s x y => Subtype.ext (M.act_add s x.1 y.1)
  add_act := fun s t x => Subtype.ext (M.add_act s t x.1)
  mul_act := fun s t x => Subtype.ext (M.mul_act s t x.1)
  one_act := fun x => Subtype.ext (M.one_act x.1)

def kerProj {X Y T : SMod S} (d : SModHom Y X) (h : SModHom X T)
    (hd : ∀ y, h.toFun (d.toFun y) = 0) : SModHom Y (kerMod h) where
  toFun := fun y => ⟨d.toFun y, hd y⟩
  map_add := fun x y => Subtype.ext (d.map_add x y)
  map_act := fun s x => Subtype.ext (d.map_act s x)

def kerCorestr {Z X T : SMod S} (φ : SModHom Z X) (h : SModHom X T)
    (hφ : ∀ z, h.toFun (φ.toFun z) = 0) : SModHom Z (kerMod h) where
  toFun := fun z => ⟨φ.toFun z, hφ z⟩
  map_add := fun x y => Subtype.ext (φ.map_add x y)
  map_act := fun s x => Subtype.ext (φ.map_act s x)

def liftKer {X Y T : SMod S} (d : SModHom Y X) (h : SModHom X T)
    (hd : ∀ y, h.toFun (d.toFun y) = 0)
    (sec : ∀ x, h.toFun x = T.zero → {y : Y.Carrier // d.toFun y = x})
    {N : SMod S} (P : ProjResolution N) (k : ℕ)
    (φ : SModHom (P.obj k) X) (hφ : ∀ x, h.toFun (φ.toFun x) = 0) :
    {ψ : SModHom (P.obj k) Y // ∀ x, d.toFun (ψ.toFun x) = φ.toFun x} :=
  let r := P.proj k Y (kerMod h) (kerProj d h hd) (fun b => (sec b.1 b.2).1)
    (fun b => Subtype.ext (sec b.1 b.2).2) (kerCorestr φ h hφ)
  ⟨r.1, fun x => congrArg Subtype.val (r.2 x)⟩

def subHom {M N : SMod S} (φ ψ : SModHom M N) : SModHom M N where
  toFun := fun x => φ.toFun x - ψ.toFun x
  map_add := fun x y => by
    show φ.toFun (x + y) - ψ.toFun (x + y) = (φ.toFun x - ψ.toFun x) + (φ.toFun y - ψ.toFun y)
    rw [hom_add, hom_add]; abel
  map_act := fun s x => by
    show _ = N.act s (φ.toFun x - ψ.toFun x)
    rw [act_sub', φ.map_act, ψ.map_act]

end SModLemmas

/-! ### Comparison chain maps -/

section Comparison
variable {S : OMA.S_mo_168056.Ring} {N : SMod S}

structure CMStage (P Q : ProjResolution N) (n : ℕ) where
  a : SModHom (P.obj n) (Q.obj n)
  b : SModHom (P.obj (n + 1)) (Q.obj (n + 1))
  comm : ∀ x, (Q.d n).toFun (b.toFun x) = a.toFun ((P.d n).toFun x)

def cmF0 (P Q : ProjResolution N) :
    {g : SModHom (P.obj 0) (Q.obj 0) // ∀ x, Q.aug.toFun (g.toFun x) = P.aug.toFun x} :=
  P.proj 0 (Q.obj 0) N Q.aug Q.aug_sec Q.aug_sec_eq P.aug

def cmBase (P Q : ProjResolution N) : CMStage P Q 0 :=
  let f1 := liftKer (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec P 1 (SModHom.comp (cmF0 P Q).1 (P.d 0))
    (fun x => by
      show Q.aug.toFun ((cmF0 P Q).1.toFun ((P.d 0).toFun x)) = 0
      rw [(cmF0 P Q).2]; exact P.aug_d0 x)
  ⟨(cmF0 P Q).1, f1.1, f1.2⟩

def cmStep (P Q : ProjResolution N) (n : ℕ) (t : CMStage P Q n) : CMStage P Q (n + 1) :=
  let f2 := liftKer (Q.d (n + 1)) (Q.d n) (Q.d_comp n) (Q.d_sec n) P (n + 2)
    (SModHom.comp t.b (P.d (n + 1)))
    (fun x => by
      show (Q.d n).toFun (t.b.toFun ((P.d (n + 1)).toFun x)) = 0
      rw [t.comm, P.d_comp]; exact hom_zero t.a)
  ⟨t.b, f2.1, f2.2⟩

def cmAux (P Q : ProjResolution N) : (n : ℕ) → CMStage P Q n
  | 0 => cmBase P Q
  | n + 1 => cmStep P Q n (cmAux P Q n)

def cmap (P Q : ProjResolution N) : ChainMap P Q where
  f := fun n => (cmAux P Q n).a
  comm_aug := (cmF0 P Q).2
  comm_d := fun n x => (cmAux P Q n).comm x

structure HStage {P Q : ProjResolution N} (f g : ChainMap P Q) (n : ℕ) where
  a : SModHom (P.obj n) (Q.obj (n + 1))
  b : SModHom (P.obj (n + 1)) (Q.obj (n + 2))
  prop : ∀ x, (f.f (n + 1)).toFun x - (g.f (n + 1)).toFun x =
    (Q.d (n + 1)).toFun (b.toFun x) + a.toFun ((P.d n).toFun x)

def hS0 {P Q : ProjResolution N} (f g : ChainMap P Q) :
    {ψ : SModHom (P.obj 0) (Q.obj 1) //
      ∀ x, (Q.d 0).toFun (ψ.toFun x) = (f.f 0).toFun x - (g.f 0).toFun x} :=
  liftKer (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec P 0 (subHom (f.f 0) (g.f 0))
    (fun x => by
      show Q.aug.toFun ((f.f 0).toFun x - (g.f 0).toFun x) = 0
      rw [hom_sub, f.comm_aug, g.comm_aug, sub_self])

def hBase {P Q : ProjResolution N} (f g : ChainMap P Q) : HStage f g 0 :=
  let s1 := liftKer (Q.d 1) (Q.d 0) (Q.d_comp 0) (Q.d_sec 0) P 1
    (subHom (subHom (f.f 1) (g.f 1)) (SModHom.comp (hS0 f g).1 (P.d 0)))
    (fun x => by
      show (Q.d 0).toFun ((f.f 1).toFun x - (g.f 1).toFun x -
        (hS0 f g).1.toFun ((P.d 0).toFun x)) = 0
      rw [hom_sub, hom_sub, (hS0 f g).2, f.comm_d, g.comm_d, sub_self])
  ⟨(hS0 f g).1, s1.1, fun x => by
    have h := s1.2 x
    change (Q.d 1).toFun (s1.1.toFun x) = (f.f 1).toFun x - (g.f 1).toFun x -
      (hS0 f g).1.toFun ((P.d 0).toFun x) at h
    rw [h]; abel⟩

def hStep {P Q : ProjResolution N} (f g : ChainMap P Q) (n : ℕ) (t : HStage f g n) :
    HStage f g (n + 1) :=
  let s2 := liftKer (Q.d (n + 2)) (Q.d (n + 1)) (Q.d_comp (n + 1)) (Q.d_sec (n + 1)) P (n + 2)
    (subHom (subHom (f.f (n + 2)) (g.f (n + 2))) (SModHom.comp t.b (P.d (n + 1))))
    (fun x => by
      show (Q.d (n + 1)).toFun ((f.f (n + 2)).toFun x - (g.f (n + 2)).toFun x -
        t.b.toFun ((P.d (n + 1)).toFun x)) = 0
      have h := t.prop ((P.d (n + 1)).toFun x)
      rw [P.d_comp] at h
      rw [hom_sub, hom_sub, f.comm_d, g.comm_d, h]
      erw [hom_zero t.a]
      simp)
  ⟨t.b, s2.1, fun x => by
    have h := s2.2 x
    change (Q.d (n + 2)).toFun (s2.1.toFun x) = (f.f (n + 2)).toFun x - (g.f (n + 2)).toFun x -
      t.b.toFun ((P.d (n + 1)).toFun x) at h
    rw [h]; abel⟩

def hAux {P Q : ProjResolution N} (f g : ChainMap P Q) : (n : ℕ) → HStage f g n
  | 0 => hBase f g
  | n + 1 => hStep f g n (hAux f g n)

def htpy {P Q : ProjResolution N} (f g : ChainMap P Q) : ChainHomotopy f g where
  s := fun n => (hAux f g n).a
  htpy_zero := fun x => ((hS0 f g).2 x).symm
  htpy_succ := fun n x => (hAux f g n).prop x

end Comparison

/-! ### Ext invariance -/

section ExtInv
variable {S : OMA.S_mo_168056.Ring} {N : SMod S}

lemma induced_comp {P Q R : ProjResolution N} (f : ChainMap P Q) (g : ChainMap Q R)
    (M : SMod S) (n : ℕ) (q : ResExt R M n) :
    inducedExtMap f M n (inducedExtMap g M n q) = inducedExtMap (ChainMap.comp g f) M n q := by
  induction q using Quot.ind
  rfl

lemma induced_htpy_id {P : ProjResolution N} (c : ChainMap P P)
    (H : ChainHomotopy c (ChainMap.id P)) (M : SMod S) (n : ℕ) (q : ResExt P M n) :
    inducedExtMap c M n q = q := by
  induction q using Quot.ind with
  | mk φ =>
  show Quot.mk _ (pullCocycle c M n φ) = Quot.mk _ φ
  apply Quot.sound
  cases n with
  | zero =>
    intro x
    show φ.1.toFun ((c.f 0).toFun x) = φ.1.toFun x
    have h := H.htpy_zero x
    change (c.f 0).toFun x - x = (P.d 0).toFun ((H.s 0).toFun x) at h
    have h2 : φ.1.toFun ((c.f 0).toFun x - x) = 0 := by rw [h]; exact φ.2 _
    rw [hom_sub] at h2
    exact sub_eq_zero.mp h2
  | succ k =>
    refine ⟨SModHom.comp φ.1 (H.s k), fun x => ?_⟩
    show M.sub (φ.1.toFun ((c.f (k + 1)).toFun x)) (φ.1.toFun x) =
      φ.1.toFun ((H.s k).toFun ((P.d k).toFun x))
    have h := H.htpy_succ k x
    change (c.f (k + 1)).toFun x - x = (P.d (k + 1)).toFun ((H.s (k + 1)).toFun x) +
      (H.s k).toFun ((P.d k).toFun x) at h
    rw [smod_sub, ← hom_sub, h, hom_add]
    erw [φ.2 _]
    exact zero_add _

end ExtInv

/-! ### Bimodule group structure -/

instance Bimod.instZero {A : OMA.S_mo_168056.Ring} (M : Bimod A) : Zero M.Carrier := ⟨M.zero⟩
instance Bimod.instAdd {A : OMA.S_mo_168056.Ring} (M : Bimod A) : Add M.Carrier := ⟨M.add⟩
instance Bimod.instNeg {A : OMA.S_mo_168056.Ring} (M : Bimod A) : Neg M.Carrier := ⟨M.neg⟩

instance Bimod.instACG {A : OMA.S_mo_168056.Ring} (M : Bimod A) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

section BimodLemmas
variable {A : OMA.S_mo_168056.Ring} (M : Bimod A)

lemma bm_add (x y : M.Carrier) : M.add x y = x + y := rfl
lemma bm_zero : M.zero = (0 : M.Carrier) := rfl
lemma bm_neg (x : M.Carrier) : M.neg x = -x := rfl
lemma bm_sub (x y : M.Carrier) : M.sub x y = x - y := (sub_eq_add_neg x y).symm

def lHom (a : A.Carrier) : M.Carrier →+ M.Carrier := AddMonoidHom.mk' (M.lact a) (M.lact_add a)
def rHom (a : A.Carrier) : M.Carrier →+ M.Carrier :=
  AddMonoidHom.mk' (fun x => M.ract x a) (fun x y => M.ract_add x y a)

lemma lact_sub' (a : A.Carrier) (x y : M.Carrier) : M.lact a (x - y) = M.lact a x - M.lact a y :=
  map_sub (lHom M a) x y
lemma ract_sub' (a : A.Carrier) (x y : M.Carrier) : M.ract (x - y) a = M.ract x a - M.ract y a :=
  map_sub (rHom M a) x y
lemma lact_neg' (a : A.Carrier) (x : M.Carrier) : M.lact a (-x) = -M.lact a x :=
  map_neg (lHom M a) x
lemma ract_neg' (a : A.Carrier) (x : M.Carrier) : M.ract (-x) a = -M.ract x a :=
  map_neg (rHom M a) x
lemma lact_zero' (a : A.Carrier) : M.lact a 0 = 0 := map_zero (lHom M a)
lemma ract_zero' (a : A.Carrier) : M.ract 0 a = 0 := map_zero (rHom M a)
lemma lact_add' (a : A.Carrier) (x y : M.Carrier) : M.lact a (x + y) = M.lact a x + M.lact a y :=
  M.lact_add a x y
lemma ract_add' (a : A.Carrier) (x y : M.Carrier) : M.ract (x + y) a = M.ract x a + M.ract y a :=
  M.ract_add x y a

lemma hochD0_apply (m : M.Carrier) (a : A.Carrier) :
    (hochD0 M m).toFun a = M.lact a m - M.ract m a := bm_sub M _ _

lemma d1d0 (m : M.Carrier) (a b : A.Carrier) : hochD1 M (hochD0 M m) a b = M.zero := by
  unfold hochD1
  rw [hochD0_apply, hochD0_apply, hochD0_apply, bm_sub, bm_add, bm_zero, lact_sub', ract_sub',
    M.mul_lact, M.mul_ract, M.bimod_assoc]
  abel

lemma cohom1_equiv : Equivalence (HochCohom1 M) where
  refl f := ⟨0, fun a => by rw [hochD0_apply, bm_sub, lact_zero', ract_zero', sub_self, sub_self]⟩
  symm := by
    rintro f g ⟨m, hm⟩
    refine ⟨-m, fun a => ?_⟩
    have h := hm a
    rw [hochD0_apply, bm_sub] at h
    rw [hochD0_apply, bm_sub, lact_neg', ract_neg', ← neg_sub, h]
    abel
  trans := by
    rintro f g k ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun a => ?_⟩
    have h := hm a
    have h' := hm' a
    rw [hochD0_apply, bm_sub] at h h'
    rw [hochD0_apply, bm_sub, lact_add', ract_add']
    rw [show f.1.toFun a - k.1.toFun a = (f.1.toFun a - g.1.toFun a) + (g.1.toFun a - k.1.toFun a)
      by abel, h, h']
    abel

def cocycToDer (φ : HochCocycle1 M) : OMA.S_mo_168056.Derivation M where
  toFun := φ.1.toFun
  map_add := φ.1.map_add
  leibniz := fun a b => by
    have h := φ.2 a b
    unfold hochD1 at h
    rw [bm_sub, bm_add] at h
    have key : ∀ x y z : M.Carrier, x - y + z = 0 → y = x + z := fun x y z hh => by
      rw [← sub_eq_zero, ← neg_eq_zero, ← hh]; abel
    rw [bm_add]
    exact key _ _ _ h

lemma outDer_bij : Function.Bijective (outDerToHH1 M) := by
  constructor
  · intro x y hxy
    induction x using Quot.ind with
    | mk d1 =>
    induction y using Quot.ind with
    | mk d2 =>
    apply Quot.sound
    have h := (cohom1_equiv M).eqvGen_iff.mp (Quot.eqvGen_exact hxy)
    exact h
  · intro q
    induction q using Quot.ind with
    | mk φ =>
    exact ⟨Quot.mk _ (cocycToDer M φ), rfl⟩

lemma hh0_bij : Function.Bijective (hh0ToInv M) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h' : x = y := congrArg Subtype.val hxy
    subst h'
    rfl
  · rintro ⟨m, hm⟩
    refine ⟨⟨m, fun a => ?_⟩, rfl⟩
    rw [hochD0_apply, hm, sub_self]
    rfl

end BimodLemmas

/-! ### Dual number witnesses -/

lemma eps_ne :
    outDerToHH1 dualNumBimod (Quot.mk _ epsDer) ≠ outDerToHH1 dualNumBimod (Quot.mk _ zeroEpsDer) := by
  intro hxy
  obtain ⟨m, hm⟩ := (cohom1_equiv dualNumBimod).eqvGen_iff.mp (Quot.eqvGen_exact hxy)
  have h := hm (0, 1)
  have h2 := congrArg Prod.snd h
  simp [hochD0, Bimod.sub, derToCocycle1, epsDer, zeroEpsDer] at h2

lemma no_section : ¬ ∃ s : dualNumBimod.Carrier → dualNumEnvBimod.Carrier,
          (∀ a x, s (dualNumBimod.lact a x) = dualNumEnvBimod.lact a (s x)) ∧
          (∀ x b, s (dualNumBimod.ract x b) = dualNumEnvBimod.ract (s x) b) ∧
          (∀ x, dualNumMult (s x) = x) := by
  rintro ⟨s, hl, hr, hm⟩
  have h1 := hl (0, 1) (1, 0)
  have h2 := hr (1, 0) (0, 1)
  have h3 := hm (1, 0)
  have e1 : dualNumBimod.lact (0, 1) (1, 0) = ((0 : Int), (1 : Int)) := by
    simp [dualNumBimod]
  have e2 : dualNumBimod.ract (1, 0) (0, 1) = ((0 : Int), (1 : Int)) := by
    simp [dualNumBimod]
  rw [e1] at h1
  rw [e2, h1] at h2
  generalize s (1, 0) = u at h2 h3
  have h4 := congrArg (fun p => p.2.1) h2
  simp at h4
  simp [dualNumMult] at h3
  omega

theorem solution' : type_of% @OMA.S_mo_168056.main := by
  refine ⟨?_, ?_, ?_, eps_ne, no_section⟩
  · intro S N P Q
    exact ⟨cmap P Q, cmap Q P, ⟨htpy _ _⟩, ⟨htpy _ _⟩⟩
  · intro S N P Q M
    refine ⟨cmap P Q, fun n => ?_⟩
    refine ⟨{ toFun := inducedExtMap (cmap P Q) M n
              invFun := inducedExtMap (cmap Q P) M n
              left_inv := fun q => ?_
              right_inv := fun q => ?_ }, fun q => rfl⟩
    · rw [induced_comp]
      exact induced_htpy_id _ (htpy _ _) M n q
    · rw [induced_comp]
      exact induced_htpy_id _ (htpy _ _) M n q
  · intro A M
    exact ⟨d1d0 M, ⟨Equiv.ofBijective _ (hh0_bij M), fun _ => rfl⟩,
      ⟨Equiv.ofBijective _ (outDer_bij M), fun _ => rfl⟩⟩

end OMA.S_mo_168056

theorem OMA.solution : type_of% @OMA.S_mo_168056.main := OMA.S_mo_168056.solution'
