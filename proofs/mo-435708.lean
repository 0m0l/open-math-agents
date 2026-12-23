import OMAStatements.S_mo_435708
import Mathlib

-- Problem: mo-435708
-- Upstream: https://mathoverflow.net/questions/435708
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435708
open OMA.S_mo_435708
variable {k A B R : Type} {K : FieldStruct k} {V : VecStruct K A} {W : VecStruct K B}

lemma uniq (V : VecStruct K A) {x y : A} (h : V.add x y = V.zero) : x = V.neg y := by
  have t := congrArg (fun z => V.add z (V.neg y)) h
  change V.add (V.add x y) (V.neg y) = V.add V.zero (V.neg y) at t
  rw [V.add_assoc, V.add_comm y, V.neg_add_cancel, V.add_comm, V.zero_add, V.zero_add] at t
  exact t

lemma mz (f : LinMap V W) : f.toFun V.zero = W.zero := by
  have h := f.map_add V.zero V.zero
  rw [V.zero_add] at h
  have t := congrArg (W.add (W.neg (f.toFun V.zero))) h
  rw [← W.add_assoc, W.neg_add_cancel, W.zero_add] at t
  exact t.symm

lemma sz (V : VecStruct K A) (c : k) : V.smul c V.zero = V.zero := by
  have h := V.smul_add c V.zero V.zero
  rw [V.zero_add] at h
  have t := congrArg (V.add (V.neg (V.smul c V.zero))) h
  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at t
  exact t.symm

def sub (S : OMA.S_mo_435708.Subspace V) : VecStruct K {x // S.mem x} where
  add x y := ⟨_, S.add_mem x.property y.property⟩
  zero := ⟨_, S.zero_mem⟩
  smul c x := ⟨_, S.smul_mem c x.property⟩
  neg x := ⟨_, S.smul_mem (K.neg K.one) x.property⟩
  add_assoc x y z := Subtype.ext (V.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (V.zero_add x.val)
  add_comm x y := Subtype.ext (V.add_comm x.val y.val)
  neg_add_cancel x := by
    apply Subtype.ext
    change V.add (V.smul (K.neg K.one) x.val) x.val = V.zero
    have h := V.add_smul (K.neg K.one) K.one x.val
    rw [K.neg_add_cancel, V.one_smul] at h
    rw [← h]
    exact mz (V := selfVec K) (W := V) ⟨fun c => V.smul c x.val,
      fun a b => V.add_smul a b _, fun a b => V.mul_smul a b _⟩
  smul_add c x y := Subtype.ext (V.smul_add c x.val y.val)
  add_smul a b x := Subtype.ext (V.add_smul a b x.val)
  mul_smul a b x := Subtype.ext (V.mul_smul a b x.val)
  one_smul x := Subtype.ext (V.one_smul x.val)

def inc (S : OMA.S_mo_435708.Subspace V) : LinMap (sub S) V :=
  ⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩

open StarVertex StarArrow
variable (E F : KlyachkoObj K R)
def sp : StarVertex R → Type
  | center => E.V
  | arm r i => {x // (E.filt r i).mem x}

def vs : ∀ v, VecStruct K (sp E v)
  | center => E.vStruct
  | arm r i => sub (E.filt r i)

def rep : StarRep K R where
  space := sp E
  vStruct := vs E
  arr := by
    intro u v a
    cases a with
    | step r i => exact ⟨fun x => ⟨x.val, E.decreasing r i _ x.property⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩
    | toCenter r i => exact inc (E.filt r i)
  comm := fun _ _ _ => rfl

variable {E F}
def liftH (f : KlyachkoHom E F) : StarRepHom (rep E) (rep F) where
  app := by
    intro v
    cases v with
    | center => exact f.lin
    | arm r i => exact ⟨fun x => ⟨_, f.preserves r i _ x.property⟩,
        fun x y => Subtype.ext (f.lin.map_add x.val y.val),
        fun c x => Subtype.ext (f.lin.map_smul c x.val)⟩
  nat := by intro u v a x; cases a <;> rfl

def down (g : StarRepHom (rep E) (rep F)) : KlyachkoHom E F where
  lin := g.app center
  preserves r i x h := by
    have t := g.nat (toCenter r i) ⟨x,h⟩
    change (F.filt r i).mem ((g.app center).toFun ((rep E).arr (toCenter r i) |>.toFun ⟨x,h⟩))
    rw [t]
    exact ((g.app (arm r i)).toFun ⟨x,h⟩).property

def filtObj (M : StarRep K R) : KlyachkoObj K R where
  V := M.space center
  vStruct := M.vStruct center
  filt r i :=
    let f := M.arr (toCenter r i)
    { mem := fun y => ∃ x, f.toFun x = y
      zero_mem := ⟨_, mz f⟩
      add_mem := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨_, f.map_add x y⟩
      smul_mem := by
        rintro c _ ⟨x,rfl⟩
        exact ⟨_, f.map_smul c x⟩ }
  decreasing := by
    rintro r i _ ⟨x,rfl⟩
    exact ⟨_, M.comm r i x⟩

def etaH (M : StarRep K R) : StarRepHom M (rep (filtObj M)) where
  app := by
    intro v
    cases v with
    | center => exact ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
    | arm r i =>
      let f := M.arr (toCenter r i)
      exact ⟨fun x => ⟨f.toFun x,x,rfl⟩, fun x y => Subtype.ext (f.map_add x y),
        fun c x => Subtype.ext (f.map_smul c x)⟩
  nat := by
    intro u v a x
    cases a with
    | step r i => exact Subtype.ext (M.comm r i x)
    | toCenter => rfl

def pairV (V : VecStruct K A) (W : VecStruct K B) : VecStruct K (A × B) where
  add x y := (V.add x.1 y.1, W.add x.2 y.2)
  zero := (V.zero,W.zero)
  neg x := (V.neg x.1,W.neg x.2)
  smul c x := (V.smul c x.1,W.smul c x.2)
  add_assoc x y z := Prod.ext (V.add_assoc x.1 y.1 z.1) (W.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (V.zero_add x.1) (W.zero_add x.2)
  add_comm x y := Prod.ext (V.add_comm x.1 y.1) (W.add_comm x.2 y.2)
  neg_add_cancel x := Prod.ext (V.neg_add_cancel x.1) (W.neg_add_cancel x.2)
  smul_add c x y := Prod.ext (V.smul_add c x.1 y.1) (W.smul_add c x.2 y.2)
  add_smul a b x := Prod.ext (V.add_smul a b x.1) (W.add_smul a b x.2)
  mul_smul a b x := Prod.ext (V.mul_smul a b x.1) (W.mul_smul a b x.2)
  one_smul x := Prod.ext (V.one_smul x.1) (W.one_smul x.2)

variable {C : Type} {U : VecStruct K C}
def compL (g : LinMap W U) (f : LinMap V W) : LinMap V U :=
  ⟨fun x => g.toFun (f.toFun x), by intros; rw [f.map_add, g.map_add],
    by intros; rw [f.map_smul, g.map_smul]⟩

def plusL (f g : LinMap V W) : LinMap V W where
  toFun x := W.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add, W.add_assoc, W.add_assoc, ← W.add_assoc (f.toFun y),
      W.add_comm (f.toFun y), W.add_assoc]
  map_smul c x := by rw [f.map_smul, g.map_smul, W.smul_add]

def kerS (f : LinMap V W) : OMA.S_mo_435708.Subspace V where
  mem x := f.toFun x = W.zero
  zero_mem := mz f
  add_mem := by intro x y h j; rw [f.map_add,h,j,W.zero_add]
  smul_mem := by intro c x h; rw [f.map_smul,h,sz]

def fstL (V : VecStruct K A) (W : VecStruct K B) : LinMap (pairV V W) V :=
  ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
def sndL (V : VecStruct K A) (W : VecStruct K B) : LinMap (pairV V W) W :=
  ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩

def tau (M : D4Rep K) : D4Rep K :=
  let p := fstL M.s1 (pairV M.s2 M.s3)
  let q := sndL M.s1 (pairV M.s2 M.s3)
  let r := compL (fstL M.s2 M.s3) q
  let s := compL (sndL M.s2 M.s3) q
  let D := kerS (plusL (plusL (compL M.f1 p) (compL M.f2 r)) (compL M.f3 s))
  let X := kerS (compL p (inc D))
  let Y := kerS (compL r (inc D))
  let Z := kerS (compL s (inc D))
  ⟨D4TauV0 M,D4TauV1 M,D4TauV2 M,D4TauV3 M,sub D,sub X,sub Y,sub Z,inc X,inc Y,inc Z⟩

noncomputable def invL (f : LinMap V W) (h : Function.Bijective f.toFun) : LinMap W V := by
  let g := Function.surjInv h.2
  have t : ∀ y, f.toFun (g y) = y := Function.surjInv_eq h.2
  exact ⟨g, by intros; apply h.1; rw [t,f.map_add,t,t],
    by intros; apply h.1; rw [t,f.map_smul,t]⟩

lemma ri (f : LinMap V W) (h : Function.Bijective f.toFun) (y : B) :
    f.toFun ((invL f h).toFun y) = y := Function.surjInv_eq h.2 y

lemma li (f : LinMap V W) (h : Function.Bijective f.toFun) (x : A) :
    (invL f h).toFun (f.toFun x) = x := h.1 (ri f h _)

lemma makeIso {M N : D4Rep K} (f : D4Hom (tau M) N)
    (h : Function.Bijective f.g0.toFun)
    (s1 : Function.Surjective f.g1.toFun)
    (s2 : Function.Surjective f.g2.toFun)
    (s3 : Function.Surjective f.g3.toFun) : Nonempty (D4Iso (tau M) N) := by
  have b1 : Function.Bijective f.g1.toFun := by
    refine ⟨?_,s1⟩
    intro x y e
    apply Subtype.ext
    apply h.1
    exact (f.comm1 x).trans ((congrArg N.f1.toFun e).trans (f.comm1 y).symm)
  have b2 : Function.Bijective f.g2.toFun := by
    refine ⟨?_,s2⟩
    intro x y e
    apply Subtype.ext
    apply h.1
    exact (f.comm2 x).trans ((congrArg N.f2.toFun e).trans (f.comm2 y).symm)
  have b3 : Function.Bijective f.g3.toFun := by
    refine ⟨?_,s3⟩
    intro x y e
    apply Subtype.ext
    apply h.1
    exact (f.comm3 x).trans ((congrArg N.f3.toFun e).trans (f.comm3 y).symm)
  refine ⟨f, ⟨invL _ h, invL _ b1, invL _ b2, invL _ b3, ?_, ?_, ?_⟩,
    li _ h, li _ b1, li _ b2, li _ b3, ri _ h, ri _ b1, ri _ b2, ri _ b3⟩
  · intro x; apply h.1; rw [ri,f.comm1,ri]
  · intro x; apply h.1; rw [ri,f.comm2,ri]
  · intro x; apply h.1; rw [ri,f.comm3,ri]

variable (K : FieldStruct k)
lemma nn (x : k) : K.neg (K.neg x) = x :=
  (uniq (selfVec K) (x := x) (y := K.neg x) (by
    change K.add x (K.neg x) = K.zero
    rw [K.add_comm,K.neg_add_cancel])).symm

lemma az (x : k) : K.add x K.zero = x := (K.add_comm _ _).trans (K.zero_add _)

lemma cancel (x : k) : K.add x (K.neg x) = K.zero :=
  (K.add_comm _ _).trans (K.neg_add_cancel _)

lemma negA (x y : k) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  symm
  apply uniq (selfVec K)
  change K.add (K.add (K.neg x) (K.neg y)) (K.add x y) = K.zero
  rw [K.add_assoc, ← K.add_assoc (K.neg y), K.add_comm (K.neg y) x,
    K.add_assoc x, K.neg_add_cancel, az, K.neg_add_cancel]

lemma negM (c x : k) : K.neg (K.mul c x) = K.mul c (K.neg x) := by
  symm
  apply uniq (selfVec K)
  change K.add (K.mul c (K.neg x)) (K.mul c x) = K.zero
  rw [← K.left_distrib,K.neg_add_cancel]
  exact sz (selfVec K) c

def projH : D4Hom (tau (d4O1 K)) (d4T K) where
  g0 := ⟨fun x => (x.val.2.1,K.neg x.val.1),
    fun _ _ => Prod.ext rfl (negA K _ _), fun _ _ => Prod.ext rfl (negM K _ _)⟩
  g1 := ⟨fun x => x.val.val.2.1, fun _ _ => rfl, fun _ _ => rfl⟩
  g2 := ⟨fun x => K.neg x.val.val.1, fun _ _ => negA K _ _, fun _ _ => negM K _ _⟩
  g3 := ⟨fun x => x.val.val.2.1, fun _ _ => rfl, fun _ _ => rfl⟩
  comm1 := by
    rintro ⟨⟨⟨a,b,c⟩,_⟩,h⟩
    change a = K.zero at h
    change (b,K.neg a) = (b,K.zero)
    rw [h, ← K.zero_add (K.neg K.zero), K.add_comm, K.neg_add_cancel]
  comm2 := fun x => Prod.ext x.property rfl
  comm3 := by
    rintro ⟨⟨⟨a,b,c⟩,e⟩,h⟩
    change c = K.zero at h
    change K.add (K.add a b) c = K.zero at e
    erw [h,az,K.add_comm] at e
    exact Prod.ext rfl (uniq (selfVec K) (x := b) (y := a) e).symm

lemma orbit1 : Nonempty (D4Iso (tau (d4O1 K)) (d4T K)) := by
  apply makeIso (projH K)
  · constructor
    · rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨d,e,f⟩,j⟩ t
      change (b,K.neg a) = (e,K.neg d) at t
      obtain ⟨rfl,u⟩ := Prod.mk.inj t
      have v := congrArg K.neg u
      erw [nn,nn] at v
      subst d
      have p := uniq (selfVec K) (x := K.add a b) (y := c) h
      have q := uniq (selfVec K) (x := K.add a b) (y := f) j
      have w : K.neg c = K.neg f := p.symm.trans q
      have z := congrArg K.neg w
      erw [nn,nn] at z
      subst f
      rfl
    · rintro ⟨x,y⟩
      exact ⟨⟨(K.neg y,x,K.neg (K.add (K.neg y) x)),cancel K _⟩,Prod.ext rfl (nn K y)⟩
  · intro x
    exact ⟨⟨⟨(K.zero,x,K.neg (K.add K.zero x)),cancel K _⟩,rfl⟩,rfl⟩
  · intro x
    exact ⟨⟨⟨(K.neg x,K.zero,K.neg (K.add (K.neg x) K.zero)),cancel K _⟩,rfl⟩,nn K x⟩
  · intro x
    exact ⟨⟨⟨(K.neg x,x,K.zero),by
      change K.add (K.add (K.neg x) x) K.zero = K.zero
      erw [az,K.neg_add_cancel]⟩,rfl⟩,rfl⟩

lemma coords (x : D4TauV0 (d4T K)) :
    x.val.1 = K.neg x.val.2.2 ∧ x.val.2.1 = K.neg x.val.2.2 := by
  obtain ⟨⟨a,b,c⟩,h⟩ := x
  change (K.add (K.add a K.zero) c,K.add (K.add K.zero b) c) = (K.zero,K.zero) at h
  erw [az,K.zero_add] at h
  exact ⟨uniq (selfVec K) (x := a) (y := c) (Prod.mk.inj h).1,
    uniq (selfVec K) (x := b) (y := c) (Prod.mk.inj h).2⟩

lemma nz (x : k) (h : x = K.zero) (y : k) (e : x = K.neg y) : y = K.zero := by
  subst x
  have t := congrArg K.neg e
  rw [nn] at t
  exact t.symm.trans ((K.zero_add _).symm.trans ((K.add_comm _ _).trans (K.neg_add_cancel _)))

def projT : D4Hom (tau (d4T K)) (d4O K) where
  g0 := ⟨fun x => x.val.2.2, fun _ _ => rfl, fun _ _ => rfl⟩
  g1 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  g2 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  g3 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  comm1 x := nz K _ x.property _ (coords K x.val).1
  comm2 x := nz K _ x.property _ (coords K x.val).2
  comm3 x := x.property

lemma orbitT : Nonempty (D4Iso (tau (d4T K)) (d4O K)) := by
  apply makeIso (projT K)
  · constructor
    · intro x y h
      change x.val.2.2 = y.val.2.2 at h
      have t := congrArg K.neg h
      exact Subtype.ext (Prod.ext ((coords K x).1.trans (t.trans (coords K y).1.symm))
        (Prod.ext ((coords K x).2.trans (t.trans (coords K y).2.symm)) h))
    · intro x
      refine ⟨⟨(K.neg x,K.neg x,x),?_⟩,rfl⟩
      change (K.add (K.add (K.neg x) K.zero) x,K.add (K.add K.zero (K.neg x)) x) = (K.zero,K.zero)
      erw [az,K.zero_add,K.neg_add_cancel]
  · exact fun _ => ⟨(tau (d4T K)).s1.zero,rfl⟩
  · exact fun _ => ⟨(tau (d4T K)).s2.zero,rfl⟩
  · exact fun _ => ⟨(tau (d4T K)).s3.zero,rfl⟩

def projO : D4Hom (tau (d4O K)) (d4Zero K) where
  g0 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  g1 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  g2 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  g3 := ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  comm1 _ := rfl
  comm2 _ := rfl
  comm3 _ := rfl

lemma orbitO : Nonempty (D4Iso (tau (d4O K)) (d4Zero K)) := by
  apply makeIso (projO K)
  · exact ⟨fun _ _ _ => Subtype.ext (Prod.ext (by exact Unit.ext _ _) (Prod.ext (by exact Unit.ext _ _) (by exact Unit.ext _ _))), fun _ => ⟨(tau (d4O K)).s0.zero,rfl⟩⟩
  · exact fun _ => ⟨(tau (d4O K)).s1.zero,rfl⟩
  · exact fun _ => ⟨(tau (d4O K)).s2.zero,rfl⟩
  · exact fun _ => ⟨(tau (d4O K)).s3.zero,rfl⟩

lemma scalar (f : LinMap (selfVec K) (selfVec K)) (x : k) :
    f.toFun x = K.mul (f.toFun K.one) x := by
  have t : f.toFun (K.mul x K.one) = K.mul x (f.toFun K.one) := f.map_smul x K.one
  rw [K.mul_comm x K.one,K.one_mul,K.mul_comm] at t
  exact t

lemma brickT : IsD4Brick (d4T K) := by
  intro f
  have split (x y : k) : f.g0.toFun (x,y) = (f.g1.toFun x,f.g2.toFun y) := by
    have t := f.g0.map_add ((d4T K).f1.toFun x) ((d4T K).f2.toFun y)
    erw [f.comm1,f.comm2] at t
    change f.g0.toFun (K.add x K.zero,K.add K.zero y) =
      (K.add (f.g1.toFun x) K.zero,K.add K.zero (f.g2.toFun y)) at t
    erw [az,K.zero_add,az,K.zero_add] at t
    exact t
  have diag (x : k) : (f.g1.toFun x,f.g2.toFun x) = (f.g3.toFun x,f.g3.toFun x) :=
    (split x x).symm.trans (f.comm3 x)
  have a (x : k) := (Prod.mk.inj (diag x)).1.trans (scalar K f.g3 x)
  have b (x : k) := (Prod.mk.inj (diag x)).2.trans (scalar K f.g3 x)
  exact ⟨_, fun x => (split x.1 x.2).trans (Prod.ext (a _) (b _)),a,b,scalar K f.g3⟩

lemma transfer {M N P : D4Rep K} (e : Nonempty (D4Iso N P))
    (h : ∀ g : D4Hom M P, IsZeroD4Hom g) (f : D4Hom M N) : IsZeroD4Hom f := by
  obtain ⟨i⟩ := e
  let g : D4Hom M P :=
    { g0 := compL i.toHom.g0 f.g0
      g1 := compL i.toHom.g1 f.g1
      g2 := compL i.toHom.g2 f.g2
      g3 := compL i.toHom.g3 f.g3
      comm1 x := (congrArg i.toHom.g0.toFun (f.comm1 x)).trans (i.toHom.comm1 _)
      comm2 x := (congrArg i.toHom.g0.toFun (f.comm2 x)).trans (i.toHom.comm2 _)
      comm3 x := (congrArg i.toHom.g0.toFun (f.comm3 x)).trans (i.toHom.comm3 _) }
  obtain ⟨a,b,c,d⟩ := h g
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    exact (i.left0 _).symm.trans ((congrArg i.invHom.g0.toFun (a x)).trans (mz _))
  · intro x
    exact (i.left1 _).symm.trans ((congrArg i.invHom.g1.toFun (b x)).trans (mz _))
  · intro x
    exact (i.left2 _).symm.trans ((congrArg i.invHom.g2.toFun (c x)).trans (mz _))
  · intro x
    exact (i.left3 _).symm.trans ((congrArg i.invHom.g3.toFun (d x)).trans (mz _))

lemma rigidT : ∀ f : D4Hom (d4T K) (tau (d4T K)), IsZeroD4Hom f := by
  apply transfer K (orbitT K)
  intro g
  refine ⟨?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  rintro ⟨x,y⟩
  have t := g.g0.map_add ((d4T K).f1.toFun x) ((d4T K).f2.toFun y)
  erw [g.comm1,g.comm2] at t
  change g.g0.toFun (K.add x K.zero,K.add K.zero y) = K.add K.zero K.zero at t
  erw [az,K.zero_add,K.zero_add] at t
  exact t

lemma rigid1 : ∀ f : D4Hom (d4O1 K) (tau (d4O1 K)), IsZeroD4Hom f := by
  apply transfer K (orbit1 K)
  intro g
  have z (x : k) : g.g0.toFun x = (K.zero,K.zero) :=
    by
      have a := congrArg Prod.fst (g.comm2 x)
      have b := congrArg Prod.snd (g.comm1 x)
      exact Prod.ext a b
  exact ⟨z,fun x => congrArg Prod.fst ((g.comm1 x).symm.trans (z x)),
    fun x => congrArg Prod.snd ((g.comm2 x).symm.trans (z x)),
    fun x => congrArg Prod.fst ((g.comm3 x).symm.trans (z x))⟩

end OMA.Aux_mo_435708

open OMA.Aux_mo_435708 OMA.S_mo_435708

theorem OMA.solution : type_of% @OMA.S_mo_435708.main := by
  constructor
  · intro k K R
    refine ⟨rep,?_,?_,?_⟩
    · intro E u v a x y h
      cases a with
      | step =>
        have e := congrArg Subtype.val h
        exact Subtype.ext e
      | toCenter => exact Subtype.ext h
    · intro E F
      refine ⟨liftH,down,fun _ _ => rfl,?_⟩
      intro g v x
      cases v with
      | center => rfl
      | arm r i => exact Subtype.ext (g.nat (.toCenter r i) x)
    · intro M h
      refine ⟨filtObj M,etaH M,?_⟩
      intro v
      cases v with
      | center => exact ⟨fun _ _ e => e,fun y => ⟨y,rfl⟩⟩
      | arm r i =>
        refine ⟨fun x y e => h (.toCenter r i) x y (congrArg Subtype.val e),?_⟩
        rintro ⟨_,x,rfl⟩
        exact ⟨x,rfl⟩
  · intro k K
    refine ⟨tau,?_,orbit1 K,orbitT K,orbitO K,?_,brickT K,?_,?_,rigidT K,rigid1 K,
      by decide,by decide,by decide⟩
    · intro M
      exact ⟨id,id,id,id,id,id,id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
        fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · intro f
      exact ⟨_,scalar K f.g0,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · intro f
      exact ⟨_,scalar K f.g0,fun x => (f.comm1 x).symm.trans (scalar K f.g0 x),
        fun x => (f.comm2 x).symm.trans (scalar K f.g0 x),
        fun x => (f.comm3 x).symm.trans (scalar K f.g0 x)⟩
    · apply transfer K (orbitO K)
      exact fun _ => ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
