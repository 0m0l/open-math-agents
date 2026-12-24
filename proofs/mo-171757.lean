import OMAStatements.S_mo_171757
import Mathlib

-- Problem: mo-171757
-- Upstream: https://mathoverflow.net/questions/171757
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_171757
open OMA.S_mo_171757

local instance (G : AbGrp) : Zero G.carrier := ⟨G.zero⟩
local instance (G : AbGrp) : Add G.carrier := ⟨G.add⟩
local instance (G : AbGrp) : Neg G.carrier := ⟨G.neg⟩
instance grp (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec

variable {G H : AbGrp}

lemma nz (A : AbGrp) : A.neg A.zero = A.zero := neg_zero (G := A.carrier)
lemma nn (A : AbGrp) (x : A.carrier) : A.neg (A.neg x) = x := neg_neg x
lemma na (A : AbGrp) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := neg_add x y
lemma mix (A : AbGrp) (x y z w : A.carrier) :
    A.add (A.add x y) (A.add z w) = A.add (A.add x z) (A.add y w) :=
  add_add_add_comm x y z w
lemma diff (A : AbGrp) (x y : A.carrier) :
    A.add x (A.neg (A.add x y)) = A.neg y := by
  change x + -(x + y) = -y
  abel

structure Compat (G : AbGrp) (R : G.carrier → G.carrier → Prop) : Prop where
  refl : ∀ x, R x x
  plus : ∀ {x y z w}, R x y → R z w → R (G.add x z) (G.add y w)
  neg : ∀ {x y}, R x y → R (G.neg x) (G.neg y)

variable {R : G.carrier → G.carrier → Prop} {S : H.carrier → H.carrier → Prop}

lemma recover (c : Compat G R) {x y : G.carrier}
    (h : Quot.mk R x = Quot.mk R y) : R x y := by
  have tr : ∀ {a b d}, R a b → R b d → R a d := by
    intro a b d hab hbd
    have e := c.plus (c.plus hab (c.refl (G.neg b))) hbd
    have e₁ : G.add (G.add a (G.neg b)) b = a := by rw [G.add_assoc, G.add_left_neg, G.add_zero]
    have e₂ : G.add b (G.neg b) = G.zero := add_neg_cancel b
    rwa [e₁, e₂, G.zero_add] at e
  have sy : ∀ {a b}, R a b → R b a := by
    intro a b hab
    have e := c.plus (c.neg hab) (c.refl (G.add a b))
    have ea : G.add (G.neg a) (G.add a b) = b := neg_add_cancel_left a b
    rwa [ea, G.add_comm a b, ← G.add_assoc, G.add_left_neg, G.zero_add] at e
  exact @Quotient.exact _ ⟨R, c.refl, sy, tr⟩ x y h

def qgrp (c : Compat G R) : AbGrp where
  carrier := Quot R
  zero := Quot.mk R G.zero
  add := Quot.lift (fun x => Quot.lift (fun y => Quot.mk R (G.add x y))
    (fun _ _ h => Quot.sound (c.plus (c.refl x) h)))
    (fun _ _ h => funext (fun z => Quot.inductionOn z fun w =>
      Quot.sound (c.plus h (c.refl w))))
  neg := Quot.lift (fun x => Quot.mk R (G.neg x)) (fun _ _ h => Quot.sound (c.neg h))
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact congrArg (Quot.mk R) (G.add_assoc x y z)
  zero_add := by rintro ⟨x⟩; exact congrArg (Quot.mk R) (G.zero_add x)
  add_zero := by rintro ⟨x⟩; exact congrArg (Quot.mk R) (G.add_zero x)
  add_left_neg := by rintro ⟨x⟩; exact congrArg (Quot.mk R) (G.add_left_neg x)
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (Quot.mk R) (G.add_comm x y)

def qm (c : Compat G R) (d : Compat H S) (m : AbHom G H)
    (h : ∀ x y, R x y → S (m.toFun x) (m.toFun y)) : AbHom (qgrp c) (qgrp d) where
  toFun := Quot.lift (fun x => Quot.mk S (m.toFun x)) (fun x y e => Quot.sound (h x y e))
  map_zero := congrArg (Quot.mk S) m.map_zero
  map_add := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (Quot.mk S) (m.map_add x y)
  map_neg := by rintro ⟨x⟩; exact congrArg (Quot.mk S) (m.map_neg x)

variable {A B : PicardBrauerSpectrum} (f : SpectrumMor A B)

def units (A : PicardBrauerSpectrum) : AbGrp where
  carrier := UnitCarrier A
  zero := ⟨A.deg2.zero, by simp [AbHom.map_zero]⟩
  add := fun x y => ⟨A.deg2.add x.1 y.1, by
    simp [AbHom.map_add, x.2, y.2, AbGrp.zero_add]⟩
  neg := fun x => ⟨A.deg2.neg x.1, by
    simp [AbHom.map_neg, x.2, nz]⟩
  add_assoc := fun x y z => Subtype.ext (A.deg2.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (A.deg2.zero_add x.1)
  add_zero := fun x => Subtype.ext (A.deg2.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (A.deg2.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (A.deg2.add_comm x.1 y.1)

def ru : AbGrp where
  carrier := RelUnitCarrier f
  zero := ⟨A.deg2.zero, by simp [AbHom.map_zero]⟩
  add := fun x y => ⟨A.deg2.add x.1 y.1, by
    simp [AbHom.map_add, x.2.1, y.2.1, x.2.2, y.2.2, AbGrp.zero_add]⟩
  neg := fun x => ⟨A.deg2.neg x.1, by
    simp [AbHom.map_neg, x.2.1, x.2.2, nz]⟩
  add_assoc := fun x y z => Subtype.ext (A.deg2.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (A.deg2.zero_add x.1)
  add_zero := fun x => Subtype.ext (A.deg2.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (A.deg2.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (A.deg2.add_comm x.1 y.1)

def pc (A : PicardBrauerSpectrum) : AbGrp where
  carrier := PicCycle A
  zero := ⟨A.deg1.zero, by simp [AbHom.map_zero]⟩
  add := fun x y => ⟨A.deg1.add x.1 y.1, by
    simp [AbHom.map_add, x.2, y.2, AbGrp.zero_add]⟩
  neg := fun x => ⟨A.deg1.neg x.1, by
    simp [AbHom.map_neg, x.2, nz]⟩
  add_assoc := fun x y z => Subtype.ext (A.deg1.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (A.deg1.zero_add x.1)
  add_zero := fun x => Subtype.ext (A.deg1.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (A.deg1.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (A.deg1.add_comm x.1 y.1)

def rp : AbGrp where
  carrier := RelPicCycle f
  zero := ⟨(A.deg1.zero, B.deg2.zero), by simp [AbHom.map_zero, AbGrp.zero_add]⟩
  add := fun x y => ⟨(A.deg1.add x.1.1 y.1.1, B.deg2.add x.1.2 y.1.2), by
    constructor
    · rw [A.d1.map_add, x.2.1, y.2.1, A.deg0.zero_add]
    · rw [f.f1.map_add, B.d2.map_add, mix, x.2.2, y.2.2, B.deg1.zero_add]⟩
  neg := fun x => ⟨(A.deg1.neg x.1.1, B.deg2.neg x.1.2), by
    simp [AbHom.map_neg, ← na B.deg1, x.2.1, x.2.2, nz]⟩
  add_assoc := fun x y z => Subtype.ext (Prod.ext (A.deg1.add_assoc x.1.1 y.1.1 z.1.1) (B.deg2.add_assoc x.1.2 y.1.2 z.1.2))
  zero_add := fun x => Subtype.ext (Prod.ext (A.deg1.zero_add x.1.1) (B.deg2.zero_add x.1.2))
  add_zero := fun x => Subtype.ext (Prod.ext (A.deg1.add_zero x.1.1) (B.deg2.add_zero x.1.2))
  add_left_neg := fun x => Subtype.ext (Prod.ext (A.deg1.add_left_neg x.1.1) (B.deg2.add_left_neg x.1.2))
  add_comm := fun x y => Subtype.ext (Prod.ext (A.deg1.add_comm x.1.1 y.1.1) (B.deg2.add_comm x.1.2 y.1.2))

def rb : AbGrp where
  carrier := RelBrCycle f
  zero := ⟨(A.deg0.zero, B.deg1.zero), by simp [AbHom.map_zero, nz, AbGrp.zero_add]⟩
  add := fun x y => ⟨(A.deg0.add x.1.1 y.1.1, B.deg1.add x.1.2 y.1.2), by
    rw [f.f0.map_add, B.d1.map_add, na, mix, x.2, y.2, AbGrp.zero_add]⟩
  neg := fun x => ⟨(A.deg0.neg x.1.1, B.deg1.neg x.1.2), by
    simp [AbHom.map_neg, ← na B.deg0, x.2, nz]⟩
  add_assoc := fun x y z => Subtype.ext (Prod.ext (A.deg0.add_assoc x.1.1 y.1.1 z.1.1) (B.deg1.add_assoc x.1.2 y.1.2 z.1.2))
  zero_add := fun x => Subtype.ext (Prod.ext (A.deg0.zero_add x.1.1) (B.deg1.zero_add x.1.2))
  add_zero := fun x => Subtype.ext (Prod.ext (A.deg0.add_zero x.1.1) (B.deg1.add_zero x.1.2))
  add_left_neg := fun x => Subtype.ext (Prod.ext (A.deg0.add_left_neg x.1.1) (B.deg1.add_left_neg x.1.2))
  add_comm := fun x y => Subtype.ext (Prod.ext (A.deg0.add_comm x.1.1 y.1.1) (B.deg1.add_comm x.1.2 y.1.2))

lemma cancel (D : AbGrp) (x : D.carrier) : D.add x (D.neg x) = D.zero :=
  add_neg_cancel x

lemma comb (D : AbGrp) (x y z w : D.carrier) :
    D.add (D.add x z) (D.neg (D.add y w)) =
    D.add (D.add x (D.neg y)) (D.add z (D.neg w)) := by rw [na, mix]

lemma cp (A : PicardBrauerSpectrum) : Compat (pc A) (PicRel A) where
  refl := by
    rintro x
    refine ⟨A.deg2.zero, ?_⟩
    · rw [cancel, AbHom.map_zero]
  plus := by
    rintro x y z w ⟨a, h⟩ ⟨c, u⟩
    refine ⟨A.deg2.add a c, ?_⟩
    · dsimp only [pc]; rw [comb, h, u, A.d2.map_add]
  neg := by
    rintro x y ⟨a, h⟩
    refine ⟨A.deg2.neg a, ?_⟩
    · dsimp only [pc]; rw [← na, h, A.d2.map_neg]

lemma cb (A : PicardBrauerSpectrum) : Compat (A.deg0) (BrRel A) where
  refl := by
    rintro x
    refine ⟨A.deg1.zero, ?_⟩
    · rw [cancel, AbHom.map_zero]
  plus := by
    rintro x y z w ⟨a, h⟩ ⟨c, u⟩
    refine ⟨A.deg1.add a c, ?_⟩
    · rw [comb, h, u, A.d1.map_add]
  neg := by
    rintro x y ⟨a, h⟩
    refine ⟨A.deg1.neg a, ?_⟩
    · rw [← na, h, A.d1.map_neg]

lemma crp : Compat (rp f) (RelPicRel f) where
  refl := by
    rintro x
    refine ⟨A.deg2.zero, ?_, ?_⟩
    · rw [cancel, AbHom.map_zero]
    · rw [cancel, AbHom.map_zero, nz]
  plus := by
    rintro x y z w ⟨a, h, j⟩ ⟨c, u, v⟩
    refine ⟨A.deg2.add a c, ?_, ?_⟩
    · dsimp only [rp]; rw [comb, h, u, A.d2.map_add]
    · dsimp only [rp]; rw [comb, j, v, f.f2.map_add, na]
  neg := by
    rintro x y ⟨a, h, j⟩
    refine ⟨A.deg2.neg a, ?_, ?_⟩
    · dsimp only [rp]; rw [← na, h, A.d2.map_neg]
    · dsimp only [rp]; rw [← na, j, f.f2.map_neg]

lemma crb : Compat (rb f) (RelBrRel f) where
  refl := by
    rintro x
    refine ⟨A.deg1.zero, B.deg2.zero, ?_, ?_⟩
    · rw [cancel, AbHom.map_zero]
    · rw [cancel, f.f1.map_zero, B.d2.map_zero, AbGrp.zero_add]
  plus := by
    rintro x y z w ⟨a, b, h, j⟩ ⟨c, d, u, v⟩
    refine ⟨A.deg1.add a c, B.deg2.add b d, ?_, ?_⟩
    · dsimp only [rb]; rw [comb, h, u, A.d1.map_add]
    · dsimp only [rb]; rw [comb, j, v, mix, f.f1.map_add, B.d2.map_add]
  neg := by
    rintro x y ⟨a, b, h, j⟩
    refine ⟨A.deg1.neg a, B.deg2.neg b, ?_, ?_⟩
    · dsimp only [rb]; rw [← na, h, A.d1.map_neg]
    · dsimp only [rb]; rw [← na, j, na, f.f1.map_neg, B.d2.map_neg]

def inc : AbHom (ru f) (units A) where
  toFun x := ⟨x.1, x.2.1⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def mu : AbHom (units A) (units B) where
  toFun x := ⟨f.f2.toFun x.1, by rw [← f.comm2, x.2, f.f1.map_zero]⟩
  map_zero := Subtype.ext f.f2.map_zero
  map_add x y := Subtype.ext (f.f2.map_add x.1 y.1)
  map_neg x := Subtype.ext (f.f2.map_neg x.1)

def cu : AbHom (units B) (qgrp (crp f)) where
  toFun y := Quot.mk _ (connUPicCycle f y)
  map_zero := rfl
  map_add _ _ := congrArg (Quot.mk (RelPicRel f))
    (Subtype.ext (Prod.ext (A.deg1.zero_add _).symm rfl))
  map_neg _ := congrArg (Quot.mk (RelPicRel f))
    (Subtype.ext (Prod.ext (nz _).symm rfl))

def fp : AbHom (qgrp (crp f)) (qgrp (cp A)) :=
  qm (crp f) (cp A) ⟨fun p => ⟨p.1.1, p.2.1⟩, rfl, fun _ _ => rfl, fun _ => rfl⟩
    (by rintro x y ⟨a,h,_⟩; exact ⟨a,h⟩)

def mp : AbHom (qgrp (cp A)) (qgrp (cp B)) :=
  qm (cp A) (cp B) ⟨pushPicCycle f, Subtype.ext f.f1.map_zero,
    fun x y => Subtype.ext (f.f1.map_add x.1 y.1), fun x => Subtype.ext (f.f1.map_neg x.1)⟩
    (by
      rintro x y ⟨a,h⟩
      refine ⟨f.f2.toFun a, ?_⟩
      dsimp only [pushPicCycle]
      rw [← f.f1.map_neg, ← f.f1.map_add, h, f.comm2])

def cpic : AbHom (qgrp (cp B)) (qgrp (crb f)) :=
  qm (cp B) (crb f) ⟨connPicBrCycle f, rfl,
    fun _ _ => Subtype.ext (Prod.ext (A.deg0.zero_add _).symm rfl),
    fun _ => Subtype.ext (Prod.ext (nz _).symm rfl)⟩
    (by
      rintro x y ⟨b,h⟩
      refine ⟨A.deg1.zero, b, ?_, ?_⟩
      · exact (cancel _ _).trans A.d1.map_zero.symm
      · rw [f.f1.map_zero, B.deg1.zero_add]; exact h)

def fb : AbHom (qgrp (crb f)) (qgrp (cb A)) :=
  qm (crb f) (cb A) ⟨fun p => p.1.1, rfl, fun _ _ => rfl, fun _ => rfl⟩
    (by rintro x y ⟨a,_,h,_⟩; exact ⟨a,h⟩)

def mb : AbHom (qgrp (cb A)) (qgrp (cb B)) :=
  qm (cb A) (cb B) f.f0 (by
    rintro x y ⟨a,h⟩
    refine ⟨f.f1.toFun a, ?_⟩
    rw [← f.f0.map_neg, ← f.f0.map_add, h, f.comm1])

lemma exactOf {K : AbGrp} {g : AbHom G H} {h : AbHom H K}
    (lift : ∀ y, h.toFun y = K.zero → ∃ x, g.toFun x = y)
    (comp : ∀ x, h.toFun (g.toFun x) = K.zero) : IsExactAt g h := by
  intro y
  refine ⟨lift y, ?_⟩
  rintro ⟨x,rfl⟩
  exact comp x

lemma eu : IsExactAt (mu f) (cu f) := by
  apply exactOf
  · intro y h
    obtain ⟨a,ha,hb⟩ := recover (crp f) (x := connUPicCycle f y) (y := (rp f).zero) h
    simp only [connUPicCycle, rp, nz, AbGrp.add_zero] at ha hb
    refine ⟨⟨A.deg2.neg a, by rw [A.d2.map_neg, ← ha, nz]⟩, Subtype.ext ?_⟩
    exact (f.f2.map_neg a).trans hb.symm
  · intro x
    apply Quot.sound (r := RelPicRel f)
    refine ⟨A.deg2.neg x.1, ?_, ?_⟩
    · rw [A.d2.map_neg, x.2, nz]; exact cancel _ _
    · change B.deg2.add (f.f2.toFun x.1) (B.deg2.neg B.deg2.zero) = _
      rw [nz, B.deg2.add_zero, f.f2.map_neg, nn]

lemma erp : IsExactAt (cu f) (fp f) := by
  apply exactOf
  · intro y
    induction y using Quot.inductionOn with
    | _ p =>
      intro e
      obtain ⟨a,h⟩ := recover (cp A) (x := ⟨p.1.1,p.2.1⟩) (y := (pc A).zero) e
      simp only [pc, nz, AbGrp.add_zero] at h
      have j := p.2.2
      rw [h, f.comm2] at j
      refine ⟨⟨B.deg2.add p.1.2 (f.f2.toFun a), by
        rw [B.d2.map_add, B.deg1.add_comm]; exact j⟩, Eq.symm ?_⟩
      apply Quot.sound (r := RelPicRel f)
      refine ⟨a, ?_, diff _ _ _⟩
      change A.deg1.add p.1.1 (A.deg1.neg A.deg1.zero) = _
      rw [nz, A.deg1.add_zero, h]
  · intro x; rfl

lemma ep : IsExactAt (fp f) (mp f) := by
  apply exactOf
  · rintro ⟨p⟩ e
    obtain ⟨b,h⟩ := recover (cp B) (x := pushPicCycle f p) (y := (pc B).zero) e
    simp only [pc, pushPicCycle, nz, AbGrp.add_zero] at h
    exact ⟨Quot.mk (RelPicRel f) ⟨(p.1, B.deg2.neg b), p.2, by
      rw [B.d2.map_neg, h, cancel]⟩, rfl⟩
  · rintro ⟨p⟩
    apply Quot.sound (r := PicRel B)
    refine ⟨B.deg2.neg p.1.2, ?_⟩
    change B.deg1.add (f.f1.toFun p.1.1) (B.deg1.neg B.deg1.zero) = _
    rw [nz, B.deg1.add_zero, B.d2.map_neg]
    exact eq_neg_of_add_eq_zero_left p.2.2

lemma epb : IsExactAt (mp f) (cpic f) := by
  apply exactOf
  · rintro ⟨p⟩ e
    obtain ⟨a,b,h,j⟩ := recover (crb f) (x := connPicBrCycle f p) (y := (rb f).zero) e
    simp only [rb, connPicBrCycle, nz, AbGrp.add_zero] at h j
    refine ⟨Quot.mk (PicRel A) ⟨a,h.symm⟩, Eq.symm ?_⟩
    apply Quot.sound (r := PicRel B)
    refine ⟨b, ?_⟩
    change B.deg1.add p.1 (B.deg1.neg (f.f1.toFun a)) = _
    rw [j, B.deg1.add_comm (f.f1.toFun a), B.deg1.add_assoc, cancel, B.deg1.add_zero]
  · rintro ⟨p⟩
    apply Quot.sound (r := RelBrRel f)
    refine ⟨p.1, B.deg2.zero, (cancel _ _).trans p.2.symm, ?_⟩
    change B.deg1.add (f.f1.toFun p.1) (B.deg1.neg B.deg1.zero) = _
    rw [nz, B.d2.map_zero]

lemma erb : IsExactAt (cpic f) (fb f) := by
  apply exactOf
  · rintro ⟨p⟩ e
    obtain ⟨a,h⟩ := recover (cb A) (x := p.1.1) (y := A.deg0.zero) e
    rw [nz, A.deg0.add_zero] at h
    have j := p.2
    rw [h, f.comm1] at j
    let q : PicCycle B := ⟨B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a)), by
      rw [B.d1.map_add, B.d1.map_neg]
      have eq := eq_of_add_neg_eq_zero j
      rw [eq, cancel]⟩
    refine ⟨Quot.mk (PicRel B) q, Eq.symm ?_⟩
    apply Quot.sound (r := RelBrRel f)
    refine ⟨a, B.deg2.zero, ?_, ?_⟩
    · change A.deg0.add p.1.1 (A.deg0.neg A.deg0.zero) = _
      rw [nz, A.deg0.add_zero, h]
    · change B.deg1.add p.1.2 (B.deg1.neg q.1) = _
      dsimp only [q]
      rw [diff, nn, B.d2.map_zero, B.deg1.add_zero]
  · rintro ⟨p⟩; rfl

lemma eb : IsExactAt (fb f) (mb f) := by
  apply exactOf
  · rintro ⟨p⟩ e
    obtain ⟨b,h⟩ := recover (cb B) (x := f.f0.toFun p) (y := B.deg0.zero) e
    rw [nz, B.deg0.add_zero] at h
    exact ⟨Quot.mk (RelBrRel f) ⟨(p,b), by rw [h, cancel]⟩, rfl⟩
  · rintro ⟨p⟩
    apply Quot.sound (r := BrRel B)
    refine ⟨p.1.2, ?_⟩
    change B.deg0.add (f.f0.toFun p.1.1) (B.deg0.neg B.deg0.zero) = _
    rw [nz, B.deg0.add_zero]
    exact eq_of_add_neg_eq_zero p.2

def seq : PicardBrauerSequence f where
  gRelU := ru f
  gUA := units A
  gUB := units B
  gRelPic := qgrp (crp f)
  gPicA := qgrp (cp A)
  gPicB := qgrp (cp B)
  gRelBr := qgrp (crb f)
  gBrA := qgrp (cb A)
  gBrB := qgrp (cb B)
  hcRelU := rfl
  hcUA := rfl
  hcUB := rfl
  hcRelPic := rfl
  hcPicA := rfl
  hcPicB := rfl
  hcRelBr := rfl
  hcBrA := rfl
  hcBrB := rfl
  iRelU := inc f
  mapU := mu f
  connUPic := cu f
  forgetPic := fp f
  mapPic := mp f
  connPicBr := cpic f
  forgetBr := fb f
  mapBr := mb f
  add_UB_val _ _ := rfl
  zero_RelPic := rfl
  zero_RelBr := rfl
  zero_BrA := rfl
  iRelU_val _ := rfl
  mapU_val _ := rfl
  connUPic_val _ := rfl
  forgetPic_val _ := rfl
  mapPic_val _ := rfl
  connPicBr_val _ := rfl
  forgetBr_val _ := rfl
  mapBr_val _ := rfl
  exact_RelU := fun _ h => Subtype.ext (congrArg (fun u : UnitCarrier A => u.1) h)
  exact_UA := by
    apply exactOf
    · intro x h
      exact ⟨⟨x.1, x.2, congrArg Subtype.val h⟩, rfl⟩
    · intro x
      exact Subtype.ext x.2.2
  exact_UB := eu f
  exact_RelPic := erp f
  exact_PicA := ep f
  exact_PicB := epb f
  exact_RelBr := erb f
  exact_BrA := eb f

variable {A' B' : PicardBrauerSpectrum} {f' : SpectrumMor A' B'} {f}
    (sq : SpectrumSquare f f')

def natP : RelPicCarrier f → RelPicCarrier f' :=
  Quot.lift (fun p => Quot.mk _ (sqRelPicCycle sq p)) (by
    rintro p q ⟨a,h,j⟩
    apply Quot.sound
    refine ⟨sq.alpha.f2.toFun a, ?_, ?_⟩
    · dsimp only [sqRelPicCycle]
      rw [← AbHom.map_neg, ← AbHom.map_add, h, sq.alpha.comm2]
    · dsimp only [sqRelPicCycle]
      rw [← AbHom.map_neg, ← AbHom.map_add, j, AbHom.map_neg, sq.sq2])

def natB : RelBrCarrier f → RelBrCarrier f' :=
  Quot.lift (fun p => Quot.mk _ (sqRelBrCycle sq p)) (by
    rintro p q ⟨a,b,h,j⟩
    apply Quot.sound
    refine ⟨sq.alpha.f1.toFun a, sq.beta.f2.toFun b, ?_, ?_⟩
    · dsimp only [sqRelBrCycle]
      rw [← AbHom.map_neg, ← AbHom.map_add, h, sq.alpha.comm1]
    · dsimp only [sqRelBrCycle]
      rw [← AbHom.map_neg, ← AbHom.map_add, j, AbHom.map_add, sq.sq1, sq.beta.comm2])

lemma back {X Y : Type} (e : X = Y) (x : Y) :
    Eq.rec (motive := fun T _ => T)
      (Eq.rec (motive := fun T _ => T) x e.symm) e = x := by cases e; rfl

lemma inj {X Y : Type} (e : X = Y) {x y : X}
    (h : Eq.rec (motive := fun T _ => T) x e =
      Eq.rec (motive := fun T _ => T) y e) : x = y := by cases e; exact h

lemma oddOne (n : Int) : (1 : Int) + -0 ≠ (n + n) + 0 := by omega

end OMA.Aux_mo_171757

open OMA.S_mo_171757 OMA.Aux_mo_171757 in
theorem OMA.solution : type_of% @OMA.S_mo_171757.main := by
  refine ⟨fun _ _ f => ⟨OMA.Aux_mo_171757.seq f⟩, ?_, ?_⟩
  · intro A B A' B' f f' sq s t
    refine ⟨natP sq, natB sq, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro y
      erw [s.connUPic_val, t.connUPic_val]
      exact congrArg (Quot.mk (RelPicRel f'))
        (Subtype.ext (Prod.ext sq.alpha.f1.map_zero rfl))
    · intro q
      erw [s.connPicBr_val, t.connPicBr_val]
      exact congrArg (Quot.mk (RelBrRel f'))
        (Subtype.ext (Prod.ext sq.alpha.f0.map_zero rfl))
  · intro s
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have e := s.connUPic_val ⟨(1 : Int), rfl⟩
      erw [h, s.zero_RelPic] at e
      obtain ⟨a,_,ha⟩ := recover (crp witnessMor) e.symm
      change (1 : Int) + -0 = -((a : Int) + (a : Int)) at ha
      omega
    · erw [← s.connUPic.map_add]
      let u : UnitCarrier witnessB := ⟨(1 : Int), rfl⟩
      let v : UnitCarrier witnessB := ⟨(2 : Int), rfl⟩
      have hv := s.add_UB_val u u
      have eq : s.gUB.add (Eq.rec (motive := fun T _ => T) u s.hcUB.symm)
          (Eq.rec (motive := fun T _ => T) u s.hcUB.symm) =
          Eq.rec (motive := fun T _ => T) v s.hcUB.symm := by
        apply inj s.hcUB
        erw [back s.hcUB v]
        exact Subtype.ext hv
      erw [eq]
      apply inj s.hcRelPic
      erw [s.connUPic_val, s.zero_RelPic]
      apply Quot.sound
      exact ⟨(-1 : Int), rfl, rfl⟩
    · intro h
      have e := s.connPicBr_val ⟨(1 : Int), rfl⟩
      erw [h, s.zero_RelBr] at e
      obtain ⟨a,b,_,ha⟩ := recover (crb witnessMor) e.symm
      exact oddOne a ha
    · let p : RelBrCycle witnessMor := ⟨((1 : Int), (0 : Int)), rfl⟩
      refine ⟨_, s.forgetBr_val p, ?_⟩
      erw [s.zero_BrA]
      intro h
      obtain ⟨a,ha⟩ := recover (cb witnessA) h
      change (1 : Int) + -0 = (a : Int) + (a : Int) at ha
      omega
