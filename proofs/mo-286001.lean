import OMAStatements.S_mo_286001
import Mathlib

-- Problem: mo-286001
-- Upstream: https://mathoverflow.net/questions/286001
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_286001
namespace OMA.Aux_mo_286001
variable {G H : Type} {A : AbGrpStruct G} {B : AbGrpStruct H} {n : Nat}

def diff (C : AbGrpStruct G) (x y : G) := C.mul x (C.inv y)

theorem right (C : AbGrpStruct G) (x : G) : C.mul x C.one = x := by
  rw [C.mul_comm, C.one_mul]

theorem undo (C : AbGrpStruct G) (x y : G) : C.mul (diff C x y) y = x := by
  unfold diff
  rw [C.mul_assoc, C.inv_mul_cancel, right]

theorem solve (C : AbGrpStruct G) (x y z : G) : diff C x y = z ↔ x = C.mul z y := by
  constructor
  · intro h
    rw [← h, undo]
  · intro h
    unfold diff
    rw [h, C.mul_assoc, C.mul_comm y, C.inv_mul_cancel, right]

theorem trivialDiff (C : AbGrpStruct G) (x y : G) : diff C x y = C.one ↔ x = y := by
  rw [solve, C.one_mul]

theorem mix (C : AbGrpStruct G) (x y z t : G) :
    C.mul (C.mul x y) (C.mul z t) = C.mul (C.mul x z) (C.mul y t) := by
  rw [C.mul_assoc, ← C.mul_assoc y, C.mul_comm y, C.mul_assoc z, ← C.mul_assoc]

theorem dm (C : AbGrpStruct G) (x y z t : G) :
    diff C (C.mul x y) (C.mul z t) = C.mul (diff C x z) (diff C y t) := by
  rw [solve, mix C (diff C x z), undo, undo]

theorem mo (f : AbHom A B) : f.toFun A.one = B.one := by
  have h := f.map_mul A.one A.one
  rw [A.one_mul, ← solve, (trivialDiff B _ _).mpr rfl] at h
  exact h.symm

theorem md (f : AbHom A B) (x y : G) :
    f.toFun (diff A x y) = diff B (f.toFun x) (f.toFun y) := by
  symm
  rw [solve, ← f.map_mul, undo]

theorem mi (f : AbHom A B) (x : G) : f.toFun (A.inv x) = B.inv (f.toFun x) := by
  have h := md f A.one x
  simpa only [diff, A.one_mul, mo, B.one_mul] using h

def ker (f : AbHom A B) : AbGrpStruct {x // f.toFun x = B.one} where
  mul x y := ⟨A.mul x.val y.val, by rw [f.map_mul, x.property, y.property, B.one_mul]⟩
  one := ⟨A.one, mo f⟩
  inv x := ⟨A.inv x.val, by
    have h := congrArg f.toFun (A.inv_mul_cancel x.val)
    rwa [f.map_mul, x.property, right, mo] at h⟩
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_comm _ _ := Subtype.ext (A.mul_comm _ _)
  inv_mul_cancel _ := Subtype.ext (A.inv_mul_cancel _)

def delta (s : CyclicAct n A) : AbHom A A where
  toFun x := diff A (s.sigma.toFun x) x
  map_mul x y := by rw [s.sigma.map_mul, dm]

def it (s : CyclicAct n A) (k : Nat) : AbHom A A where
  toFun := iterFun s.sigma.toFun k
  map_mul x y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterFun, ih, s.sigma.map_mul]; rfl

def nm (s : CyclicAct n A) : AbHom A A where
  toFun := normMap s
  map_mul x y := by
    unfold normMap
    suffices ∀ k, normMapAux s k (A.mul x y) = A.mul (normMapAux s k x) (normMapAux s k y) from this n
    intro k
    induction k with
    | zero => exact (A.one_mul _).symm
    | succ k ih =>
      have e := (it s k).map_mul x y
      unfold it at e
      simp only at e
      rw [normMapAux, ih, e, mix, normMapAux, normMapAux]

theorem telescope (s : CyclicAct n A) (b : G) (k : Nat) :
    normMapAux s k ((delta s).toFun b) = diff A (iterFun s.sigma.toFun k b) b := by
  induction k with
  | zero => exact ((trivialDiff A b b).mpr rfl).symm
  | succ k ih =>
    have e : iterFun s.sigma.toFun k (s.sigma.toFun b) = iterFun s.sigma.toFun (k+1) b := by
      clear ih
      induction k with
      | zero => rfl
      | succ j hj => exact congrArg s.sigma.toFun hj
    rw [normMapAux, ih]
    change A.mul _ ((it s k).toFun (diff A _ _)) = _
    rw [md, A.mul_comm, eq_comm, solve, A.mul_assoc, undo]
    dsimp only [it]
    rw [undo]
    exact e.symm

theorem cob (s : CyclicAct n A) (a : G) (h : IsCoboundary s a) : IsCocycle s a := by
  obtain ⟨b,rfl⟩ := h
  change normMapAux s n ((delta s).toFun b) = _
  rw [telescope, s.sigma_pow_n, trivialDiff]

structure Closed (C : AbGrpStruct G) (P : G → Prop) : Prop where
  id : P C.one
  sub : ∀ x y, P x → P y → P (diff C x y)

variable {P : G → Prop}
def rel (C : AbGrpStruct G) (p : G → Prop) (x y : G) := p (diff C x y)

theorem revD (C : AbGrpStruct G) (x y : G) : C.inv (diff C x y) = diff C y x := by
  rw [eq_comm, solve]
  have h := C.inv_mul_cancel (diff C x y)
  calc
    y = C.mul (C.mul (C.inv (diff C x y)) (diff C x y)) y := by rw [h, C.one_mul]
    _ = _ := by rw [C.mul_assoc, undo]

theorem Closed.neg (h : Closed A P) (x : G) (hx : P x) : P (A.inv x) := by
  simpa only [diff, A.one_mul] using h.sub _ _ h.id hx

theorem Closed.add (h : Closed A P) (x y : G) (hx : P x) (hy : P y) : P (A.mul x y) := by
  have e : diff A x (A.inv y) = A.mul x y := by
    rw [solve, A.mul_assoc, A.mul_comm y, A.inv_mul_cancel, right]
  rw [← e]
  exact h.sub _ _ hx (h.neg _ hy)

def st (h : Closed A P) : Setoid G where
  r := rel A P
  iseqv := by
    constructor
    · intro x
      unfold rel
      rw [(trivialDiff A _ _).mpr rfl]
      exact h.id
    · intro x y e
      unfold rel
      rw [← revD]
      exact h.neg _ e
    · intro x y z e f
      have t : diff A x z = A.mul (diff A x y) (diff A y z) := by
        rw [solve, A.mul_assoc, undo, undo]
      unfold rel
      rw [t]
      exact h.add _ _ e f

theorem reflectRel (h : Closed A P) {x y : G}
    (e : Quot.mk (rel A P) x = Quot.mk (rel A P) y) : P (diff A x y) :=
  @Quotient.exact G (st h) x y e

def qgrp (h : Closed A P) : AbGrpStruct (Quot (rel A P)) where
  mul := Quotient.map₂ (sa := st h) (sb := st h) (sc := st h) A.mul (by
    intro a b e c d f
    change P (diff A _ _)
    rw [dm]
    exact h.add _ _ e f)
  one := Quot.mk _ A.one
  inv := Quotient.map (sa := st h) (sb := st h) A.inv (by
    intro a b e
    have t : diff A (A.inv a) (A.inv b) = diff A b a := by
      have v : diff A (A.inv a) (A.inv b) = A.inv (diff A a b) := by
        let f : AbHom A A := ⟨A.inv, fun x y => by
          simpa only [diff, A.one_mul] using dm A A.one A.one x y⟩
        exact (md f a b).symm
      rw [v, revD]
    change P (diff A _ _)
    rw [t, ← revD]
    exact h.neg _ e)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (A.mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (A.one_mul a)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (A.mul_comm a b)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (A.inv_mul_cancel a)

theorem hc (s : CyclicAct n A) : Closed (ker (nm s))
    (fun x => IsCoboundary s x.val) where
  id := ⟨A.one, (mo (delta s)).symm⟩
  sub := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨diff A a b, ?_⟩
    change diff A x.val y.val = (delta s).toFun _
    rw [md, ha, hb]
    rfl

def hg (s : CyclicAct n A) : AbGrpStruct (H1 s) := qgrp (hc s)

variable (E : UnramifiedCyclicExtData n)

theorem kc : Closed E.Ik (IsPrincipalK E) where
  id := ⟨_, mo E.actL.sigma, (mo E.extI).trans (mo E.princL).symm⟩
  sub := by
    rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨diff E.Lmul x y, by rw [md,hx,hy], by rw [md,md,ex,ey]⟩

theorem lc : Closed E.IL (fun i => ∃ x, i = E.princL.toFun x) where
  id := ⟨_, (mo E.princL).symm⟩
  sub := by
    rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_, (md E.princL x y).symm⟩

def ext (c : ClK E) : ClL E :=
  Quot.lift (fun a => Quot.mk (ClLRel E) (E.extI.toFun a)) (by
    rintro a b ⟨x,_,e⟩
    apply Quot.sound
    exact ⟨x, (md E.extI a b).symm.trans e⟩) c

def us : AbHom (ker E.princL) (ker E.princL) where
  toFun x := ⟨E.actL.sigma.toFun x.val, by rw [E.princL_equiv,x.property,mo]⟩
  map_mul x y := Subtype.ext (E.actL.sigma.map_mul x.val y.val)

theorem ui (x : UnitL E) (k : Nat) : (iterFun (us E).toFun k x).val = iterFun E.actL.sigma.toFun k x.val := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg E.actL.sigma.toFun ih

def ua : CyclicAct n (ker E.princL) where
  sigma := us E
  sigma_pow_n x := Subtype.ext ((ui E x n).trans (E.actL.sigma_pow_n x.val))

theorem normUnit (x : UnitL E) (k : Nat) :
    (normMapAux (ua E) k x).val = normMapAux E.actL k x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg₂ E.Lmul.mul ih (ui E x k)

theorem fixed (s : CyclicAct n A) (a : G) :
    (delta s).toFun a = A.one ↔ s.sigma.toFun a = a :=
  trivialDiff A _ _

theorem key (a : E.IkCarrier) (x : E.LCarrier) (u : UnitL E)
    (ea : E.extI.toFun a = E.princL.toFun x) (eu : u.val = (delta E.actL).toFun x) :
    IsPrincipalK E a ↔ IsCoboundary (ua E) u := by
  constructor
  · rintro ⟨y,hy,ey⟩
    refine ⟨⟨diff E.Lmul x y, by rw [md,trivialDiff,← ea,ey]⟩, Subtype.ext ?_⟩
    change u.val = (delta E.actL).toFun (diff E.Lmul x y)
    rw [eu, md, (fixed _ _).mpr hy, eq_comm, solve, right]
  · rintro ⟨v,hv⟩
    have e : u.val = (delta E.actL).toFun v.val := congrArg Subtype.val hv
    refine ⟨diff E.Lmul x v.val, ?_, ?_⟩
    · rw [← fixed,md,trivialDiff,← eu,e]
    · rw [md,v.property,eq_comm,solve,right,ea]

def pairs (c : ClK E) (h : H1 (ua E)) : Prop :=
  ∃ (a : E.IkCarrier) (u : Cocycle (ua E)) (x : E.LCarrier),
    c = Quot.mk (ClKRel E) a ∧ h = Quot.mk (H1Rel (ua E)) u ∧
    E.extI.toFun a = E.princL.toFun x ∧ u.val.val = (delta E.actL).toFun x

theorem comparePair (a b : E.IkCarrier) (u v : Cocycle (ua E)) (x y : E.LCarrier)
    (ea : E.extI.toFun a = E.princL.toFun x) (eu : u.val.val = (delta E.actL).toFun x)
    (eb : E.extI.toFun b = E.princL.toFun y) (ev : v.val.val = (delta E.actL).toFun y) :
    Quot.mk (ClKRel E) a = Quot.mk (ClKRel E) b ↔
    Quot.mk (H1Rel (ua E)) u = Quot.mk (H1Rel (ua E)) v := by
  have t := key E (diff E.Ik a b) (diff E.Lmul x y) (diff (ker E.princL) u.val v.val)
    (by rw [md,md,ea,eb]) (by
      change diff E.Lmul u.val.val v.val.val = _
      rw [md,eu,ev])
  exact ⟨fun h => Quot.sound (t.mp (reflectRel (kc E) h)),
    fun h => Quot.sound (t.mpr (reflectRel (hc (ua E)) h))⟩

theorem descend (hil : SatisfiesHilbert90 E) (u : Cocycle (ua E)) :
    ∃ (a : E.IkCarrier) (x : E.LCarrier),
      E.extI.toFun a = E.princL.toFun x ∧ u.val.val = (delta E.actL).toFun x := by
  have h : IsCocycle E.actL u.val.val :=
    (normUnit E u.val n).symm.trans (congrArg Subtype.val u.property)
  obtain ⟨x,hx⟩ := hil _ h
  have e := u.val.property
  rw [hx,E.princL.map_mul,mi,E.princL_equiv] at e
  obtain ⟨a,ha⟩ := E.unramified _ ((trivialDiff E.IL _ _).mp e)
  exact ⟨a,x,ha,hx⟩

theorem support (c : ClK E) :
    (∃ h, pairs E c h) ↔ ext E c = Quot.mk (ClLRel E) E.IL.one := by
  constructor
  · rintro ⟨_,a,u,x,rfl,_,ea,_⟩
    apply Quot.sound
    exact ⟨x, (solve E.IL _ _ _).mpr (by rw [right,ea])⟩
  · induction c using Quot.inductionOn with
    | _ a =>
      intro e
      obtain ⟨x,hx⟩ := reflectRel (lc E) (x := E.extI.toFun a) (y := E.IL.one) e
      rw [solve,right] at hx
      let u : UnitL E := ⟨(delta E.actL).toFun x, by
        change E.princL.toFun (diff E.Lmul _ _) = _
        rw [md,trivialDiff,E.princL_equiv,← hx,E.extI_inv]⟩
      have hu : IsCocycle (ua E) u := Subtype.ext
        ((normUnit E u n).trans (cob E.actL _ ⟨x,rfl⟩))
      exact ⟨_,a,⟨u,hu⟩,x,rfl,rfl,hx,rfl⟩

def parity : H1 intSignAct → Bool :=
  Quot.lift (fun x : Cocycle intSignAct => decide (x.val % 2 = 1)) (by
    rintro x y ⟨b,hb⟩
    change x.val + -y.val = -b + -b at hb
    rw [show x.val % 2 = y.val % 2 by omega])

def bit (b : Bool) : H1 intSignAct :=
  Quot.mk (H1Rel intSignAct) ⟨if b then 1 else 0, by cases b <;> rfl⟩

theorem roundtrip (h : H1 intSignAct) : bit (parity h) = h := by
  induction h using Quot.inductionOn with
  | _ x =>
    apply Quot.sound
    refine ⟨x.val / 2, ?_⟩
    change (if decide (x.val % 2 = 1) then (1 : Int) else 0) + -x.val =
      -(x.val / 2) + -(x.val / 2)
    split <;> simp_all <;> omega

end OMA.Aux_mo_286001
open OMA.Aux_mo_286001

theorem OMA.solution : type_of% @OMA.S_mo_286001.main := by
  refine ⟨?_, ?_, parity, bit, roundtrip, by intro b; cases b <;> rfl, ?_⟩
  · intro n G A s
    exact ⟨(nm s).map_mul, cob s, hg s, (ker (nm s)).one, rfl, rfl,
      fun x y => ⟨(ker (nm s)).mul x y,rfl,rfl⟩⟩
  · intro n E hil
    refine ⟨ker E.princL, ua E, hg (ua E), (qgrp (kc E)).mul, OMA.Aux_mo_286001.ext E,
      pairs E, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, support E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ ⟨a,u,x,rfl,rfl,ea,eu⟩ ⟨b,v,y,e,rfl,eb,ev⟩
      exact (comparePair E a b u v x y ea eu eb ev).mp e
    · rintro _ _ _ ⟨a,u,x,rfl,rfl,ea,eu⟩ ⟨b,v,y,rfl,e,eb,ev⟩
      exact (comparePair E a b u v x y ea eu eb ev).mpr e
    · intro h
      induction h using Quot.inductionOn with
      | _ u =>
        obtain ⟨a,x,ea,eu⟩ := descend E hil u
        exact ⟨_,a,u,x,rfl,rfl,ea,eu⟩
    · rintro _ _ _ _ ⟨a,u,x,rfl,rfl,ea,eu⟩ ⟨b,v,y,rfl,rfl,eb,ev⟩
      refine ⟨E.Ik.mul a b,(ker (nm (ua E))).mul u v,E.Lmul.mul x y,rfl,rfl,?_,?_⟩
      · rw [E.extI.map_mul,E.princL.map_mul,ea,eb]
      · change E.Lmul.mul u.val.val v.val.val = _
        rw [(delta E.actL).map_mul,eu,ev]
    · exact ⟨E.Ik.one,(ker (nm (ua E))).one,E.Lmul.one,rfl,rfl,
        (mo E.extI).trans (mo E.princL).symm,(mo (delta E.actL)).symm⟩
    · intro u hu h
      obtain ⟨a,x,ea,eu⟩ := descend E hil ⟨u,hu⟩
      exact ⟨a,fun p => h ((key E a x u ea eu).mp p),x,ea⟩
  · intro e
    have h : false = true := congrArg parity e
    contradiction
