import OMAStatements.S_mo_474030
import Mathlib

-- Problem: mo-474030
-- Upstream: https://mathoverflow.net/questions/474030
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474030
open OMA.S_mo_474030

lemma autEq {G : Grp} (p q : FiberAut G)
    (h : ∀ A a, p.app A a = q.app A a) : p = q := by
  have e : p.inv = q.inv := by
    funext A a
    calc
      _ = p.inv A (q.app A (q.inv A a)) := by rw [q.right_inv]
      _ = _ := by rw [← h, p.left_inv]
  have d : p.app = q.app := funext fun A => funext (h A)
  cases p
  cases q
  exact FiberAut.mk.injEq .. |>.mpr ⟨d, e⟩

lemma isoEq {X : OMA.S_mo_474030.Groupoid} {x y : X.Obj} (p q : FiberNatIso X x y)
    (h : ∀ F a, p.app F a = q.app F a) : p = q := by
  have e : p.inv = q.inv := by
    funext F a
    calc
      _ = p.inv F (q.app F (q.inv F a)) := by rw [q.right_inv]
      _ = _ := by rw [← h, p.left_inv]
  have d : p.app = q.app := funext fun F => funext (h F)
  cases p
  cases q
  exact FiberNatIso.mk.injEq .. |>.mpr ⟨d, e⟩

lemma uniqueNeg (A : AbGrp) (a b : A.Carrier) (h : A.add a b = A.zero) :
    b = A.neg a := by
  calc
    b = A.add (A.add (A.neg a) a) b := by rw [A.add_comm (A.neg a), A.add_neg, A.zero_add]
    _ = _ := by rw [A.add_assoc, h, A.add_zero]

lemma twice (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (uniqueNeg A _ _ ((A.add_comm _ _).trans (A.add_neg a))).symm

def minus : LinFiberAut trivGrp where
  app V := V.ab.neg
  inv V := V.ab.neg
  left_inv V := twice V.ab
  right_inv V := twice V.ab
  map_add V a b := by
    symm
    apply uniqueNeg
    rw [V.ab.add_assoc, ← V.ab.add_assoc b, V.ab.add_comm b, V.ab.add_assoc,
      V.ab.add_neg, V.ab.add_zero, V.ab.add_neg]
  nat := by
    intro V W f a
    apply uniqueNeg
    rw [← f.map_add, V.ab.add_neg]
    have h := f.map_add V.ab.zero V.ab.zero
    rw [V.ab.zero_add] at h
    have e := congrArg (fun t => W.ab.add t (W.ab.neg (f.toFun V.ab.zero))) h
    rw [W.ab.add_assoc, W.ab.add_neg, W.ab.add_zero] at e
    exact e.symm

def plus : LinFiberAut trivGrp :=
  ⟨fun _ a => a, fun _ a => a, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

def toPoint (F : LocalSys2 k2Z2) : LocalSys2 pt2 where
  obj := F.obj
  map1 := F.map1
  map1_id := F.map1_id
  map1_comp := F.map1_comp
  map2_eq := fun _ _ => rfl

def fromPoint (F : LocalSys2 pt2) : LocalSys2 k2Z2 where
  obj := F.obj
  map1 := F.map1
  map1_id := F.map1_id
  map1_comp := F.map1_comp
  map2_eq := fun _ _ => rfl

def loops : OMA.S_mo_474030.Groupoid where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp := xor
  inv a := a
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  comp_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv_comp a := by cases a <;> rfl
  comp_inv a := by cases a <;> rfl

def detect : GrpdLocalSys2 k2Z2 where
  fiber _ := loops
  map2 a _ := a
  map2_id _ _ := rfl
  map2_vcomp _ _ _ _ := rfl

end OMA.Aux_mo_474030
open OMA.S_mo_474030 OMA.Aux_mo_474030

theorem OMA.solution : type_of% @OMA.S_mo_474030.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro G
    let R : GAction G := ⟨G.Carrier, G.mul, G.one_mul, G.mul_assoc⟩
    refine ⟨fun p => p.app R G.one, autEq _ _ (fun A => A.act_one),
      fun g h => autEq _ _ (fun A => A.act_mul g h), G.mul_one, ?_⟩
    intro p
    apply autEq
    intro A a
    let f : GActionHom R A := ⟨fun g => A.act g a, fun g h => A.act_mul g h a⟩
    exact (p.nat f G.one).trans (congrArg (p.app A) (A.act_one a))
  · intro X
    refine ⟨fun x => isoEq _ _ (fun F => F.map_id x),
      fun _ _ _ g f => isoEq _ _ (fun F => F.map_comp g f), ?_⟩
    intro x y
    let R : LocalSys X := ⟨X.Hom x, fun g f => X.comp g f,
      fun _ f => X.id_comp f, fun g f a => X.comp_assoc g f a⟩
    refine ⟨fun p => p.app R (X.id x), fun g => X.comp_id g, ?_⟩
    intro p
    apply isoEq
    intro F a
    let f : LocalSysHom R F := ⟨fun _ g => F.map g a, fun g h => F.map_comp g h a⟩
    exact (p.nat f (X.id x)).trans (congrArg (p.app F) (F.map_id x a))
  · refine ⟨plus, minus, fun h => ?_⟩
    have e : (1 : Int) = -1 := congrArg (fun p : LinFiberAut trivGrp => p.app intUnitRep (1 : Int)) h
    contradiction
  · intro p h n
    let f : Int → Int := p.app intUnitRep
    have step (i : Int) : f (i + 1) = f i + 1 := by
      exact (p.map_add intUnitRep i (1 : Int)).trans (congrArg (fun t : Int => f i + t) h)
    change f 1 = 1 at h
    change f n = n
    induction n using Int.induction_on with
    | zero => have e := step 0; rw [zero_add, h] at e; omega
    | succ i ih => rw [step, ih]
    | pred i ih =>
      have e := step (-(i : Int) - 1)
      rw [sub_add_cancel, ih] at e
      omega
  · exact ⟨toPoint, fromPoint, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨false, true, detect, (), Bool.false_ne_true, Bool.false_ne_true⟩
