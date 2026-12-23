import OMAStatements.S_mo_420727
import Mathlib

-- Problem: mo-420727
-- Upstream: https://mathoverflow.net/questions/420727
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_420727
namespace OMA.Aux_mo_420727
variable (A : BVAlgebra)
local instance : Zero A.Carrier := ⟨A.zero⟩
local instance : Add A.Carrier := ⟨A.add⟩
local instance : Neg A.Carrier := ⟨A.neg⟩
local instance group : AddCommGroup A.Carrier where
  add := A.add
  neg := A.neg
  zero := A.zero
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm a A.zero).trans (A.zero_add a)
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma ad (x y : A.Carrier) : A.add x y = x + y := rfl
lemma ng (x : A.Carrier) : A.neg x = -x := rfl
lemma ze : A.zero = 0 := rfl

def D : A.Carrier →+ A.Carrier :=
  AddMonoidHom.mk' A.delta A.delta_add
def L (x : A.Carrier) : A.Carrier →+ A.Carrier :=
  AddMonoidHom.mk' (A.mul x) (A.left_distrib x)
def R (x : A.Carrier) : A.Carrier →+ A.Carrier :=
  AddMonoidHom.mk' (fun y => A.mul y x) (fun y z => A.right_distrib y z x)
lemma dn (x : A.Carrier) : A.delta (-x) = -A.delta x := (D A).map_neg x
lemma ln (x y : A.Carrier) : A.mul x (-y) = -A.mul x y := (L A x).map_neg y
lemma rn (x y : A.Carrier) : A.mul (-x) y = -A.mul x y := (R A y).map_neg x
lemma lz (x : A.Carrier) : A.mul x 0 = 0 := (L A x).map_zero
lemma rz (x : A.Carrier) : A.mul 0 x = 0 := (R A x).map_zero
lemma da (x y : A.Carrier) : A.delta (x+y) = A.delta x + A.delta y := A.delta_add x y
lemma la (x y z : A.Carrier) : A.mul x (y+z) = A.mul x y + A.mul x z := A.left_distrib x y z
lemma ra (x y z : A.Carrier) : A.mul (x+y) z = A.mul x z + A.mul y z := A.right_distrib x y z

variable {p q r : Bool} {a b c : A.Carrier}
lemma hom (ha : A.isHom p a) (hb : A.isHom q b) :
    A.isHom (xor (!p) q) (bvBracket A p a b) := by
  cases p <;> cases q <;> simp [bvBracket, signAct] <;>
    repeat first | apply A.hom_neg | apply A.hom_add | exact A.hom_delta (A.hom_mul ha hb)
                 | exact A.hom_mul (A.hom_delta ha) hb | exact A.hom_mul ha (A.hom_delta hb)

lemma anti (ha : A.isHom p a) (hb : A.isHom q b) :
    bvBracket A q b a = A.neg (signAct A.neg (!p && !q) (bvBracket A p a b)) := by
  unfold bvBracket
  rw [A.mul_comm_graded ha hb, A.mul_comm_graded ha (A.hom_delta hb),
    A.mul_comm_graded (A.hom_delta ha) hb]
  cases p <;> cases q <;> simp [signAct, ad, ng, dn] <;> abel

lemma deriv (p : Bool) (a b : A.Carrier) :
    A.delta (bvBracket A p a b) =
      A.add (bvBracket A (!p) (A.delta a) b)
        (signAct A.neg (!p) (bvBracket A p a (A.delta b))) := by
  cases p <;> simp [bvBracket, signAct, ad, ng, da, dn, A.delta_sq, ze, lz, rz]
  abel

lemma compareEq {x y u v : A.Carrier} (h : x = y)
    (e : u - v = x - y) : u = v := sub_eq_zero.mp (e.trans (sub_eq_zero.mpr h))

lemma leib (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (A.mul b c) =
      A.add (A.mul (bvBracket A p a b) c)
        (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c))) := by
  have h := A.delta_second_order ha hb hc
  unfold bvBracket
  cases p <;> cases q
  all_goals
    simp [signAct, ad, ng, la, ra, ln, rn, ← A.mul_assoc,
      A.mul_comm_graded ha hb, A.mul_comm_graded (A.hom_delta ha) hb] at h ⊢
    solve | apply compareEq A h; abel | apply compareEq A h.symm; abel

lemma prodD (p : Bool) (x y : A.Carrier) :
    A.delta (A.mul x y) = signAct A.neg p (bvBracket A p x y) +
      (A.mul (A.delta x) y + signAct A.neg p (A.mul x (A.delta y))) := by
  cases p <;> simp [bvBracket, signAct, ad, ng] <;> abel

lemma ba (p : Bool) (x y z : A.Carrier) :
    bvBracket A p x (y+z) = bvBracket A p x y + bvBracket A p x z := by
  cases p <;> simp [bvBracket, signAct, ad, ng, la, da] <;> abel

lemma bn (p : Bool) (x y : A.Carrier) :
    bvBracket A p x (-y) = -bvBracket A p x y := by
  cases p <;> simp [bvBracket, signAct, ad, ng, ln, dn] <;> abel

lemma jac (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (bvBracket A q b c) =
      A.add (bvBracket A (xor (!p) q) (bvBracket A p a b) c)
        (signAct A.neg (!p && !q) (bvBracket A q b (bvBracket A p a c))) := by
  have h1 := prodD A (xor (!p) q) (bvBracket A p a b) c
  have h2 := prodD A q b (bvBracket A p a c)
  have h3 := leib A ha (A.hom_delta hb) hc
  have h4 := leib A ha hb (A.hom_delta hc)
  have h := congrArg A.delta (leib A ha hb hc)
  rw [deriv, prodD A q b c, leib A (A.hom_delta ha) hb hc] at h
  cases p <;> cases q
  all_goals
    simp only [signAct, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false, if_true, ad, ng, da, dn, ba, bn] at h
    rw [h1, h2, h3, h4, deriv, deriv] at h
    simp [signAct, ad, ng, ra, la, ln, rn] at h ⊢
    solve | apply compareEq A h; abel | apply compareEq A h.symm; abel

abbrev V := ℤ × ℤ × ℤ
def m (x y : V) : V :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1, x.1*y.2.2 + x.2.2*y.1)
def d (x : V) : V := (x.2.2, 0, 0)
def gr (p : Bool) (x : V) : Prop :=
  if p then x.1 = 0 ∧ x.2.1 = 0 else x.2.2 = 0

def witness : BVAlgebra where
  Carrier := V
  zero := 0
  one := (1,0,0)
  add := (· + ·)
  neg := (- ·)
  mul := m
  delta := d
  isHom := gr
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := by intros; ext <;> simp [m] <;> ring
  one_mul := by intro x; simp [m]
  left_distrib := by intros; ext <;> simp [m] <;> ring
  right_distrib := by intros; ext <;> simp [m] <;> ring
  hom_zero := by intro p; cases p <;> simp [gr]
  hom_one := rfl
  hom_add := by intro p a b ha hb; cases p <;> simp_all [gr]
  hom_neg := by intro p a ha; cases p <;> simp_all [gr]
  hom_mul := by intro p q a b ha hb; cases p <;> cases q <;> simp_all [gr, m]
  hom_delta := by intro p a ha; cases p <;> simp_all [gr, d]
  mul_comm_graded := by
    intro p q a b ha hb
    cases p <;> cases q <;> ext <;> simp_all [gr, m, signAct, mul_comm, add_comm]
  delta_add := by intros; simp [d, Prod.mk_add_mk]
  delta_one := rfl
  delta_sq := by intro x; rfl
  delta_second_order := by
    intro p q r a b c ha hb hc
    cases p <;> cases q <;> cases r <;>
      simp_all [gr, m, d, signAct, Prod.mk_add_mk, Prod.neg_mk] <;>
      (try constructor) <;> ring

end OMA.Aux_mo_420727

open OMA.Aux_mo_420727 in
theorem OMA.solution : type_of% @OMA.S_mo_420727.main := by
  refine ⟨fun A => hom A, fun A => anti A, fun A => leib A, ?_, fun A => jac A, ?_⟩
  · intro A p q a b _ _
    exact deriv A p a b
  · refine ⟨witness, true, false, (0,0,1), (0,1,0), ⟨rfl,rfl⟩, rfl, ?_⟩
    change ((0,1,0) : V) ≠ 0
    decide
