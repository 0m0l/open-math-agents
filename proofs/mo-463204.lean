import OMAStatements.S_mo_463204
import Mathlib

-- Problem: mo-463204
-- Upstream: https://mathoverflow.net/questions/463204
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_463204
namespace OMA.Aux_mo_463204

theorem vanish (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U ∧
    thomObstruction A W.U = A.zero := by
  let : Std.Associative A.mul := ⟨A.mul_assoc⟩
  let : Std.Commutative A.mul := ⟨A.mul_comm⟩
  have zm (x) : A.mul A.zero x = A.zero := by rw [A.mul_comm, A.mul_zero]
  have az (x) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
  have h : A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U := by
    rw [W.Sq2_U, A.Sq_mul W.w2_deg W.U_deg]
    simp only [f2Sum, Nat.reduceSub, A.Sq_gt W.U_deg (show 3 < 4 by decide),
      A.Sq_gt W.w2_deg (show 2 < 3 by decide), A.Sq_gt W.w2_deg (show 2 < 4 by decide),
      A.mul_zero, zm, A.zero_add, az, W.Sq1_w2, W.Sq3_U, W.Sq2_U, A.Sq_top W.w2_deg, powA]
    rw [A.mul_comm (A.add _ _), A.left_distrib, A.add_comm]
    congr 1 <;> ac_rfl
  refine ⟨h, ?_⟩
  have u := (A.Sq_top W.U_deg).symm.trans W.Sq3_U
  unfold thomObstruction
  rw [h, W.Sq2_U]
  simp only [powA]
  rw [A.mul_comm (A.add _ _) W.U, A.left_distrib, A.left_distrib]
  have e : A.mul (A.mul W.U W.U) (A.mul W.U (A.mul W.w3 W.w3)) =
      A.mul (A.mul (A.mul (A.mul W.U W.U) W.U) W.U) W.U := by
    calc
      _ = A.mul (A.mul W.w3 W.U) (A.mul (A.mul W.w3 W.U) W.U) := by ac_rfl
      _ = _ := by rw [← u]; ac_rfl
  rw [e, A.add_comm (A.mul _ (A.mul W.U (A.mul (A.mul W.w2 W.w2) W.w2))) _,
    ← A.add_assoc, A.add_self, A.zero_add]
  convert A.add_self _ using 2
  ac_rfl

theorem parity (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3)
    (c : G.Carrier) (ν : Int) :
    R.red2 (zsmul G ν c) = if ν % 2 = 0 then A.zero else R.red2 c := by
  have hn (n : Nat) : R.red2 (OMA.S_mo_463204.nsmul G n c) =
      if n % 2 = 0 then A.zero else R.red2 c := by
    induction n with
    | zero => exact R.map_zero
    | succ n ih =>
      rw [OMA.S_mo_463204.nsmul, R.map_add, ih]
      split_ifs <;> first | omega | exact A.add_self _ | exact A.zero_add _
  cases ν with
  | ofNat n => rw [zsmul, hn]; change _ = if (n : Int) % 2 = 0 then _ else _; split_ifs <;> first | rfl | omega
  | negSucc n => rw [zsmul, R.map_neg, hn]; split_ifs <;> first | rfl | omega

theorem obstruct (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3)
    (c : G.Carrier) (hc : thomObstruction A (R.red2 c) ≠ A.zero)
    (ν : Int) (ho : ν % 2 ≠ 0) : ¬ AdmitsCodim3Lift G A R (zsmul G ν c) := by
  rintro ⟨M,W,f,h⟩
  rw [parity, if_neg ho] at h
  apply hc
  rw [← h, ← f.map_zero, ← (vanish M W).2]
  simp only [thomObstruction, powA, f.map_add, f.map_mul, f.map_Sq]

structure V where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def z : V := ⟨false,false,false,false,false⟩
def plus (x y : V) : V := ⟨x.a ^^ y.a,x.b ^^ y.b,x.c ^^ y.c,x.d ^^ y.d,x.e ^^ y.e⟩
def prod (w : Bool) (x y : V) : V :=
  if w then ⟨false,false,x.a && y.a,(x.a && y.b) ^^ (x.b && y.a),x.b && y.b⟩
  else ⟨false,x.a && y.a,(x.a && y.b) ^^ (x.b && y.a),
    (x.a && y.c) ^^ (x.b && y.b) ^^ (x.c && y.a),
    (x.a && y.d) ^^ (x.b && y.c) ^^ (x.c && y.b) ^^ (x.d && y.a)⟩

theorem assoc (w : Bool) (x y t : V) : prod w (prod w x y) t = prod w x (prod w y t) := by
  cases w <;> simp only [prod, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
    Bool.false_eq_true, if_false, if_true, Bool.false_and, Bool.and_false,
    Bool.false_xor, Bool.xor_false, V.mk.injEq]
  simp only [Bool.and_comm, Bool.and_left_comm, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, and_true, eq_self]

def sq (w : Bool) (k : Nat) (x : V) : V :=
  match k with
  | 0 => x
  | 1 => if w then ⟨false,x.a,false,false,x.d⟩ else z
  | 2 => if w then ⟨false,false,x.a,x.b,x.c⟩ else z
  | 3 => if w then ⟨false,false,false,false,x.b⟩ else ⟨false,x.a,false,x.c,false⟩
  | 6 => if w then z else ⟨false,false,false,x.b,x.c⟩
  | _ => z

def unitV (i : Fin 5) : V := ⟨i == 0,i == 1,i == 2,i == 3,i == 4⟩
def deg (w : Bool) (i : Fin 5) := if w then i.val + 2 else 3 * (i.val + 1)
def graded (w : Bool) (n : Nat) (x : V) := x = z ∨ ∃ i, n = deg w i ∧ x = unitV i
instance (w n x) : Decidable (graded w n x) := by unfold graded; infer_instance

def cart (w : Bool) (x y : V) (k : Nat) :=
  sq w k (prod w x y) = f2Sum z plus (k+1) (fun a => prod w (sq w a x) (sq w (k-a) y))
instance (w x y k) : Decidable (cart w x y k) := by unfold cart; infer_instance

theorem finiteCart (w : Bool) (i j : Fin 5) :
    ∀ k : Fin 13, cart w (unitV i) (unitV j) k := by
  cases w <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem pc (w : Bool) (x y : V) : prod w x y = prod w y x := by
  cases w <;> simp only [prod, Bool.false_eq_true, if_false, if_true, V.mk.injEq] <;>
    simp only [Bool.and_comm, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, and_true, eq_self]

theorem pd (w : Bool) (x y t : V) : prod w x (plus y t) = plus (prod w x y) (prod w x t) := by
  cases w <;> simp only [prod, plus, Bool.and_xor_distrib_left, Bool.false_eq_true,
    if_false, if_true, Bool.false_xor, V.mk.injEq] <;> simp only [Bool.and_comm, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm, and_true, eq_self]

theorem pz (w : Bool) (x : V) : prod w x z = z := by cases w <;> simp [prod,z]
theorem sz (w : Bool) (k : Nat) : sq w k z = z := by
  cases w <;> unfold sq <;> split <;> rfl
theorem large (w : Bool) (k : Nat) (x : V) (h : 6 < k) : sq w k x = z := by
  unfold sq
  split <;> first | rfl | omega

theorem sumzero (n : Nat) (f : Nat → V) (h : ∀ i, f i = z) : f2Sum z plus n f = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [f2Sum, ih, h]; rfl

theorem cartAll (w : Bool) (x y : V) (k : Nat) (i j : Nat)
    (hx : graded w i x) (hy : graded w j y) : cart w x y k := by
  unfold cart
  rcases hx with rfl | ⟨a,rfl,rfl⟩
  · rw [pc,pz,sz]
    symm
    apply sumzero
    intro b
    rw [sz,pc,pz]
  rcases hy with rfl | ⟨b,rfl,rfl⟩
  · rw [pz,sz]
    symm
    apply sumzero
    intro t
    rw [sz,pz]
  by_cases hk : k < 13
  · exact finiteCart w a b ⟨k,hk⟩
  rw [large w k _ (by omega)]
  symm
  apply sumzero
  intro t
  by_cases ht : 6 < t
  · rw [large w t _ ht, pc, pz]
  rw [large w (k-t) _ (by omega), pz]

theorem basisSq (w : Bool) (i : Fin 5) (k : Nat) :
    graded w (deg w i + k) (sq w k (unitV i)) ∧
    (deg w i < k → sq w k (unitV i) = z) := by
  by_cases h : k < 7
  · have aux : ∀ t : Fin 7, graded w (deg w i + t.val) (sq w t.val (unitV i)) ∧
        (deg w i < t.val → sq w t.val (unitV i) = z) := by
      cases w <;> fin_cases i <;> decide +kernel
    exact aux ⟨k,h⟩
  rw [large w k _ (by omega)]
  exact ⟨Or.inl rfl, fun _ => rfl⟩

theorem plusSelf (x : V) : plus x x = z := by simp [plus,z]
theorem plusZ (x : V) : plus z x = x := by simp [plus,z]
theorem plusC (x y : V) : plus x y = plus y x := by
  simp only [plus, Bool.xor_comm]
theorem plusA (x y t : V) : plus (plus x y) t = plus x (plus y t) := by
  simp only [plus, Bool.xor_assoc]

def model (w : Bool) : GradedF2SteenrodAlg where
  Carrier := V
  zero := z
  add := plus
  mul := prod w
  add_assoc := plusA
  add_comm := plusC
  zero_add := plusZ
  add_self := plusSelf
  mul_assoc := assoc w
  mul_comm := pc w
  left_distrib := pd w
  mul_zero := pz w
  InDeg := graded w
  zero_inDeg _ := Or.inl rfl
  add_inDeg := by
    intro d x y hx hy
    rcases hx with rfl | ⟨i,rfl,rfl⟩
    · rwa [plusZ]
    rcases hy with rfl | ⟨j,h,rfl⟩
    · rw [plusC,plusZ]; exact Or.inr ⟨i,rfl,rfl⟩
    have e : i = j := by apply Fin.ext; cases w <;> simp [deg] at h <;> omega
    rw [e,plusSelf]
    exact Or.inl rfl
  mul_inDeg := by
    intro i j x y hx hy
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · rw [pc,pz]; exact Or.inl rfl
    rcases hy with rfl | ⟨b,rfl,rfl⟩
    · rw [pz]; exact Or.inl rfl
    cases w <;> fin_cases a <;> fin_cases b <;> decide +kernel
  Sq := sq w
  Sq_inDeg := by
    intro i k x hx
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · exact Or.inl (sz w k)
    exact (basisSq w a k).1
  Sq_zero _ := rfl
  Sq_add := by
    intro k x y
    cases w <;> unfold sq <;> split <;> rfl
  Sq_top := by
    intro i x hx
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · rw [sz,pz]
    cases w <;> fin_cases a <;> rfl
  Sq_gt := by
    intro i k x hx
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · exact fun _ => sz w k
    exact (basisSq w a k).2
  Sq_mul := by
    intro i j k x y hx hy
    exact cartAll w x y k i j hx hy

def group2 : AbGrp where
  Carrier := Bool
  zero := false
  add := (· ^^ ·)
  neg := id
  add_assoc := Bool.xor_assoc
  add_comm := Bool.xor_comm
  zero_add := Bool.false_xor
  neg_add_cancel := Bool.xor_self

def reduction : Mod2Reduction group2 (model false) 3 where
  red2 x := ⟨x,false,false,false,false⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl
  map_deg := by
    intro x
    change Bool at x
    cases x
    · exact Or.inl rfl
    exact Or.inr ⟨0,rfl,rfl⟩

def wu : WuThomMSO3 (model true) where
  U := unitV 1
  w2 := unitV 0
  w3 := unitV 1
  U_deg := Or.inr ⟨1,rfl,rfl⟩
  w2_deg := Or.inr ⟨0,rfl,rfl⟩
  w3_deg := Or.inr ⟨1,rfl,rfl⟩
  Sq1_U := rfl
  Sq2_U := rfl
  Sq3_U := rfl
  Sq1_w2 := rfl

theorem atZero (A : GradedF2SteenrodAlg) : thomObstruction A A.zero = A.zero := by
  have hz (k : Nat) : A.Sq k A.zero = A.zero := by
    calc
      _ = A.Sq k (A.add A.zero A.zero) := by rw [A.add_self]
      _ = _ := by rw [A.Sq_add, A.add_self]
  simp only [thomObstruction, powA, hz, A.mul_zero, A.add_self]

end OMA.Aux_mo_463204
open OMA.Aux_mo_463204

theorem OMA.solution : type_of% @OMA.S_mo_463204.main := by
  refine ⟨vanish, ?_, obstruct, ?_, ?_⟩
  · intro G A R c n
    rw [parity]
    constructor
    · intro h
      rw [if_neg h]
      exact ⟨rfl,rfl⟩
    intro h
    rw [if_pos h]
    exact ⟨rfl,atZero A⟩
  · have hn : thomObstruction (model false) (reduction.red2 true) ≠ (model false).zero := by
      change unitV 4 ≠ z
      decide
    exact ⟨group2, model false, reduction, true, Or.inr ⟨4,rfl,rfl⟩, hn,
      obstruct group2 (model false) reduction true hn⟩
  · refine ⟨model true, wu, ?_, ?_, ?_, (vanish _ wu).2⟩
    · change unitV 1 ≠ z
      decide
    · change unitV 3 ≠ z
      decide
    · change unitV 4 ≠ z
      decide
