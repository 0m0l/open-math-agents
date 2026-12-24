import OMAStatements.S_mo_368758
import Mathlib

-- Problem: mo-368758
-- Upstream: https://mathoverflow.net/questions/368758
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_368758
namespace OMA.Aux_mo_368758

variable (A : OnePeriodicGradedCommRing)

lemma two (k : ℤ) (x : A.R k) : A.add x x = A.zero k := by
  have hn : A.one = A.neg A.one := by
    have h := A.mul_comm A.u A.uInv
    change A.mul A.u A.uInv = A.neg (A.mul A.uInv A.u) at h
    rwa [A.u_mul_uInv, A.uInv_mul_u] at h
  have ho : A.add A.one A.one = A.zero 0 := by
    exact (congrArg (fun t => A.add t A.one) hn).trans (A.add_left_neg A.one)
  have hx := A.mul_comm x A.one
  rw [if_neg (by simp [koszulOdd])] at hx
  let y := A.mul x (A.zero 0)
  have hy : A.add y y = y := (A.left_distrib x _ _).symm.trans
    (congrArg (A.mul x) (A.zero_add _))
  have hz : y = A.zero (k + 0) := calc
    y = A.add (A.add (A.neg y) y) y := by rw [A.add_left_neg, A.zero_add]
    _ = A.zero (k + 0) := by rw [A.add_assoc, hy, A.add_left_neg]
  have h : A.add (A.mul x A.one) (A.mul x A.one) = A.zero (k + 0) :=
    (A.left_distrib x _ _).symm.trans ((congrArg (A.mul x) ho).trans hz)
  have transport {i j : ℤ} (e : i = j) (z : A.R i)
      (hz' : A.add z z = A.zero i) :
      A.add (cast (congrArg A.R e) z) (cast (congrArg A.R e) z) = A.zero j := by
    subst j
    exact hz'
  have h' := transport (Int.add_comm k 0) _ h
  rw [hx] at h'
  have h'' := transport (Int.zero_add k) _ h'
  rwa [A.one_mul] at h''

def Total := Σ k, A.R k
def tag {k : ℤ} (x : A.R k) : Total A := ⟨k,x⟩

lemma inj {k : ℤ} {x y : A.R k} (h : tag A x = tag A y) : x = y :=
  eq_of_heq (Sigma.mk.inj h).2

lemma shift {p q : ℤ} (h : p = q) (x : A.R p) :
    tag A (cast (congrArg A.R h) x) = tag A x := by subst q; rfl

instance : Mul (Total A) := ⟨fun x y => tag A (A.mul x.2 y.2)⟩
instance : One (Total A) := ⟨tag A A.one⟩

lemma prod {p q : ℤ} (x : A.R p) (y : A.R q) :
    tag A (A.mul x y) = tag A x * tag A y := rfl

lemma comm (x y : Total A) : x * y = y * x := by
  obtain ⟨p,x⟩ := x
  obtain ⟨q,y⟩ := y
  change tag A (A.mul x y) = tag A (A.mul y x)
  rw [← shift A (Int.add_comm p q), A.mul_comm]
  split
  · have hn := A.add_left_neg (A.mul y x)
    let z := A.mul y x
    have h : A.neg z = z := calc
      A.neg z = A.add (A.neg z) (A.add z z) := by
        rw [two, A.add_comm, A.zero_add]
      _ = z := by rw [← A.add_assoc, A.add_left_neg, A.zero_add]
    exact congrArg (tag A) h
  · rfl

lemma left (x : Total A) : 1 * x = x := by
  obtain ⟨k,x⟩ := x
  change tag A (A.mul A.one x) = tag A x
  rw [← shift A (Int.zero_add k), A.one_mul]

instance : CommMonoid (Total A) where
  mul_comm := comm A
  one_mul := left A
  mul_one x := (comm A x 1).trans (left A x)
  mul_assoc := by
    rintro ⟨p,x⟩ ⟨q,y⟩ ⟨r,z⟩
    change tag A (A.mul (A.mul x y) z) = tag A (A.mul x (A.mul y z))
    rw [← shift A (Int.add_assoc p q r), A.mul_assoc]

def U : (Total A)ˣ where
  val := tag A A.u
  inv := tag A A.uInv
  val_inv := congrArg (tag A) A.u_mul_uInv
  inv_val := congrArg (tag A) A.uInv_mul_u

lemma power (k : ℤ) : tag A (unitPow A k) = ↑(U A ^ k) := by
  have pos (n : ℕ) : tag A (unitPowPos A n) = ↑(U A ^ n) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [unitPowPos, prod, ih, pow_succ]; rfl
  have neg (n : ℕ) : tag A (unitPowNeg A n) = ↑((U A)⁻¹ ^ n) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [unitPowNeg, shift, prod, ih, pow_succ] <;> first | rfl | omega
  cases k with
  | ofNat n => rw [unitPow, pos, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n => rw [unitPow, shift, neg, zpow_negSucc, inv_pow]; omega

lemma lm (k : ℤ) (r : A.R 0) :
    tag A (laurentMap A k r) = tag A r * ↑(U A ^ k) := by
  rw [laurentMap, shift A (Int.zero_add k), prod, power]

def back (k : ℤ) (x : A.R k) : A.R 0 :=
  cast (congrArg A.R (add_neg_cancel k)) (A.mul x (unitPow A (-k)))

lemma bm (k : ℤ) (x : A.R k) :
    tag A (back A k x) = tag A x * ↑(U A ^ (-k)) := by
  rw [back, shift A (add_neg_cancel k), prod, power]

lemma constCast {i j : ℤ} (h : i = j) (x : Bool) :
    cast (congrArg (fun _ => Bool) h) x = x := by subst j; rfl

def model : OnePeriodicGradedCommRing where
  R _ := Bool
  zero _ := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by intros _ a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intros _ a; cases a <;> rfl
  add_comm := by intros _ a b; cases a <;> cases b <;> rfl
  add_left_neg := by intros _ a; cases a <;> rfl
  one_mul := by intro q a; rw [constCast (Int.zero_add q)]; cases a <;> rfl
  mul_assoc := by
    intro p q r a b c
    rw [constCast (Int.add_assoc p q r)]
    cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by
    intro p q a b
    rw [constCast (Int.add_comm p q)]
    split <;> cases a <;> cases b <;> rfl
  left_distrib := by intro _ _ a b c; cases a <;> cases b <;> cases c <;> rfl
  u := true
  uInv := true
  u_mul_uInv := rfl
  uInv_mul_u := rfl

end OMA.Aux_mo_368758

open OMA.Aux_mo_368758

theorem OMA.solution : type_of% @OMA.S_mo_368758.main := by
  refine ⟨?_, ?_, ?_, ?_, model, by intro h; cases h⟩
  · intro α E
    have eq (x y : α) : E.op1 x y = E.op2 x y := by
      simpa only [E.op2_right_id, E.op2_left_id, E.op1_left_id, E.op1_right_id]
        using E.interchange x E.e E.e y
    refine ⟨eq, ?_, ?_⟩
    · intro x y
      simpa only [E.op2_right_id, E.op2_left_id, E.op1_left_id, E.op1_right_id, ← eq]
        using E.interchange E.e x y E.e
    · intro x y z
      simpa only [E.op1_left_id, E.op1_right_id, ← eq] using E.interchange x y E.e z
  · intro C Y
    let e : Bijection ℤ ℤ := ⟨fun i => i - 1, fun i => i + 1,
      fun i => by omega, fun i => by omega⟩
    refine ⟨C.equiv_trans (C.loop_prod _ _) (C.equiv_trans (C.prod_map ?_)
      (C.prod_reindex e Y.space))⟩
    intro i
    simpa [e] using Y.bond (i - 1)
  · intro C d Y
    cases d with
    | zero => exact (Nat.lt_irrefl _ Y.hd).elim
    | succ n =>
      let f := finRotate (n + 1)
      let e : Bijection _ _ := ⟨f, f.symm, f.symm_apply_apply, f.apply_symm_apply⟩
      let F := fun i : Fin (n+1) => iterLoop C i.val Y.base
      refine ⟨C.equiv_trans (C.loop_prod _ F) (C.equiv_trans (C.prod_map ?_)
        (C.prod_reindex e F))⟩
      intro i
      change C.Equiv (iterLoop C (i.val + 1) Y.base)
        (iterLoop C (finRotate (n+1) i).val Y.base)
      rw [finRotate_apply, Fin.val_add_one]
      split
      · subst i; exact Y.period
      · exact C.equiv_refl _
  · intro A
    refine ⟨two A, ?_, ?_, ?_⟩
    · intro k
      refine ⟨back A k, ?_, ?_⟩
      · intro r
        apply inj A
        rw [bm, lm, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
          zpow_zero, Units.val_one, mul_one]
      · intro x
        apply inj A
        rw [lm, bm, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, mul_one]
    · intro k r s
      have h (t : A.R 0) : laurentMap A k t =
          cast (congrArg A.R (Int.add_zero k)) (A.mul (unitPow A k) t) := by
        apply inj A
        rw [lm, shift A (Int.add_zero k), prod, power, mul_comm]
      rw [h, h, h, A.left_distrib]
      have transport {i j : ℤ} (e : i = j) (x y : A.R i) :
          cast (congrArg A.R e) (A.add x y) =
            A.add (cast (congrArg A.R e) x) (cast (congrArg A.R e) y) := by
        subst j; rfl
      exact transport (Int.add_zero k) _ _
    · intro p q r s
      apply inj A
      rw [lm, prod, prod, lm, lm, zpow_add, Units.val_mul]
      ac_rfl
