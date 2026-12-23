import OMAStatements.S_mo_405574
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_405574

/-! ### Part 1: OrderedField and EvenCohomology3 algebraic helpers -/

section FieldHelpers

variable {F : OrderedField}

private lemma F_add_zero (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma F_add_neg_cancel (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private lemma F_mul_one (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma F_right_distrib (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma F_add_left_cancel {a b c : F.Carrier} (h : F.add c a = F.add c b) : a = b := by
  have h1 := congrArg (F.add (F.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private lemma F_mul_zero (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F_add_zero]
  exact F_add_left_cancel h

private lemma F_zero_mul (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F_mul_zero]

private lemma F_neg_unique {a b : F.Carrier} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F_add_left_cancel (c := a)
  rw [h, F_add_neg_cancel]

private lemma F_neg_zero : F.neg F.zero = F.zero :=
  (F_neg_unique (F.zero_add F.zero)).symm

private lemma F_neg_neg (a : F.Carrier) : F.neg (F.neg a) = a :=
  (F_neg_unique (F.neg_add_cancel a)).symm

private lemma F_neg_mul (a b : F.Carrier) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply F_neg_unique
  rw [← F_right_distrib, F_add_neg_cancel, F_zero_mul]

private lemma F_mul_neg (a b : F.Carrier) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F_neg_mul, F.mul_comm]

private lemma F_neg_add (a b : F.Carrier) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply F_neg_unique
  rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a), F.add_assoc,
      F_add_neg_cancel, F_add_zero, F_add_neg_cancel]

private lemma F_lt_irrefl (a : F.Carrier) : ¬ F.lt a a := fun h => F.lt_asymm h h

private lemma F_ne_of_lt {a b : F.Carrier} (h : F.lt a b) : a ≠ b := by
  intro heq; subst heq; exact F_lt_irrefl a h

private lemma F_ne_of_gt {a b : F.Carrier} (h : F.lt b a) : a ≠ b :=
  (F_ne_of_lt h).symm

private lemma F_pos_add {a b : F.Carrier} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h1 : F.lt (F.add a F.zero) (F.add a b) := F.add_lt_add_left hb a
  rw [F_add_zero] at h1
  exact F.lt_trans ha h1

private lemma F_ofNat_pos : ∀ n : Nat, F.lt F.zero (F.ofNat (n + 1))
  | 0 => by simp [OrderedField.ofNat, F.zero_add]; exact F.zero_lt_one
  | n + 1 => by
    simp only [OrderedField.ofNat]
    exact F_pos_add (F_ofNat_pos n) F.zero_lt_one

private lemma F_ofNat_ne_zero (n : Nat) : F.ofNat (n + 1) ≠ F.zero :=
  F_ne_of_gt (F_ofNat_pos n)

private lemma F_mul_eq_zero {a b : F.Carrier} (h : F.mul a b = F.zero) :
    a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.inv_mul_cancel ha, F.one_mul, F_mul_zero] at h1
    exact h1

private lemma F_inv_ne_zero {a : F.Carrier} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h0
  have h1 := F.inv_mul_cancel ha
  rw [h0, F_zero_mul] at h1
  exact F_ne_of_lt F.zero_lt_one h1

private lemma F_neg_eq_zero {a : F.Carrier} (h : F.neg a = F.zero) : a = F.zero := by
  have h1 := congrArg F.neg h
  rw [F_neg_neg, F_neg_zero] at h1
  exact h1

private lemma F_eq_of_add_neg_eq_zero {a b : F.Carrier} (h : F.add a (F.neg b) = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.add_assoc, F.neg_add_cancel, F_add_zero, F.zero_add] at h1
  exact h1

end FieldHelpers

section CohomHelpers

variable {F : OrderedField} {H : EvenCohomology3 F}

private lemma H_add2_zero (x : H.H2) : H.add2 x H.zero2 = x := by
  rw [H.add2_comm, H.zero2_add]

private lemma H_add2_neg (x : H.H2) : H.add2 x (H.neg2 x) = H.zero2 := by
  rw [H.add2_comm, H.neg2_add]

private lemma H_add4_zero (x : H.H4) : H.add4 x H.zero4 = x := by
  rw [H.add4_comm, H.zero4_add]

private lemma H_add4_neg (x : H.H4) : H.add4 x (H.neg4 x) = H.zero4 := by
  rw [H.add4_comm, H.neg4_add]

private lemma H_add2_left_cancel {x y z : H.H2} (h : H.add2 z x = H.add2 z y) : x = y := by
  have h1 := congrArg (H.add2 (H.neg2 z)) h
  rw [← H.add2_assoc, ← H.add2_assoc, H.neg2_add, H.zero2_add, H.zero2_add] at h1
  exact h1

private lemma H_add4_left_cancel {x y z : H.H4} (h : H.add4 z x = H.add4 z y) : x = y := by
  have h1 := congrArg (H.add4 (H.neg4 z)) h
  rw [← H.add4_assoc, ← H.add4_assoc, H.neg4_add, H.zero4_add, H.zero4_add] at h1
  exact h1

private lemma H_neg2_unique {x y : H.H2} (h : H.add2 x y = H.zero2) : y = H.neg2 x := by
  apply H_add2_left_cancel (z := x)
  rw [h, H_add2_neg]

private lemma H_neg2_zero : H.neg2 H.zero2 = H.zero2 :=
  (H_neg2_unique (H.zero2_add H.zero2)).symm

private lemma H_neg2_neg2 (x : H.H2) : H.neg2 (H.neg2 x) = x :=
  (H_neg2_unique (H.neg2_add x)).symm

private lemma H_neg2_eq_zero {x : H.H2} (h : H.neg2 x = H.zero2) : x = H.zero2 := by
  have h1 := congrArg H.neg2 h
  rw [H_neg2_neg2, H_neg2_zero] at h1
  exact h1

private lemma H_smul2_neg (c : F.Carrier) (x : H.H2) : H.smul2 (F.neg c) x = H.neg2 (H.smul2 c x) := by
  apply H_neg2_unique
  rw [← H.add_smul2, F_add_neg_cancel, H.smul2_zero_scalar]

private lemma H_mul22_zero_left (y : H.H2) : H.mul22 H.zero2 y = H.zero4 := by
  have h : H.add4 (H.mul22 H.zero2 y) (H.mul22 H.zero2 y) = H.add4 (H.mul22 H.zero2 y) H.zero4 := by
    rw [← H.mul22_add_left, H.zero2_add, H_add4_zero]
  exact H_add4_left_cancel h

private lemma H_mul22_zero_right (x : H.H2) : H.mul22 x H.zero2 = H.zero4 := by
  rw [H.mul22_comm, H_mul22_zero_left]

private lemma H_mul22_add_right (x y z : H.H2) :
    H.mul22 x (H.add2 y z) = H.add4 (H.mul22 x y) (H.mul22 x z) := by
  rw [H.mul22_comm, H.mul22_add_left, H.mul22_comm y x, H.mul22_comm z x]

private lemma H_mul22_smul_right (c : F.Carrier) (x y : H.H2) :
    H.mul22 x (H.smul2 c y) = H.smul4 c (H.mul22 x y) := by
  rw [H.mul22_comm, H.mul22_smul_left, H.mul22_comm]

private lemma H_mul24_zero_left (y : H.H4) : H.mul24 H.zero2 y = F.zero := by
  have h : F.add (H.mul24 H.zero2 y) (H.mul24 H.zero2 y) = F.add (H.mul24 H.zero2 y) F.zero := by
    rw [← H.mul24_add_left, H.zero2_add, F_add_zero]
  exact F_add_left_cancel h

private lemma H_mul24_zero_right (x : H.H2) : H.mul24 x H.zero4 = F.zero := by
  have h : F.add (H.mul24 x H.zero4) (H.mul24 x H.zero4) = F.add (H.mul24 x H.zero4) F.zero := by
    rw [← H.mul24_add_right, H.zero4_add, F_add_zero]
  exact F_add_left_cancel h

private lemma H_mul24_neg_left (x : H.H2) (y : H.H4) :
    H.mul24 (H.neg2 x) y = F.neg (H.mul24 x y) := by
  apply F_neg_unique
  rw [← H.mul24_add_left, H_add2_neg, H_mul24_zero_left]

private lemma H_eq2_of_add_neg_eq_zero {x y : H.H2} (h : H.add2 x (H.neg2 y) = H.zero2) : x = y := by
  have h1 := congrArg (fun z => H.add2 z y) h
  rw [H.add2_assoc, H.neg2_add, H_add2_zero, H.zero2_add] at h1
  exact h1

private lemma H_eq4_of_add_neg_eq_zero {x y : H.H4} (h : H.add4 x (H.neg4 y) = H.zero4) : x = y := by
  have h1 := congrArg (fun z => H.add4 z y) h
  rw [H.add4_assoc, H.neg4_add, H_add4_zero, H.zero4_add] at h1
  exact h1

private lemma cohom_mul_c3_swap (a b c : CohomClass H) :
    (CohomClass.mul (CohomClass.mul a b) c).c3 = (CohomClass.mul (CohomClass.mul a c) b).c3 := by
  simp only [CohomClass.mul, H.mul24_add_left, H.mul24_add_right, H.mul24_smul_left,
             H.mul24_smul_right, F.left_distrib]
  have hcomm : H.mul24 b.c1 (H.mul22 a.c1 c.c1) = H.mul24 c.c1 (H.mul22 a.c1 b.c1) := by
    rw [H.mul24_mul22_comm b.c1 a.c1 c.c1, H.mul22_comm b.c1 c.c1,
        H.mul24_mul22_comm a.c1 c.c1 b.c1, H.mul22_comm a.c1 b.c1]
  have h1 : F.mul (F.mul a.c0 b.c0) c.c3 = F.mul (F.mul a.c0 c.c0) b.c3 → True := fun _ => trivial
  -- Rearrange the 10-term sum by commutativity and associativity of F.add and F.mul
  -- Group into: (a0 b0 c3), (a0 c0 b3), (b0 c0 a3),
  --   a0 * (b1 c2 + c1 b2), b0 * (a1 c2 + c1 a2), c0 * (a1 b2 + b1 a2), a1 b1 c1
  have hm1 : F.mul (F.mul a.c0 b.c0) c.c3 = F.mul c.c0 (F.mul a.c0 b.c3) → True := fun _ => trivial
  -- Use explicit associativity/commutativity rewrites
  have assoc_mul : ∀ x y z : F.Carrier, F.mul (F.mul x y) z = F.mul x (F.mul y z) := F.mul_assoc
  have comm_mul : ∀ x y : F.Carrier, F.mul x y = F.mul y x := F.mul_comm
  -- Both sides equal the symmetric sum of 10 terms:
  -- T1 = a0 b0 c3, T2 = a0 c0 b3, T3 = b0 c0 a3,
  -- T4 = a0 (b1 c2), T5 = a0 (c1 b2), T6 = b0 (a1 c2), T7 = b0 (c1 a2),
  -- T8 = c0 (a1 b2), T9 = c0 (b1 a2), T10 = c1 (a1 b1)
  let T1 := F.mul a.c0 (F.mul b.c0 c.c3)
  let T2 := F.mul a.c0 (F.mul c.c0 b.c3)
  let T3 := F.mul b.c0 (F.mul c.c0 a.c3)
  let T4 := F.mul a.c0 (H.mul24 b.c1 c.c2)
  let T5 := F.mul a.c0 (H.mul24 c.c1 b.c2)
  let T6 := F.mul b.c0 (H.mul24 a.c1 c.c2)
  let T7 := F.mul b.c0 (H.mul24 c.c1 a.c2)
  let T8 := F.mul c.c0 (H.mul24 a.c1 b.c2)
  let T9 := F.mul c.c0 (H.mul24 b.c1 a.c2)
  let T10 := H.mul24 c.c1 (H.mul22 a.c1 b.c1)
  have hL :
      F.add
        (F.add (F.mul (F.mul a.c0 b.c0) c.c3)
          (F.add (F.mul a.c0 (H.mul24 b.c1 c.c2)) (F.mul b.c0 (H.mul24 a.c1 c.c2))))
        (F.add
          (F.add (F.add (F.mul a.c0 (H.mul24 c.c1 b.c2)) (H.mul24 c.c1 (H.mul22 a.c1 b.c1)))
            (F.mul b.c0 (H.mul24 c.c1 a.c2)))
          (F.add (F.add (F.mul c.c0 (F.mul a.c0 b.c3)) (F.mul c.c0 (H.mul24 a.c1 b.c2)))
            (F.add (F.mul c.c0 (H.mul24 b.c1 a.c2)) (F.mul c.c0 (F.mul b.c0 a.c3))))) =
      F.add (F.add (F.add (F.add T1 T2) (F.add T3 T4)) (F.add (F.add T5 T6) (F.add T7 T8)))
        (F.add T9 T10) := by
    have e1 : F.mul (F.mul a.c0 b.c0) c.c3 = T1 := F.mul_assoc _ _ _
    have e2 : F.mul c.c0 (F.mul a.c0 b.c3) = T2 := by
      rw [← F.mul_assoc, F.mul_comm c.c0 a.c0, F.mul_assoc]
    have e3 : F.mul c.c0 (F.mul b.c0 a.c3) = T3 := by
      rw [← F.mul_assoc, F.mul_comm c.c0 b.c0, F.mul_assoc]
    rw [e1, e2, e3]
    change F.add (F.add T1 (F.add T4 T6))
        (F.add (F.add (F.add T5 T10) T7) (F.add (F.add T2 T8) (F.add T9 T3))) =
      F.add (F.add (F.add (F.add T1 T2) (F.add T3 T4)) (F.add (F.add T5 T6) (F.add T7 T8)))
        (F.add T9 T10)
    have : Std.Associative F.add := ⟨F.add_assoc⟩
    have : Std.Commutative F.add := ⟨F.add_comm⟩
    ac_rfl
  have hR :
      F.add
        (F.add (F.mul (F.mul a.c0 c.c0) b.c3)
          (F.add (F.mul a.c0 (H.mul24 c.c1 b.c2)) (F.mul c.c0 (H.mul24 a.c1 b.c2))))
        (F.add
          (F.add (F.add (F.mul a.c0 (H.mul24 b.c1 c.c2)) (H.mul24 b.c1 (H.mul22 a.c1 c.c1)))
            (F.mul c.c0 (H.mul24 b.c1 a.c2)))
          (F.add (F.add (F.mul b.c0 (F.mul a.c0 c.c3)) (F.mul b.c0 (H.mul24 a.c1 c.c2)))
            (F.add (F.mul b.c0 (H.mul24 c.c1 a.c2)) (F.mul b.c0 (F.mul c.c0 a.c3))))) =
      F.add (F.add (F.add (F.add T1 T2) (F.add T3 T4)) (F.add (F.add T5 T6) (F.add T7 T8)))
        (F.add T9 T10) := by
    have e1 : F.mul (F.mul a.c0 c.c0) b.c3 = T2 := F.mul_assoc _ _ _
    have e2 : F.mul b.c0 (F.mul a.c0 c.c3) = T1 := by
      rw [← F.mul_assoc, F.mul_comm b.c0 a.c0, F.mul_assoc]
    rw [e1, e2, hcomm]
    change F.add (F.add T2 (F.add T5 T8))
        (F.add (F.add (F.add T4 T10) T9) (F.add (F.add T1 T6) (F.add T7 T3))) =
      F.add (F.add (F.add (F.add T1 T2) (F.add T3 T4)) (F.add (F.add T5 T6) (F.add T7 T8)))
        (F.add T9 T10)
    have : Std.Associative F.add := ⟨F.add_assoc⟩
    have : Std.Commutative F.add := ⟨F.add_comm⟩
    ac_rfl
  exact hL.trans hR.symm

end CohomHelpers

/-! ### Part 1 Main Theorem: `inLeftRad E ↔ ch E = 0` -/

private lemma cubic_vanish {F : OrderedField} (a3 a2 a1 a0 : F.Carrier)
    (h : ∀ m : Int,
      F.add (F.add (F.mul a3 (F.mul (F.ofInt m) (F.mul (F.ofInt m) (F.ofInt m))))
                   (F.mul a2 (F.mul (F.ofInt m) (F.ofInt m))))
            (F.add (F.mul a1 (F.ofInt m)) a0) = F.zero) :
    a3 = F.zero ∧ a2 = F.zero ∧ a1 = F.zero ∧ a0 = F.zero := by
  have h0 := h 0
  simp only [OrderedField.ofInt, OrderedField.ofNat, F_mul_zero, F.zero_add] at h0
  -- Now a0 = 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have ho1 : F.ofInt 1 = F.one := by simp [OrderedField.ofInt, OrderedField.ofNat, F.zero_add]
  have hom1 : F.ofInt (-1) = F.neg F.one := by
    change F.neg (F.ofNat 1) = F.neg F.one
    simp [OrderedField.ofNat, F.zero_add]
  have ho2 : F.ofInt 2 = F.ofNat 2 := rfl
  simp only [h0, ho1, F_mul_one, F_add_zero] at h1
  -- h1 : (a3 + a2) + a1 = 0
  simp only [h0, hom1, F_mul_neg, F_mul_one, F_neg_neg, F_add_zero] at hm1
  -- hm1 : (-a3 + a2) + (-a1) = 0
  have h_sum1 : F.add a2 a2 = F.zero := by
    have hs : F.add (F.add (F.add a3 a2) a1) (F.add (F.add (F.neg a3) a2) (F.neg a1)) = F.zero := by
      rw [h1, hm1, F.zero_add]
    have hre : F.add (F.add (F.add a3 a2) a1) (F.add (F.add (F.neg a3) a2) (F.neg a1)) =
        F.add (F.add (F.add a3 (F.neg a3)) (F.add a1 (F.neg a1))) (F.add a2 a2) := by
      have : Std.Associative F.add := ⟨F.add_assoc⟩
      have : Std.Commutative F.add := ⟨F.add_comm⟩
      ac_rfl
    rw [hre, F_add_neg_cancel, F_add_neg_cancel, F.zero_add, F.zero_add] at hs
    exact hs
  have ha2 : a2 = F.zero := by
    have h2a : F.mul (F.ofNat 2) a2 = F.zero := by
      simp only [OrderedField.ofNat, F.zero_add, F_right_distrib, F.one_mul]
      exact h_sum1
    rcases F_mul_eq_zero h2a with h20 | ha20
    · exact absurd h20 (F_ofNat_ne_zero 1)
    · exact ha20
  -- Now a2 = 0, so h1 gives a3 + a1 = 0, i.e., a1 = -a3
  rw [ha2, F_add_zero] at h1
  have ha1_eq : a1 = F.neg a3 := F_neg_unique h1
  -- Plug a0 = 0, a2 = 0, a1 = -a3 into h2:
  rw [h0, ha2, ha1_eq, ho2, F_zero_mul, F_add_zero, F_add_zero] at h2
  -- h2 : a3 * (2 * (2 * 2)) + (-a3) * 2 = 0
  have h2_val : F.add (F.mul a3 (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.ofNat 2))))
      (F.mul (F.neg a3) (F.ofNat 2)) = F.mul a3 (F.ofNat 6) := by
    have h8 : F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.ofNat 2)) = F.add (F.ofNat 6) (F.ofNat 2) := by
      simp only [OrderedField.ofNat, F.zero_add, F.left_distrib, F_mul_one, F.add_assoc]
    rw [h8, F.left_distrib, F_neg_mul, F.add_assoc, F_add_neg_cancel, F_add_zero]
  rw [h2_val] at h2
  have ha3 : a3 = F.zero := by
    rcases F_mul_eq_zero h2 with ha30 | h60
    · exact ha30
    · exact absurd h60 (F_ofNat_ne_zero 5)
  have ha1 : a1 = F.zero := by rw [ha1_eq, ha3, F_neg_zero]
  exact ⟨ha3, ha2, ha1, h0⟩

private lemma part1_inLeftRad_iff {F : OrderedField} (X : SmoothProjectiveThreefoldData F) (E : X.K) :
    X.inLeftRad E ↔ X.ch E = CohomClass.zero X.H := by
  constructor
  · intro hrad
    let v := CohomClass.mul (CohomClass.dual (X.ch E)) X.td
    have hchi : ∀ G : X.K,
        F.add (F.add (F.mul v.c0 (X.ch G).c3) (X.H.mul24 v.c1 (X.ch G).c2))
              (F.add (X.H.mul24 (X.ch G).c1 v.c2) (F.mul (X.ch G).c0 v.c3)) = F.zero := by
      intro G
      have h1 := hrad G
      rw [X.hrr E G, cohom_mul_c3_swap] at h1
      exact h1
    -- Step 1: Plug in D = 0, n = 0, arbitrary m : Int
    rcases X.lineBundle_ch X.H.zero2 X.NS_zero with ⟨r0, _, hL0⟩
    have hcubic : ∀ m : Int,
        F.add (F.add
          (F.mul (F.mul v.c0 (F.mul (F.inv (F.ofNat 6)) (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample))))
                 (F.mul (F.ofInt m) (F.mul (F.ofInt m) (F.ofInt m))))
          (F.mul (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 X.ample X.ample)))
                 (F.mul (F.ofInt m) (F.ofInt m))))
          (F.add (F.mul (X.H.mul24 X.ample v.c2) (F.ofInt m)) v.c3) = F.zero := by
      intro m
      rcases hL0 m 0 with ⟨L, hchL⟩
      have h1 := hchi L
      rw [hchL] at h1
      simp only [CohomClass.exp2, X.H.smul2_zero_vec, H_add2_zero,
                 X.H.mul22_smul_left, H_mul22_smul_right,
                 X.H.mul24_smul_left, X.H.mul24_smul_right, F.one_mul] at h1
      -- Rearrange scalar multiplications
      have e3 : F.mul v.c0 (F.mul (F.inv (F.ofNat 6))
          (F.mul (F.ofInt m) (F.mul (F.ofInt m) (F.mul (F.ofInt m) (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample)))))) =
          F.mul (F.mul v.c0 (F.mul (F.inv (F.ofNat 6)) (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample))))
                (F.mul (F.ofInt m) (F.mul (F.ofInt m) (F.ofInt m))) := by
        simp only [F.mul_assoc]
        congr 1; congr 1
        rw [F.mul_comm (X.H.mul24 X.ample (X.H.mul22 X.ample X.ample)), F.mul_assoc, F.mul_assoc]
      have e2 : F.mul (F.inv (F.ofNat 2))
          (F.mul (F.ofInt m) (F.mul (F.ofInt m) (X.H.mul24 v.c1 (X.H.mul22 X.ample X.ample)))) =
          F.mul (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 X.ample X.ample)))
                (F.mul (F.ofInt m) (F.ofInt m)) := by
        simp only [F.mul_assoc]
        congr 1
        rw [F.mul_comm (X.H.mul24 v.c1 (X.H.mul22 X.ample X.ample)), F.mul_assoc]
      have e1 : F.mul (F.ofInt m) (X.H.mul24 X.ample v.c2) =
          F.mul (X.H.mul24 X.ample v.c2) (F.ofInt m) := F.mul_comm _ _
      rw [e3, e2, e1] at h1
      exact h1
    rcases cubic_vanish _ _ _ _ hcubic with ⟨ha3, ha2, ha1, ha0⟩
    -- From ha0: v.c3 = 0
    have hv3 : v.c3 = F.zero := ha0
    -- From ha3: v.c0 = 0
    have hv0 : v.c0 = F.zero := by
      rcases F_mul_eq_zero ha3 with h | h
      · exact h
      · rcases F_mul_eq_zero h with h6 | hH3
        · exact absurd h6 (F_inv_ne_zero (F_ofNat_ne_zero 5))
        · exact absurd hH3 (F_ne_of_gt X.ample_cube_pos)
    -- From ha2: mul24 v.c1 (H · H) = 0
    have hv1_HH : X.H.mul24 v.c1 (X.H.mul22 X.ample X.ample) = F.zero := by
      rcases F_mul_eq_zero ha2 with h2 | h
      · exact absurd h2 (F_inv_ne_zero (F_ofNat_ne_zero 1))
      · exact h
    -- From ha1: mul24 H v.c2 = 0
    have hv2_H : X.H.mul24 X.ample v.c2 = F.zero := ha1
    -- Step 2: For any D ∈ NS, plug in n = 1, m = 0 and m = 1
    have hD_vanish : ∀ D : X.H.H2, X.NS D →
        X.H.mul24 v.c1 (X.H.mul22 X.ample D) = F.zero ∧
        F.add (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 D D)))
              (X.H.mul24 D v.c2) = F.zero → True := fun _ _ _ => trivial
    have hD_ortho : ∀ D : X.H.H2, X.NS D →
        X.H.mul24 v.c1 (X.H.mul22 X.ample D) = F.zero := by
      intro D hD
      rcases X.lineBundle_ch D hD with ⟨r, hr, hLD⟩
      rcases hLD 0 1 with ⟨L0, hch0⟩
      rcases hLD 1 1 with ⟨L1, hch1⟩
      have he0 := hchi L0
      have he1 := hchi L1
      rw [hch0, hv0, hv3, F_zero_mul, F_mul_zero, F.zero_add, F_add_zero] at he0
      rw [hch1, hv0, hv3, F_zero_mul, F_mul_zero, F.zero_add, F_add_zero] at he1
      have ho0 : F.ofInt 0 = F.zero := rfl
      have ho1 : F.ofInt 1 = F.one := by simp [OrderedField.ofInt, OrderedField.ofNat, F.zero_add]
      simp only [CohomClass.exp2, ho0, ho1, F.one_mul, X.H.smul2_zero_scalar, X.H.smul2_one,
                 X.H.zero2_add] at he0 he1
      -- Expand he1 using bilinearity
      simp only [X.H.mul22_add_left, H_mul22_add_right, X.H.mul24_add_left, X.H.mul24_add_right,
                 X.H.smul4_add, X.H.mul24_smul_right, hv1_HH, hv2_H, F_mul_zero, F.zero_add] at he1
      rw [X.H.mul22_comm (X.H.smul2 r D) X.ample] at he1
      -- he1 : (1/2 * (mul24 v.c1 (H · rD) + mul24 v.c1 (H · rD))) + (1/2 * mul24 v.c1 (rD · rD) + mul24 (rD) v.c2) = 0
      -- and he0 : 1/2 * mul24 v.c1 (rD · rD) + mul24 (rD) v.c2 = 0
      rw [F.add_assoc, F.add_assoc] at he1
      have hsub : F.add (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 X.ample (X.H.smul2 r D))))
          (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 X.ample (X.H.smul2 r D)))) = F.zero := by
        -- he1 is (a + (a + b)) = 0 where b = he0's LHS = 0
        have hhe0 : F.add (F.mul (F.inv (F.ofNat 2)) (X.H.mul24 v.c1 (X.H.mul22 (X.H.smul2 r D) (X.H.smul2 r D))))
            (X.H.mul24 (X.H.smul2 r D) v.c2) = F.zero := by
          simpa only [X.H.mul24_smul_right] using he0
        rw [hhe0, F_add_zero] at he1
        exact he1
      have h2inv : F.add (F.inv (F.ofNat 2)) (F.inv (F.ofNat 2)) = F.one := by
        have h1 : F.add (F.inv (F.ofNat 2)) (F.inv (F.ofNat 2)) =
            F.mul (F.inv (F.ofNat 2)) (F.ofNat 2) := by
          simp only [OrderedField.ofNat, F.zero_add, F.left_distrib, F_mul_one]
        rw [h1, F.inv_mul_cancel (F_ofNat_ne_zero 1)]
      rw [← F_right_distrib, h2inv, F.one_mul, H_mul22_smul_right, X.H.mul24_smul_right] at hsub
      rcases F_mul_eq_zero hsub with hr0 | h0
      · exact absurd hr0 hr
      · exact h0
    -- Step 3: Deduce (ch E).c0 = 0 and (ch E).c1 = 0
    have hc0 : (X.ch E).c0 = F.zero := by
      have hv0' : F.mul (X.ch E).c0 X.td.c0 = F.zero := hv0
      rw [X.td_c0, F_mul_one] at hv0'
      exact hv0'
    have hv1_eq : v.c1 = X.H.neg2 (X.ch E).c1 := by
      dsimp only [v, CohomClass.mul, CohomClass.dual]
      rw [hc0, X.td_c0, X.H.smul2_zero_scalar, X.H.smul2_one, X.H.zero2_add]
    have hc1 : (X.ch E).c1 = X.H.zero2 := by
      have hH1 : X.H.mul24 X.ample (X.H.mul22 X.ample (X.ch E).c1) = F.zero := by
        rw [X.H.mul22_comm X.ample (X.ch E).c1, X.H.mul24_mul22_comm]
        rw [hv1_eq, H_mul24_neg_left] at hv1_HH
        exact F_neg_eq_zero hv1_HH
      have hself : X.H.mul24 X.ample (X.H.mul22 (X.ch E).c1 (X.ch E).c1) = F.zero := by
        have h := hD_ortho (X.ch E).c1 (X.ch1_mem_NS E)
        rw [hv1_eq, H_mul24_neg_left] at h
        have h' := F_neg_eq_zero h
        rw [X.H.mul24_mul22_comm] at h'
        exact h'
      rcases X.hodge_index_neg_def (X.ch E).c1 (X.ch1_mem_NS E) hH1 with hlt | hz
      · rw [hself] at hlt
        exact absurd hlt (F_lt_irrefl F.zero)
      · exact hz
    have hv1 : v.c1 = X.H.zero2 := by rw [hv1_eq, hc1, H_neg2_zero]
    have hv2_eq : v.c2 = (X.ch E).c2 := by
      dsimp only [v, CohomClass.mul, CohomClass.dual]
      rw [hc0, hc1, X.td_c0, X.H.smul4_zero_scalar, H_neg2_zero, H_mul22_zero_left,
          X.H.smul4_one, X.H.zero4_add, X.H.zero4_add]
    -- Step 4: Deduce (ch E).c2 = 0 using ch2_in_lefschetz_NS and hodge_index_neg_def
    have hD_v2 : ∀ D : X.H.H2, X.NS D → X.H.mul24 D (X.ch E).c2 = F.zero := by
      intro D hD
      rcases X.lineBundle_ch D hD with ⟨r, hr, hLD⟩
      rcases hLD 0 1 with ⟨L0, hch0⟩
      have he0 := hchi L0
      rw [hch0, hv0, hv1, hv3, hv2_eq, F_zero_mul, H_mul24_zero_left, F_mul_zero,
          F.zero_add, F.zero_add, F_add_zero] at he0
      have ho0 : F.ofInt 0 = F.zero := rfl
      have ho1 : F.ofInt 1 = F.one := by simp [OrderedField.ofInt, OrderedField.ofNat, F.zero_add]
      simp only [CohomClass.exp2, ho0, ho1, F.one_mul, X.H.smul2_zero_scalar,
                 X.H.zero2_add, X.H.mul24_smul_left] at he0
      rcases F_mul_eq_zero he0 with hr0 | h0
      · exact absurd hr0 hr
      · exact h0
    rcases X.ch2_in_lefschetz_NS E with ⟨w, hw_NS, hch2_eq⟩
    have hw_H : X.H.mul24 X.ample (X.H.mul22 X.ample w) = F.zero := by
      rw [← hch2_eq]
      exact hD_v2 X.ample X.ample_mem
    have hw_self : X.H.mul24 X.ample (X.H.mul22 w w) = F.zero := by
      rw [X.H.mul24_mul22_comm, ← hch2_eq]
      exact hD_v2 w hw_NS
    have hw0 : w = X.H.zero2 := by
      rcases X.hodge_index_neg_def w hw_NS hw_H with hlt | hz
      · rw [hw_self] at hlt; exact absurd hlt (F_lt_irrefl F.zero)
      · exact hz
    have hc2 : (X.ch E).c2 = X.H.zero4 := by rw [hch2_eq, hw0, H_mul22_zero_right]
    -- Step 5: Deduce (ch E).c3 = 0
    have hc3 : (X.ch E).c3 = F.zero := by
      have hv3' : v.c3 = F.neg (X.ch E).c3 := by
        dsimp only [v, CohomClass.mul, CohomClass.dual]
        rw [hc0, hc1, hc2, X.td_c0, F_zero_mul, H_neg2_zero, H_mul24_zero_left,
            H_mul24_zero_right, F.one_mul, F.zero_add, F.zero_add, F.zero_add]
      rw [hv3'] at hv3
      exact F_neg_eq_zero hv3
    cases hchE : X.ch E
    simp only [hchE] at hc0 hc1 hc2 hc3
    subst hc0; subst hc1; subst hc2; subst hc3
    rfl
  · intro hch0 G
    rw [X.hrr E G, hch0]
    simp only [CohomClass.zero, CohomClass.dual, CohomClass.mul,
               F_zero_mul, F_mul_zero, F_neg_zero, H_neg2_zero,
               X.H.smul2_zero_scalar, X.H.smul2_zero_vec, X.H.smul4_zero_scalar, X.H.smul4_zero_vec,
               H_mul22_zero_left, H_mul24_zero_left, H_mul24_zero_right,
               F.zero_add, X.H.zero2_add, X.H.zero4_add]

/-! ### Part 2: Concrete Witness `X = P¹ × P¹ × P¹` over `ℚ` -/

private def ratField : OrderedField where
  Carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Inv.inv
  lt := (· < ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := mul_add
  inv_mul_cancel := fun h => inv_mul_cancel₀ h
  zero_lt_one := by decide
  lt_asymm := fun h1 h2 => lt_asymm h1 h2
  lt_trans := fun h1 h2 => lt_trans h1 h2
  lt_trichotomy := lt_trichotomy
  add_lt_add_left := fun h c => by linarith
  mul_pos := fun ha hb => mul_pos ha hb

private def p1CubeCohom : EvenCohomology3 ratField where
  H2 := Rat × Rat × Rat
  H4 := Rat × Rat × Rat
  zero2 := (0, 0, 0)
  add2 x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg2 x := (-x.1, -x.2.1, -x.2.2)
  smul2 (c : Rat) x := (c * x.1, c * x.2.1, c * x.2.2)
  zero4 := (0, 0, 0)
  add4 x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  neg4 x := (-x.1, -x.2.1, -x.2.2)
  smul4 (c : Rat) x := (c * x.1, c * x.2.1, c * x.2.2)
  mul22 x y := (x.2.1 * y.2.2 + x.2.2 * y.2.1,
                x.1 * y.2.2 + x.2.2 * y.1,
                x.1 * y.2.1 + x.2.1 * y.1)
  mul24 x y := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2
  add2_comm := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add2_assoc := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero2_add := fun ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  neg2_add := fun ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul2_one := fun ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul2_zero_scalar := fun ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul2_zero_vec := fun (_ : Rat) => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul2_add := fun (_ : Rat) ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_smul2 := fun (_ _ : Rat) ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul2_mul := fun (_ _ : Rat) ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add4_comm := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add4_assoc := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  zero4_add := fun ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  neg4_add := fun ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul4_one := fun ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul4_zero_scalar := fun ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul4_zero_vec := fun (_ : Rat) => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul4_add := fun (_ : Rat) ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  add_smul4 := fun (_ _ : Rat) ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  smul4_mul := fun (_ _ : Rat) ⟨_, _, _⟩ => by dsimp only [ratField]; simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul22_comm := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul22_add_left := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul22_smul_left := fun (_ : Rat) ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp only [Prod.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul24_add_left := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by dsimp only [ratField]; ring
  mul24_add_right := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by dsimp only [ratField]; ring
  mul24_smul_left := fun (_ : Rat) ⟨_, _, _⟩ ⟨_, _, _⟩ => by dsimp only [ratField]; ring
  mul24_smul_right := fun (_ : Rat) ⟨_, _, _⟩ ⟨_, _, _⟩ => by dsimp only [ratField]; ring
  mul24_mul22_comm := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ => by dsimp only [ratField]; ring

private def p1CubeData : SmoothProjectiveThreefoldData ratField where
  H := p1CubeCohom
  K := CohomClass p1CubeCohom
  kZero := CohomClass.zero p1CubeCohom
  kAdd := CohomClass.add
  kNeg := CohomClass.neg
  kAdd_comm := fun a b => by
    cases a; cases b
    simp only [CohomClass.add, ratField, p1CubeCohom]
    congr 1
    · exact Rat.add_comm _ _
    · exact p1CubeCohom.add2_comm _ _
    · exact p1CubeCohom.add4_comm _ _
    · exact Rat.add_comm _ _
  kAdd_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [CohomClass.add, ratField, p1CubeCohom]
    congr 1
    · exact Rat.add_assoc _ _ _
    · exact p1CubeCohom.add2_assoc _ _ _
    · exact p1CubeCohom.add4_assoc _ _ _
    · exact Rat.add_assoc _ _ _
  kZero_add := fun a => by
    cases a
    simp only [CohomClass.zero, CohomClass.add, ratField, p1CubeCohom]
    congr 1
    · exact Rat.zero_add _
    · exact p1CubeCohom.zero2_add _
    · exact p1CubeCohom.zero4_add _
    · exact Rat.zero_add _
  kNeg_add := fun a => by
    cases a
    simp only [CohomClass.zero, CohomClass.add, CohomClass.neg, ratField, p1CubeCohom]
    congr 1
    · exact neg_add_cancel _
    · exact p1CubeCohom.neg2_add _
    · exact p1CubeCohom.neg4_add _
    · exact neg_add_cancel _
  ch := id
  ch_zero := rfl
  ch_add := fun _ _ => rfl
  ch_neg := fun _ => rfl
  td := ⟨(1 : Rat), (0, 0, 0), (0, 0, 0), (0 : Rat)⟩
  td_c0 := rfl
  chi E G := (CohomClass.mul (CohomClass.mul (CohomClass.dual E) G) ⟨(1 : Rat), (0, 0, 0), (0, 0, 0), (0 : Rat)⟩).c3
  hrr := fun _ _ => rfl
  NS := fun _ => True
  NS_zero := trivial
  NS_add := fun _ _ => trivial
  NS_neg := fun _ => trivial
  NS_smul := fun _ {_} _ => trivial
  ample := (1, 1, 1)
  ample_mem := trivial
  lineBundle_ch := fun D _ => ⟨(1 : Rat), show (1 : Rat) ≠ 0 by decide, fun m n =>
    ⟨CohomClass.exp2 p1CubeCohom
      (p1CubeCohom.add2 (p1CubeCohom.smul2 (ratField.ofInt m) (1, 1, 1))
        (p1CubeCohom.smul2 (ratField.mul (ratField.ofInt n) (1 : Rat)) D)), rfl⟩⟩
  ch1_mem_NS := fun _ => trivial
  ch2_in_lefschetz_NS := fun E => by
    rcases E with ⟨_, _, ⟨c1, c2, c3⟩, _⟩
    refine ⟨((c2 + c3 - c1) / 2, (c1 + c3 - c2) / 2, (c1 + c2 - c3) / 2), trivial, ?_⟩
    dsimp only [id, p1CubeCohom]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  ample_cube_pos := by dsimp only [ratField, p1CubeCohom]; linarith
  hodge_index_neg_def := fun ⟨x, y, z⟩ _ hsum => by
    change (1 : Rat) * (1 * z + 1 * y) + 1 * (1 * z + 1 * x) + 1 * (1 * y + 1 * x) = 0 at hsum
    change (1 : Rat) * (y * z + z * y) + 1 * (x * z + z * x) + 1 * (x * y + y * x) < 0 ∨
      (x, y, z) = (0, 0, 0)
    by_cases hxyz : x = 0 ∧ y = 0 ∧ z = 0
    · right; rcases hxyz with ⟨rfl, rfl, rfl⟩; rfl
    · left
      have hxyz_sum : x + y + z = 0 := by
        have h2 : (2 : Rat) * (x + y + z) = 0 := by
          have : (2 : Rat) * (x + y + z) =
              1 * (1 * z + 1 * y) + 1 * (1 * z + 1 * x) + 1 * (1 * y + 1 * x) := by ring
          rw [this, hsum]
        rcases mul_eq_zero.mp h2 with h20 | hs
        · exact absurd h20 (by decide)
        · exact hs
      have hsq_pos : (0 : Rat) < x * x + y * y + z * z := by
        have hx0 : (0 : Rat) ≤ x * x := mul_self_nonneg x
        have hy0 : (0 : Rat) ≤ y * y := mul_self_nonneg y
        have hz0 : (0 : Rat) ≤ z * z := mul_self_nonneg z
        by_cases hx : x = 0
        · by_cases hy : y = 0
          · have hz : z ≠ 0 := fun h => hxyz ⟨hx, hy, h⟩
            have hzp : (0 : Rat) < z * z := mul_self_pos.mpr hz
            subst hx; subst hy; simpa using hzp
          · have hyp : (0 : Rat) < y * y := mul_self_pos.mpr hy
            subst hx; linarith
        · have hxp : (0 : Rat) < x * x := mul_self_pos.mpr hx
          linarith
      have hid : (1 : Rat) * (y * z + z * y) + 1 * (x * z + z * x) + 1 * (x * y + y * x) =
          (x + y + z) * (x + y + z) - (x * x + y * y + z * z) := by
        simp only [Rat.one_mul, Rat.mul_add, Rat.add_mul, Rat.sub_eq_add_neg]
        have : ∀ a b : Rat, a * b = b * a := Rat.mul_comm
        linarith [this x y, this y z, this x z]
      rw [hid, hxyz_sum, Rat.zero_mul, zero_sub]
      exact neg_lt_zero.mpr hsq_pos

end OMA.S_mo_405574

open OMA.S_mo_405574 in
theorem OMA.solution : type_of% @OMA.S_mo_405574.main := by
  refine ⟨?_, ?_⟩
  · intro F X
    refine ⟨part1_inLeftRad_iff X, ?_, ?_⟩
    · rintro ⟨E, hrad, hne⟩
      exact hne ((part1_inLeftRad_iff X E).mp hrad)
    · have hcompat : ∀ E1 E2 : X.K, X.numEquiv E1 E2 → X.ch E1 = X.ch E2 := by
        intro E1 E2 heq
        have h0 : X.ch (X.kAdd E1 (X.kNeg E2)) = CohomClass.zero X.H :=
          (part1_inLeftRad_iff X _).mp heq
        rw [X.ch_add, X.ch_neg] at h0
        cases h1 : X.ch E1
        cases h2 : X.ch E2
        rw [h1, h2] at h0
        simp only [CohomClass.add, CohomClass.neg, CohomClass.zero, CohomClass.mk.injEq] at h0
        rcases h0 with ⟨e0, e1, e2, e3⟩
        rw [F_eq_of_add_neg_eq_zero e0, H_eq2_of_add_neg_eq_zero e1,
            H_eq4_of_add_neg_eq_zero e2, F_eq_of_add_neg_eq_zero e3]
      refine ⟨Quot.lift X.ch hcompat, fun _ => rfl, ?_⟩
      intro a b
      induction a using Quot.ind with
      | _ E1 =>
        induction b using Quot.ind with
        | _ E2 =>
          intro hch
          change X.ch E1 = X.ch E2 at hch
          apply Quot.sound
          change X.inLeftRad (X.kAdd E1 (X.kNeg E2))
          rw [part1_inLeftRad_iff, X.ch_add, X.ch_neg, hch]
          cases X.ch E2
          simp only [CohomClass.add, CohomClass.neg, CohomClass.zero,
                     F_add_neg_cancel, H_add2_neg, H_add4_neg]
  · refine ⟨ratField, p1CubeData, ⟨(0 : Rat), (1, -1, 0), (0, 0, 0), (0 : Rat)⟩, rfl,
      show ((1 : Rat), (-1 : Rat), (0 : Rat)) ≠ (0, 0, 0) by decide,
      by dsimp only [p1CubeData, p1CubeCohom, ratField, id]; ring,
      by dsimp only [p1CubeData, p1CubeCohom, ratField, id]; linarith, ?_⟩
    intro hrad
    have h0 := (part1_inLeftRad_iff p1CubeData ⟨(0 : Rat), (1, -1, 0), (0, 0, 0), (0 : Rat)⟩).mp hrad
    have h1 : ((1 : Rat), (-1 : Rat), (0 : Rat)) = (0, 0, 0) := congrArg CohomClass.c1 h0
    exact absurd h1 (by decide)
