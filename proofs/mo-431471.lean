import OMAStatements.S_mo_431471

namespace OMA.P_mo_431471

open OMA.S_mo_431471

/-! ### Section 1: Euclidean Ordered Field Arithmetic and Order Lemmas -/

theorem k_add_zero (K : EuclideanField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem k_neg_add_cancel (K : EuclideanField) (a : K.carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

theorem k_add_left_cancel (K : EuclideanField) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, k_neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

theorem k_neg_unique (K : EuclideanField) {a b : K.carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply k_add_left_cancel K (a := a)
  rw [h, K.add_neg_cancel]

theorem k_neg_zero (K : EuclideanField) : K.neg K.zero = K.zero := by
  symm
  exact k_neg_unique K (K.zero_add K.zero)

theorem k_neg_neg (K : EuclideanField) (a : K.carrier) : K.neg (K.neg a) = a := by
  symm
  exact k_neg_unique K (k_neg_add_cancel K a)

theorem k_neg_add (K : EuclideanField) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply k_neg_unique K
  rw [K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), K.add_neg_cancel, k_add_zero, K.add_neg_cancel]

theorem k_mul_one (K : EuclideanField) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem k_right_distrib (K : EuclideanField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem k_mul_zero (K : EuclideanField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, k_add_zero]
  exact k_add_left_cancel K h

theorem k_zero_mul (K : EuclideanField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

theorem k_mul_neg (K : EuclideanField) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_neg_unique K
  rw [← K.left_distrib, K.add_neg_cancel, k_mul_zero]

theorem k_neg_mul (K : EuclideanField) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

theorem k_neg_mul_neg (K : EuclideanField) (a b : K.carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [k_neg_mul, k_mul_neg, k_neg_neg]

theorem k_mul_inv_cancel (K : EuclideanField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.mul a (K.inv a) = K.one := by
  rw [K.mul_comm]
  exact K.inv_mul_cancel a ha

theorem k_mul_eq_zero_left (K : EuclideanField) {a b : K.carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.inv_mul_cancel a ha, K.one_mul, k_mul_zero] at h1
  exact h1

theorem k_sub_self (K : EuclideanField) (a : K.carrier) : sub K a a = K.zero :=
  K.add_neg_cancel a

theorem k_sub_zero (K : EuclideanField) (a : K.carrier) : sub K a K.zero = a := by
  unfold sub
  rw [k_neg_zero, k_add_zero]

theorem k_zero_sub (K : EuclideanField) (a : K.carrier) : sub K K.zero a = K.neg a := by
  unfold sub
  exact K.zero_add (K.neg a)

theorem k_sub_eq_zero_iff (K : EuclideanField) {a b : K.carrier} :
    sub K a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => K.add x b) h
    unfold sub at h1
    rw [K.add_assoc, k_neg_add_cancel, k_add_zero, K.zero_add] at h1
    exact h1
  · intro h
    rw [h, k_sub_self]

theorem k_lt_zero_neg_of_lt_zero (K : EuclideanField) {a : K.carrier}
    (h : K.lt a K.zero) : K.lt K.zero (K.neg a) := by
  have h1 := K.add_lt_add_left a K.zero (K.neg a) h
  rw [k_neg_add_cancel, k_add_zero] at h1
  exact h1

theorem k_lt_zero_one (K : EuclideanField) : K.lt K.zero K.one := by
  rcases K.lt_trichotomy K.zero K.one with h | h | h
  · exact h
  · exact absurd h K.zero_ne_one
  · have hneg : K.lt K.zero (K.neg K.one) := k_lt_zero_neg_of_lt_zero K h
    have hsq : K.lt K.zero (K.mul (K.neg K.one) (K.neg K.one)) := K.mul_pos _ _ hneg hneg
    rw [k_neg_mul_neg, K.one_mul] at hsq
    exact absurd (K.lt_trans _ _ _ hsq h) (K.lt_irrefl K.zero)

theorem k_pos_add_pos (K : EuclideanField) {a b : K.carrier}
    (ha : K.lt K.zero a) (hb : K.lt K.zero b) : K.lt K.zero (K.add a b) := by
  have h1 := K.add_lt_add_left K.zero b a hb
  rw [k_add_zero] at h1
  exact K.lt_trans _ _ _ ha h1

theorem k_lt_zero_two (K : EuclideanField) : K.lt K.zero (two K) :=
  k_pos_add_pos K (k_lt_zero_one K) (k_lt_zero_one K)

theorem k_ne_zero_of_pos (K : EuclideanField) {a : K.carrier} (h : K.lt K.zero a) :
    a ≠ K.zero := by
  intro heq
  rw [heq] at h
  exact K.lt_irrefl K.zero h

theorem k_two_ne_zero (K : EuclideanField) : two K ≠ K.zero :=
  k_ne_zero_of_pos K (k_lt_zero_two K)

def half (K : EuclideanField) : K.carrier := K.inv (two K)

theorem k_half_mul_two (K : EuclideanField) : K.mul (half K) (two K) = K.one :=
  K.inv_mul_cancel (two K) (k_two_ne_zero K)

theorem k_two_mul_half (K : EuclideanField) : K.mul (two K) (half K) = K.one :=
  k_mul_inv_cancel K (k_two_ne_zero K)

theorem k_half_add_half (K : EuclideanField) : K.add (half K) (half K) = K.one := by
  have h : K.add (half K) (half K) = K.mul (two K) (half K) := by
    unfold two
    rw [k_right_distrib, K.one_mul]
  rw [h, k_two_mul_half]

theorem k_sq_nonneg (K : EuclideanField) (a : K.carrier) :
    K.mul a a = K.zero ∨ K.lt K.zero (K.mul a a) := by
  rcases K.lt_trichotomy K.zero a with h | h | h
  · exact Or.inr (K.mul_pos a a h h)
  · left; rw [← h, k_mul_zero]
  · right
    have hneg := k_lt_zero_neg_of_lt_zero K h
    have hsq := K.mul_pos _ _ hneg hneg
    rw [k_neg_mul_neg] at hsq
    exact hsq

theorem k_sq_eq_zero (K : EuclideanField) {a : K.carrier} (h : K.mul a a = K.zero) : a = K.zero := by
  rcases K.lt_trichotomy K.zero a with hlt | heq | hgt
  · exact absurd h (k_ne_zero_of_pos K (K.mul_pos a a hlt hlt))
  · exact heq.symm
  · have hneg := k_lt_zero_neg_of_lt_zero K hgt
    have hsq := K.mul_pos _ _ hneg hneg
    rw [k_neg_mul_neg] at hsq
    exact absurd h (k_ne_zero_of_pos K hsq)

theorem k_nonneg_add (K : EuclideanField) {a b : K.carrier}
    (ha : a = K.zero ∨ K.lt K.zero a) (hb : b = K.zero ∨ K.lt K.zero b) :
    K.add a b = K.zero ∨ K.lt K.zero (K.add a b) := by
  rcases ha with rfl | ha
  · rw [K.zero_add]; exact hb
  · rcases hb with rfl | hb
    · rw [k_add_zero]; exact Or.inr ha
    · exact Or.inr (k_pos_add_pos K ha hb)

theorem k_nonneg_add_eq_zero (K : EuclideanField) {a b : K.carrier}
    (ha : a = K.zero ∨ K.lt K.zero a) (hb : b = K.zero ∨ K.lt K.zero b)
    (hsum : K.add a b = K.zero) : a = K.zero ∧ b = K.zero := by
  rcases ha with rfl | ha
  · rw [K.zero_add] at hsum; exact ⟨rfl, hsum⟩
  · rcases hb with rfl | hb
    · rw [k_add_zero] at hsum; exact absurd hsum (k_ne_zero_of_pos K ha)
    · exact absurd hsum (k_ne_zero_of_pos K (k_pos_add_pos K ha hb))

def ofNat (K : EuclideanField) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (ofNat K n) K.one

theorem ofNat_pos (K : EuclideanField) : ∀ n : Nat, 0 < n → K.lt K.zero (ofNat K n)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    show K.lt K.zero (K.add K.zero K.one)
    rw [K.zero_add]
    exact k_lt_zero_one K
  | n + 2, _ => by
    show K.lt K.zero (K.add (ofNat K (n + 1)) K.one)
    exact k_pos_add_pos K (ofNat_pos K (n + 1) (Nat.succ_pos n)) (k_lt_zero_one K)

theorem ofNat_add (K : EuclideanField) (m : Nat) : ∀ n : Nat,
    ofNat K (m + n) = K.add (ofNat K m) (ofNat K n)
  | 0 => by
    show ofNat K m = K.add (ofNat K m) K.zero
    rw [k_add_zero]
  | n + 1 => by
    show K.add (ofNat K (m + n)) K.one = K.add (ofNat K m) (K.add (ofNat K n) K.one)
    rw [ofNat_add K m n, K.add_assoc]

theorem ofNat_mul (K : EuclideanField) (m : Nat) : ∀ n : Nat,
    ofNat K (m * n) = K.mul (ofNat K m) (ofNat K n)
  | 0 => by
    show K.zero = K.mul (ofNat K m) K.zero
    rw [k_mul_zero]
  | n + 1 => by
    show ofNat K (m * n + m) = K.mul (ofNat K m) (K.add (ofNat K n) K.one)
    rw [ofNat_add, ofNat_mul K m n, K.left_distrib, k_mul_one]

theorem ofNat_two (K : EuclideanField) : ofNat K 2 = two K := by
  show K.add (K.add K.zero K.one) K.one = K.add K.one K.one
  rw [K.zero_add]

theorem ofNat_sub_eq (K : EuclideanField) {a b : Nat} (h : b ≤ a) :
    sub K (ofNat K a) (ofNat K b) = ofNat K (a - b) := by
  have heq : a = (a - b) + b := (Nat.sub_add_cancel h).symm
  conv => lhs; arg 2; rw [heq]
  rw [ofNat_add]
  unfold sub
  rw [K.add_assoc, K.add_neg_cancel, k_add_zero]

/-! ### Section 2: Complexification K[i] Algebra Lemmas -/

theorem cExt {K : EuclideanField} {z w : ComplexOver K}
    (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; rw [hre, him]

theorem cAdd_assoc (K : EuclideanField) (a b c : ComplexOver K) :
    cAdd K (cAdd K a b) c = cAdd K a (cAdd K b c) :=
  cExt (K.add_assoc _ _ _) (K.add_assoc _ _ _)

theorem cAdd_comm (K : EuclideanField) (a b : ComplexOver K) :
    cAdd K a b = cAdd K b a :=
  cExt (K.add_comm _ _) (K.add_comm _ _)

theorem cZero_add (K : EuclideanField) (a : ComplexOver K) :
    cAdd K (cZero K) a = a :=
  cExt (K.zero_add _) (K.zero_add _)

theorem cAdd_zero (K : EuclideanField) (a : ComplexOver K) :
    cAdd K a (cZero K) = a :=
  cExt (k_add_zero K _) (k_add_zero K _)

theorem cAdd_neg_cancel (K : EuclideanField) (a : ComplexOver K) :
    cAdd K a (cNeg K a) = cZero K :=
  cExt (K.add_neg_cancel _) (K.add_neg_cancel _)

theorem cNeg_add_cancel (K : EuclideanField) (a : ComplexOver K) :
    cAdd K (cNeg K a) a = cZero K := by
  rw [cAdd_comm, cAdd_neg_cancel]

theorem cNeg_zero (K : EuclideanField) : cNeg K (cZero K) = cZero K :=
  cExt (k_neg_zero K) (k_neg_zero K)

theorem cNeg_neg (K : EuclideanField) (a : ComplexOver K) : cNeg K (cNeg K a) = a :=
  cExt (k_neg_neg K _) (k_neg_neg K _)

theorem cNeg_add (K : EuclideanField) (a b : ComplexOver K) :
    cNeg K (cAdd K a b) = cAdd K (cNeg K a) (cNeg K b) :=
  cExt (k_neg_add K _ _) (k_neg_add K _ _)

theorem cMul_comm (K : EuclideanField) (a b : ComplexOver K) :
    cMul K a b = cMul K b a := by
  apply cExt
  · show sub K (K.mul a.re b.re) (K.mul a.im b.im) = sub K (K.mul b.re a.re) (K.mul b.im a.im)
    rw [K.mul_comm a.re b.re, K.mul_comm a.im b.im]
  · show K.add (K.mul a.re b.im) (K.mul a.im b.re) = K.add (K.mul b.re a.im) (K.mul b.im a.re)
    rw [K.mul_comm a.re b.im, K.mul_comm a.im b.re, K.add_comm]

theorem cOne_mul (K : EuclideanField) (a : ComplexOver K) :
    cMul K (cOne K) a = a := by
  apply cExt
  · show sub K (K.mul K.one a.re) (K.mul K.zero a.im) = a.re
    rw [K.one_mul, k_zero_mul, k_sub_zero]
  · show K.add (K.mul K.one a.im) (K.mul K.zero a.re) = a.im
    rw [K.one_mul, k_zero_mul, k_add_zero]

theorem cMul_one (K : EuclideanField) (a : ComplexOver K) :
    cMul K a (cOne K) = a := by
  rw [cMul_comm, cOne_mul]

theorem cZero_mul (K : EuclideanField) (a : ComplexOver K) :
    cMul K (cZero K) a = cZero K := by
  apply cExt
  · show sub K (K.mul K.zero a.re) (K.mul K.zero a.im) = K.zero
    rw [k_zero_mul, k_zero_mul, k_sub_self]
  · show K.add (K.mul K.zero a.im) (K.mul K.zero a.re) = K.zero
    rw [k_zero_mul, k_zero_mul, K.zero_add]

theorem cMul_zero (K : EuclideanField) (a : ComplexOver K) :
    cMul K a (cZero K) = cZero K := by
  rw [cMul_comm, cZero_mul]

theorem cLeft_distrib (K : EuclideanField) (a b c : ComplexOver K) :
    cMul K a (cAdd K b c) = cAdd K (cMul K a b) (cMul K a c) := by
  apply cExt
  · show sub K (K.mul a.re (K.add b.re c.re)) (K.mul a.im (K.add b.im c.im)) =
      K.add (sub K (K.mul a.re b.re) (K.mul a.im b.im))
            (sub K (K.mul a.re c.re) (K.mul a.im c.im))
    unfold sub
    rw [K.left_distrib, K.left_distrib, k_neg_add]
    rw [K.add_assoc, ← K.add_assoc (K.mul a.re c.re) (K.neg (K.mul a.im b.im)) _,
        K.add_comm (K.mul a.re c.re) (K.neg (K.mul a.im b.im)),
        K.add_assoc (K.neg (K.mul a.im b.im)), ← K.add_assoc]
  · show K.add (K.mul a.re (K.add b.im c.im)) (K.mul a.im (K.add b.re c.re)) =
      K.add (K.add (K.mul a.re b.im) (K.mul a.im b.re))
            (K.add (K.mul a.re c.im) (K.mul a.im c.re))
    rw [K.left_distrib, K.left_distrib]
    rw [K.add_assoc, ← K.add_assoc (K.mul a.re c.im) (K.mul a.im b.re) _,
        K.add_comm (K.mul a.re c.im) (K.mul a.im b.re),
        K.add_assoc (K.mul a.im b.re), ← K.add_assoc]

theorem cRight_distrib (K : EuclideanField) (a b c : ComplexOver K) :
    cMul K (cAdd K a b) c = cAdd K (cMul K a c) (cMul K b c) := by
  rw [cMul_comm, cLeft_distrib, cMul_comm K c a, cMul_comm K c b]

theorem cMul_neg (K : EuclideanField) (a b : ComplexOver K) :
    cMul K a (cNeg K b) = cNeg K (cMul K a b) := by
  apply cExt
  · show sub K (K.mul a.re (K.neg b.re)) (K.mul a.im (K.neg b.im)) =
      K.neg (sub K (K.mul a.re b.re) (K.mul a.im b.im))
    unfold sub
    rw [k_mul_neg, k_mul_neg, k_neg_add, k_neg_neg]
  · show K.add (K.mul a.re (K.neg b.im)) (K.mul a.im (K.neg b.re)) =
      K.neg (K.add (K.mul a.re b.im) (K.mul a.im b.re))
    rw [k_mul_neg, k_mul_neg, k_neg_add]

theorem cNeg_mul (K : EuclideanField) (a b : ComplexOver K) :
    cMul K (cNeg K a) b = cNeg K (cMul K a b) := by
  rw [cMul_comm, cMul_neg, cMul_comm]

theorem cMul_assoc (K : EuclideanField) (a b c : ComplexOver K) :
    cMul K (cMul K a b) c = cMul K a (cMul K b c) := by
  apply cExt
  · show sub K (K.mul (sub K (K.mul a.re b.re) (K.mul a.im b.im)) c.re)
               (K.mul (K.add (K.mul a.re b.im) (K.mul a.im b.re)) c.im) =
         sub K (K.mul a.re (sub K (K.mul b.re c.re) (K.mul b.im c.im)))
               (K.mul a.im (K.add (K.mul b.re c.im) (K.mul b.im c.re)))
    unfold sub
    rw [k_right_distrib, k_right_distrib, K.left_distrib, K.left_distrib,
        k_neg_mul, k_mul_neg, k_neg_add, k_neg_add,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    rw [K.add_assoc, K.add_assoc]
    apply congrArg (K.add (K.mul a.re (K.mul b.re c.re)))
    rw [← K.add_assoc (K.neg (K.mul a.im (K.mul b.im c.re))),
        K.add_comm (K.neg (K.mul a.im (K.mul b.im c.re))) (K.neg (K.mul a.re (K.mul b.im c.im))),
        K.add_assoc, K.add_comm (K.neg (K.mul a.im (K.mul b.im c.re)))]
  · show K.add (K.mul (sub K (K.mul a.re b.re) (K.mul a.im b.im)) c.im)
               (K.mul (K.add (K.mul a.re b.im) (K.mul a.im b.re)) c.re) =
         K.add (K.mul a.re (K.add (K.mul b.re c.im) (K.mul b.im c.re)))
               (K.mul a.im (sub K (K.mul b.re c.re) (K.mul b.im c.im)))
    unfold sub
    rw [k_right_distrib, k_right_distrib, K.left_distrib, K.left_distrib,
        k_neg_mul, k_mul_neg,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc]
    rw [K.add_assoc, K.add_assoc]
    apply congrArg (K.add (K.mul a.re (K.mul b.re c.im)))
    rw [← K.add_assoc (K.neg (K.mul a.im (K.mul b.im c.im))),
        K.add_comm (K.neg (K.mul a.im (K.mul b.im c.im))) (K.mul a.re (K.mul b.im c.re)),
        K.add_assoc, K.add_comm (K.neg (K.mul a.im (K.mul b.im c.im)))]

theorem cConj_zero (K : EuclideanField) : cConj K (cZero K) = cZero K :=
  cExt rfl (k_neg_zero K)

theorem cConj_one (K : EuclideanField) : cConj K (cOne K) = cOne K :=
  cExt rfl (k_neg_zero K)

theorem cConj_add (K : EuclideanField) (a b : ComplexOver K) :
    cConj K (cAdd K a b) = cAdd K (cConj K a) (cConj K b) :=
  cExt rfl (k_neg_add K _ _)

theorem cConj_neg (K : EuclideanField) (a : ComplexOver K) :
    cConj K (cNeg K a) = cNeg K (cConj K a) :=
  cExt rfl rfl

theorem cConj_mul (K : EuclideanField) (a b : ComplexOver K) :
    cConj K (cMul K a b) = cMul K (cConj K a) (cConj K b) := by
  apply cExt
  · show sub K (K.mul a.re b.re) (K.mul a.im b.im) =
      sub K (K.mul a.re b.re) (K.mul (K.neg a.im) (K.neg b.im))
    rw [k_neg_mul_neg]
  · show K.neg (K.add (K.mul a.re b.im) (K.mul a.im b.re)) =
      K.add (K.mul a.re (K.neg b.im)) (K.mul (K.neg a.im) b.re)
    rw [k_neg_add, k_mul_neg, k_neg_mul]

theorem cOfReal_zero (K : EuclideanField) : cOfReal K K.zero = cZero K := rfl

theorem cOfReal_one (K : EuclideanField) : cOfReal K K.one = cOne K := rfl

theorem cOfReal_add (K : EuclideanField) (a b : K.carrier) :
    cOfReal K (K.add a b) = cAdd K (cOfReal K a) (cOfReal K b) :=
  cExt rfl (K.zero_add K.zero).symm

theorem cOfReal_neg (K : EuclideanField) (a : K.carrier) :
    cOfReal K (K.neg a) = cNeg K (cOfReal K a) :=
  cExt rfl (k_neg_zero K).symm

theorem cOfReal_mul (K : EuclideanField) (a b : K.carrier) :
    cOfReal K (K.mul a b) = cMul K (cOfReal K a) (cOfReal K b) := by
  apply cExt
  · show K.mul a b = sub K (K.mul a b) (K.mul K.zero K.zero)
    rw [k_mul_zero, k_sub_zero]
  · show K.zero = K.add (K.mul a K.zero) (K.mul K.zero b)
    rw [k_mul_zero, k_zero_mul, K.zero_add]

theorem cConj_ofReal (K : EuclideanField) (a : K.carrier) :
    cConj K (cOfReal K a) = cOfReal K a :=
  cExt rfl (k_neg_zero K)

theorem cConj_cI (K : EuclideanField) : cConj K (cI K) = cNeg K (cI K) :=
  cExt (k_neg_zero K).symm rfl

theorem cI_mul_cI (K : EuclideanField) : cMul K (cI K) (cI K) = cNeg K (cOne K) := by
  apply cExt
  · show sub K (K.mul K.zero K.zero) (K.mul K.one K.one) = K.neg K.one
    rw [k_mul_zero, K.one_mul, k_zero_sub]
  · show K.add (K.mul K.zero K.one) (K.mul K.one K.zero) = K.neg K.zero
    rw [k_zero_mul, k_mul_zero, K.zero_add, k_neg_zero]

theorem cMul_ofReal_left (K : EuclideanField) (a : K.carrier) (z : ComplexOver K) :
    cMul K (cOfReal K a) z = ⟨K.mul a z.re, K.mul a z.im⟩ := by
  apply cExt
  · show sub K (K.mul a z.re) (K.mul K.zero z.im) = K.mul a z.re
    rw [k_zero_mul, k_sub_zero]
  · show K.add (K.mul a z.im) (K.mul K.zero z.re) = K.mul a z.im
    rw [k_zero_mul, k_add_zero]

theorem cConj_mul_self (K : EuclideanField) (z : ComplexOver K) :
    cMul K (cConj K z) z = cOfReal K (K.add (K.mul z.re z.re) (K.mul z.im z.im)) := by
  apply cExt
  · show sub K (K.mul z.re z.re) (K.mul (K.neg z.im) z.im) =
      K.add (K.mul z.re z.re) (K.mul z.im z.im)
    unfold sub
    rw [k_neg_mul, k_neg_neg]
  · show K.add (K.mul z.re z.im) (K.mul (K.neg z.im) z.re) = K.zero
    rw [k_neg_mul, K.mul_comm z.im z.re, K.add_neg_cancel]

theorem cOfReal_mul_eq_zero_left (K : EuclideanField) {a : K.carrier} {z : ComplexOver K}
    (ha : a ≠ K.zero) (h : cMul K (cOfReal K a) z = cZero K) : z = cZero K := by
  rw [cMul_ofReal_left] at h
  have hre : K.mul a z.re = K.zero := congrArg ComplexOver.re h
  have him : K.mul a z.im = K.zero := congrArg ComplexOver.im h
  exact cExt (k_mul_eq_zero_left K ha hre) (k_mul_eq_zero_left K ha him)

/-! ### Section 3: Finite Sums and Matrix Algebra -/

theorem finSum_congr {α : Type} {z : α} {add : α → α → α} :
    ∀ {n : Nat} {f g : Fin n → α}, (∀ i, f i = g i) →
      finSum z add f = finSum z add g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    show add (finSum z add _) _ = add (finSum z add _) _
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

theorem finSum_zero {α : Type} {z : α} {add : α → α → α} (hzz : add z z = z) :
    ∀ {n : Nat}, finSum z add (fun _ : Fin n => z) = z
  | 0 => rfl
  | _ + 1 => by
    show add (finSum z add (fun _ => z)) z = z
    rw [finSum_zero hzz, hzz]

theorem finSum_add {α : Type} {z : α} {add : α → α → α}
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzz : add z z = z) :
    ∀ {n : Nat} (f g : Fin n → α),
      finSum z add (fun i => add (f i) (g i)) = add (finSum z add f) (finSum z add g)
  | 0, _, _ => hzz.symm
  | _ + 1, f, g => by
    show add (finSum z add (fun i => add (f i.castSucc) (g i.castSucc)))
             (add (f (Fin.last _)) (g (Fin.last _))) =
         add (add (finSum z add (fun i => f i.castSucc)) (f (Fin.last _)))
             (add (finSum z add (fun i => g i.castSucc)) (g (Fin.last _)))
    rw [finSum_add hassoc hcomm hzz]
    rw [hassoc, ← hassoc (finSum z add (fun i => g i.castSucc)) (f (Fin.last _)) _,
        hcomm (finSum z add (fun i => g i.castSucc)) (f (Fin.last _)),
        hassoc (f (Fin.last _)), ← hassoc]

theorem finSum_map {α β : Type} {z₁ : α} {a₁ : α → α → α} {z₂ : β} {a₂ : β → β → β}
    (φ : α → β) (hz : φ z₁ = z₂) (ha : ∀ x y, φ (a₁ x y) = a₂ (φ x) (φ y)) :
    ∀ {n : Nat} (f : Fin n → α), φ (finSum z₁ a₁ f) = finSum z₂ a₂ (fun i => φ (f i))
  | 0, _ => hz
  | _ + 1, f => by
    show φ (a₁ (finSum z₁ a₁ (fun i => f i.castSucc)) (f (Fin.last _))) =
      a₂ (finSum z₂ a₂ (fun i => φ (f i.castSucc))) (φ (f (Fin.last _)))
    rw [ha, finSum_map φ hz ha]

theorem finSum_comm {α : Type} {z : α} {add : α → α → α}
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hzz : add z z = z) :
    ∀ {m n : Nat} (f : Fin m → Fin n → α),
      finSum z add (fun i => finSum z add (fun j => f i j)) =
      finSum z add (fun j => finSum z add (fun i => f i j))
  | 0, _, _ => (finSum_zero hzz).symm
  | _ + 1, _, f => by
    show add (finSum z add (fun i => finSum z add (fun j => f i.castSucc j)))
             (finSum z add (fun j => f (Fin.last _) j)) =
         finSum z add (fun j => add (finSum z add (fun i => f i.castSucc j))
                                    (f (Fin.last _) j))
    rw [finSum_add hassoc hcomm hzz, finSum_comm hassoc hcomm hzz]

theorem finSum_single {α : Type} {z : α} {add : α → α → α}
    (hza : ∀ a, add z a = a) (haz : ∀ a, add a z = a) :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → α),
      (∀ i, i ≠ k → f i = z) → finSum z add f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, h => by
    show add (finSum z add (fun i => f i.castSucc)) (f (Fin.last m)) = f k
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : finSum z add (fun i : Fin m => f i.castSucc) = z := by
        have hcongr : finSum z add (fun i : Fin m => f i.castSucc) =
            finSum z add (fun _ : Fin m => z) :=
          finSum_congr (fun i => h i.castSucc (Fin.ne_of_lt i.isLt))
        rw [hcongr, finSum_zero (hza z)]
      rw [h0, hza]
    · have hlt : k.val < m := by
        have hle := Nat.lt_succ_iff.mp k.isLt
        have hne : k.val ≠ m := fun heq => hk (Fin.ext heq)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hkeq : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last m) = z := h (Fin.last m) (fun heq => hk heq.symm)
      rw [hlast, haz]
      have hrec := finSum_single hza haz k' (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        apply hi
        rw [← hkeq] at heq
        have hv : i.castSucc.val = k'.castSucc.val := congrArg Fin.val heq
        exact Fin.ext hv)
      rw [hrec, hkeq]

theorem finSum_k_nonneg (K : EuclideanField) :
    ∀ {n : Nat} (f : Fin n → K.carrier),
      (∀ i, f i = K.zero ∨ K.lt K.zero (f i)) →
      finSum K.zero K.add f = K.zero ∨ K.lt K.zero (finSum K.zero K.add f)
  | 0, _, _ => Or.inl rfl
  | _ + 1, f, hf =>
    k_nonneg_add K
      (finSum_k_nonneg K (fun i => f i.castSucc) (fun i => hf i.castSucc))
      (hf (Fin.last _))

theorem finSum_k_eq_zero_of_nonneg (K : EuclideanField) :
    ∀ {n : Nat} (f : Fin n → K.carrier),
      (∀ i, f i = K.zero ∨ K.lt K.zero (f i)) →
      finSum K.zero K.add f = K.zero →
      ∀ i, f i = K.zero
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, hf, hsum, i => by
    have hsplit : K.add (finSum K.zero K.add (fun j : Fin m => f j.castSucc)) (f (Fin.last m)) =
        K.zero := hsum
    have ⟨hinit, hlast⟩ := k_nonneg_add_eq_zero K
      (finSum_k_nonneg K (fun j => f j.castSucc) (fun j => hf j.castSucc))
      (hf (Fin.last m)) hsplit
    by_cases hi : i = Fin.last m
    · rw [hi]; exact hlast
    · have hlt : i.val < m := by
        have hle := Nat.lt_succ_iff.mp i.isLt
        have hne : i.val ≠ m := fun heq => hi (Fin.ext heq)
        omega
      exact finSum_k_eq_zero_of_nonneg K (fun j : Fin m => f j.castSucc)
        (fun j => hf j.castSucc) hinit ⟨i.val, hlt⟩

theorem finSum_two {α : Type} {z : α} {add : α → α → α} (hza : ∀ a, add z a = a)
    (f : Fin 2 → α) : finSum z add f = add (f 0) (f 1) := by
  show add (add z (f 0)) (f 1) = add (f 0) (f 1)
  rw [hza]

theorem finSum_three {α : Type} {z : α} {add : α → α → α} (hza : ∀ a, add z a = a)
    (f : Fin 3 → α) : finSum z add f = add (add (f 0) (f 1)) (f 2) := by
  show add (add (add z (f 0)) (f 1)) (f 2) = add (add (f 0) (f 1)) (f 2)
  rw [hza]

theorem cMatAdd_assoc (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatAdd K n (cMatAdd K n A B) C = cMatAdd K n A (cMatAdd K n B C) := by
  funext i j; exact cAdd_assoc K _ _ _

theorem cMatAdd_comm (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatAdd K n A B = cMatAdd K n B A := by
  funext i j; exact cAdd_comm K _ _

theorem cMatNeg_add (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatNeg K n (cMatAdd K n A B) = cMatAdd K n (cMatNeg K n A) (cMatNeg K n B) := by
  funext i j; exact cNeg_add K _ _

theorem cMatNeg_neg (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatNeg K n (cMatNeg K n A) = A := by
  funext i j; exact cNeg_neg K _

theorem cMatSmul_add (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A B : CMat K n) :
    cMatSmul K n z (cMatAdd K n A B) = cMatAdd K n (cMatSmul K n z A) (cMatSmul K n z B) := by
  funext i j; exact cLeft_distrib K _ _ _

theorem cMatSmul_smul (K : EuclideanField) (n : Nat) (z w : ComplexOver K) (A : CMat K n) :
    cMatSmul K n z (cMatSmul K n w A) = cMatSmul K n (cMul K z w) A := by
  funext i j; exact (cMul_assoc K _ _ _).symm

theorem cMatSmul_neg (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatSmul K n z (cMatNeg K n A) = cMatNeg K n (cMatSmul K n z A) := by
  funext i j; exact cMul_neg K _ _

theorem cMatNeg_smul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatSmul K n (cNeg K z) A = cMatNeg K n (cMatSmul K n z A) := by
  funext i j; exact cNeg_mul K _ _

theorem cMatOne_smul (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatSmul K n (cOne K) A = A := by
  funext i j; exact cOne_mul K _

theorem cMatMul_assoc (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n (cMatMul K n A B) C = cMatMul K n A (cMatMul K n B C) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (finSum (cZero K) (cAdd K) (fun l => cMul K (A i l) (B l k))) (C k j)) =
       finSum (cZero K) (cAdd K) (fun l => cMul K (A i l) (finSum (cZero K) (cAdd K) (fun k => cMul K (B l k) (C k j))))
  have h1 : ∀ k, cMul K (finSum (cZero K) (cAdd K) (fun l => cMul K (A i l) (B l k))) (C k j) =
      finSum (cZero K) (cAdd K) (fun l => cMul K (A i l) (cMul K (B l k) (C k j))) := by
    intro k
    rw [finSum_map (fun x => cMul K x (C k j)) (cZero_mul K _) (fun x y => cRight_distrib K x y _)]
    exact finSum_congr (fun l => cMul_assoc K _ _ _)
  have h2 : ∀ l, cMul K (A i l) (finSum (cZero K) (cAdd K) (fun k => cMul K (B l k) (C k j))) =
      finSum (cZero K) (cAdd K) (fun k => cMul K (A i l) (cMul K (B l k) (C k j))) := by
    intro l
    exact finSum_map (cMul K (A i l)) (cMul_zero K _) (fun x y => cLeft_distrib K _ x y) _
  rw [finSum_congr h1, finSum_congr h2]
  exact finSum_comm (cAdd_assoc K) (cAdd_comm K) (cZero_add K (cZero K)) _

theorem cMatMul_id_left (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n (cMatId K n) A = A := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (if i = k then cOne K else cZero K) (A k j)) = A i j
  rw [finSum_single (cZero_add K) (cAdd_zero K) i]
  · simp [cOne_mul]
  · intro k hk
    have hne : i ≠ k := fun h => hk h.symm
    simp [hne, cZero_mul]

theorem cMatMul_id_right (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatMul K n A (cMatId K n) = A := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (if k = j then cOne K else cZero K)) = A i j
  rw [finSum_single (cZero_add K) (cAdd_zero K) j]
  · simp [cMul_one]
  · intro k hk
    simp [hk, cMul_zero]

theorem cMatMul_add_left (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n (cMatAdd K n A B) C = cMatAdd K n (cMatMul K n A C) (cMatMul K n B C) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (cAdd K (A i k) (B i k)) (C k j)) =
       cAdd K (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (C k j)))
              (finSum (cZero K) (cAdd K) (fun k => cMul K (B i k) (C k j)))
  rw [← finSum_add (cAdd_assoc K) (cAdd_comm K) (cZero_add K (cZero K))]
  exact finSum_congr (fun k => cRight_distrib K _ _ _)

theorem cMatMul_add_right (K : EuclideanField) (n : Nat) (A B C : CMat K n) :
    cMatMul K n A (cMatAdd K n B C) = cMatAdd K n (cMatMul K n A B) (cMatMul K n A C) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (cAdd K (B k j) (C k j))) =
       cAdd K (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j)))
              (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (C k j)))
  rw [← finSum_add (cAdd_assoc K) (cAdd_comm K) (cZero_add K (cZero K))]
  exact finSum_congr (fun k => cLeft_distrib K _ _ _)

theorem cMatMul_smul_left (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A B : CMat K n) :
    cMatMul K n (cMatSmul K n z A) B = cMatSmul K n z (cMatMul K n A B) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (cMul K z (A i k)) (B k j)) =
       cMul K z (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j)))
  rw [finSum_map (cMul K z) (cMul_zero K _) (fun x y => cLeft_distrib K _ x y)]
  exact finSum_congr (fun k => cMul_assoc K _ _ _)

theorem cMatMul_smul_right (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A B : CMat K n) :
    cMatMul K n A (cMatSmul K n z B) = cMatSmul K n z (cMatMul K n A B) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (cMul K z (B k j))) =
       cMul K z (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j)))
  rw [finSum_map (cMul K z) (cMul_zero K _) (fun x y => cLeft_distrib K _ x y)]
  exact finSum_congr (fun k => by rw [← cMul_assoc, cMul_comm K (A i k) z, cMul_assoc])

theorem cMatMul_neg_left (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatMul K n (cMatNeg K n A) B = cMatNeg K n (cMatMul K n A B) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (cNeg K (A i k)) (B k j)) =
       cNeg K (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j)))
  rw [finSum_map (cNeg K) (cNeg_zero K) (fun x y => cNeg_add K x y)]
  exact finSum_congr (fun k => cNeg_mul K _ _)

theorem cMatMul_neg_right (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatMul K n A (cMatNeg K n B) = cMatNeg K n (cMatMul K n A B) := by
  funext i j
  show finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (cNeg K (B k j))) =
       cNeg K (finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (B k j)))
  rw [finSum_map (cNeg K) (cNeg_zero K) (fun x y => cNeg_add K x y)]
  exact finSum_congr (fun k => cMul_neg K _ _)

theorem cMatConjTranspose_mul (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatConjTranspose K n (cMatMul K n A B) =
    cMatMul K n (cMatConjTranspose K n B) (cMatConjTranspose K n A) := by
  funext i j
  show cConj K (finSum (cZero K) (cAdd K) (fun k => cMul K (A j k) (B k i))) =
       finSum (cZero K) (cAdd K) (fun k => cMul K (cConj K (B k i)) (cConj K (A j k)))
  rw [finSum_map (cConj K) (cConj_zero K) (fun x y => cConj_add K x y)]
  exact finSum_congr (fun k => by rw [cConj_mul, cMul_comm])

theorem cMatConjTranspose_add (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatConjTranspose K n (cMatAdd K n A B) =
    cMatAdd K n (cMatConjTranspose K n A) (cMatConjTranspose K n B) := by
  funext i j; exact cConj_add K _ _

theorem cMatConjTranspose_neg (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatConjTranspose K n (cMatNeg K n A) = cMatNeg K n (cMatConjTranspose K n A) := by
  funext i j; exact cConj_neg K _

theorem cMatConjTranspose_smul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatConjTranspose K n (cMatSmul K n z A) = cMatSmul K n (cConj K z) (cMatConjTranspose K n A) := by
  funext i j; exact cConj_mul K z (A j i)

theorem cMatTrace_add (K : EuclideanField) (n : Nat) (A B : CMat K n) :
    cMatTrace K n (cMatAdd K n A B) = cAdd K (cMatTrace K n A) (cMatTrace K n B) :=
  finSum_add (cAdd_assoc K) (cAdd_comm K) (cZero_add K (cZero K)) _ _

theorem cMatTrace_neg (K : EuclideanField) (n : Nat) (A : CMat K n) :
    cMatTrace K n (cMatNeg K n A) = cNeg K (cMatTrace K n A) :=
  (finSum_map (cNeg K) (cNeg_zero K) (fun x y => cNeg_add K x y) _).symm

theorem cMatTrace_smul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) :
    cMatTrace K n (cMatSmul K n z A) = cMul K z (cMatTrace K n A) :=
  (finSum_map (cMul K z) (cMul_zero K _) (fun x y => cLeft_distrib K _ x y) _).symm

/-! ### Section 4: Part 1 — Compact Obstruction -/

theorem real_lie_zero_smul (K : EuclideanField) (L : RealLieAlgebra K) (x : L.carrier) :
    L.smul K.zero x = L.zero := by
  have h1 : L.add (L.smul K.zero x) (L.smul K.zero x) = L.add (L.smul K.zero x) L.zero := by
    rw [← L.add_smul, K.zero_add, L.add_comm (L.smul K.zero x) L.zero, L.zero_add]
  have h2 := congrArg (L.add (L.neg (L.smul K.zero x))) h1
  rw [← L.add_assoc, ← L.add_assoc, L.add_comm (L.neg _) _, L.add_neg_cancel,
      L.zero_add, L.zero_add] at h2
  exact h2

theorem real_lie_bracket_zero_left (K : EuclideanField) (L : RealLieAlgebra K) (y : L.carrier) :
    L.bracket L.zero y = L.zero := by
  have h := L.bracket_smul_left K.zero L.zero y
  rw [real_lie_zero_smul, real_lie_zero_smul] at h
  exact h

theorem part1_compact_obstruction (K : EuclideanField) (L : RealLieAlgebra K)
    (hB : Nonempty (NegDefInvariantForm K L))
    (h e f : L.carrier)
    (hhe : L.bracket h e = L.smul (two K) e)
    (hhf : L.bracket h f = L.smul (K.neg (two K)) f)
    (hef : L.bracket e f = h) :
    h = L.zero ∧ e = L.zero ∧ f = L.zero := by
  rcases hB with ⟨B⟩
  have h4_ne : K.add (two K) (two K) ≠ K.zero :=
    k_ne_zero_of_pos K (k_pos_add_pos K (k_lt_zero_two K) (k_lt_zero_two K))
  have hinv_e : B.form (L.bracket h e) e = K.neg (B.form e (L.bracket h e)) := B.invariant h e e
  rw [hhe, B.map_smul_left, B.symm e (L.smul (two K) e), B.map_smul_left] at hinv_e
  have hsum_e : K.mul (K.add (two K) (two K)) (B.form e e) = K.zero := by
    rw [k_right_distrib]
    conv => lhs; arg 2; rw [hinv_e]
    exact k_neg_add_cancel K _
  have hBee : B.form e e = K.zero := k_mul_eq_zero_left K h4_ne hsum_e
  have he0 : e = L.zero := by
    rcases B.neg_def e with hlt | heq
    · rw [hBee] at hlt; exact absurd hlt (K.lt_irrefl K.zero)
    · exact heq
  have hinv_f : B.form (L.bracket h f) f = K.neg (B.form f (L.bracket h f)) := B.invariant h f f
  rw [hhf, B.map_smul_left, B.symm f (L.smul (K.neg (two K)) f), B.map_smul_left,
      k_neg_mul, k_neg_neg] at hinv_f
  have hsum_f : K.mul (K.add (two K) (two K)) (B.form f f) = K.zero := by
    rw [k_right_distrib]
    conv => lhs; arg 2; rw [← hinv_f]
    exact k_neg_add_cancel K _
  have hBff : B.form f f = K.zero := k_mul_eq_zero_left K h4_ne hsum_f
  have hf0 : f = L.zero := by
    rcases B.neg_def f with hlt | heq
    · rw [hBff] at hlt; exact absurd hlt (K.lt_irrefl K.zero)
    · exact heq
  have hh0 : h = L.zero := by
    rw [← hef, he0, real_lie_bracket_zero_left]
  exact ⟨hh0, he0, hf0⟩

/-! ### Section 5: Part 2 — General Existence in Any Compact Real Form -/

theorem clie_add_zero (K : EuclideanField) (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

theorem clie_neg_add_cancel (K : EuclideanField) (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.add (g.neg x) x = g.zero := by
  rw [g.add_comm, g.add_neg_cancel]

theorem clie_add_left_cancel (K : EuclideanField) (g : ComplexLieAlgebra K) {x y z : g.carrier}
    (h : g.add x y = g.add x z) : y = z := by
  have h1 := congrArg (g.add (g.neg x)) h
  rw [← g.add_assoc, ← g.add_assoc, clie_neg_add_cancel, g.zero_add, g.zero_add] at h1
  exact h1

theorem clie_neg_unique (K : EuclideanField) (g : ComplexLieAlgebra K) {x y : g.carrier}
    (h : g.add x y = g.zero) : y = g.neg x := by
  apply clie_add_left_cancel K g (x := x)
  rw [h, g.add_neg_cancel]

theorem clie_zero_smul (K : EuclideanField) (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.smul (cZero K) x = g.zero := by
  apply clie_add_left_cancel K g (x := g.smul (cZero K) x)
  rw [← g.add_smul, cZero_add, clie_add_zero]

theorem clie_neg_smul (K : EuclideanField) (g : ComplexLieAlgebra K) (z : ComplexOver K) (x : g.carrier) :
    g.smul (cNeg K z) x = g.neg (g.smul z x) := by
  apply clie_neg_unique K g
  rw [← g.add_smul, cAdd_neg_cancel, clie_zero_smul]

theorem clie_smul_neg (K : EuclideanField) (g : ComplexLieAlgebra K) (z : ComplexOver K) (x : g.carrier) :
    g.smul z (g.neg x) = g.neg (g.smul z x) := by
  apply clie_neg_unique K g
  rw [← g.smul_add, g.add_neg_cancel]
  apply clie_add_left_cancel K g (x := g.smul z g.zero)
  rw [← g.smul_add, g.zero_add, clie_add_zero]

theorem clie_neg_neg (K : EuclideanField) (g : ComplexLieAlgebra K) (x : g.carrier) :
    g.neg (g.neg x) = x := by
  symm
  exact clie_neg_unique K g (clie_neg_add_cancel K g x)

theorem clie_neg_add (K : EuclideanField) (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.neg (g.add x y) = g.add (g.neg x) (g.neg y) := by
  symm
  apply clie_neg_unique K g
  rw [g.add_assoc, ← g.add_assoc y (g.neg x) (g.neg y), g.add_comm y (g.neg x),
      g.add_assoc (g.neg x) y (g.neg y), g.add_neg_cancel, clie_add_zero, g.add_neg_cancel]

theorem clie_bracket_add_right (K : EuclideanField) (g : ComplexLieAlgebra K) (x y z : g.carrier) :
    g.bracket x (g.add y z) = g.add (g.bracket x y) (g.bracket x z) := by
  rw [g.bracket_antisymm, g.bracket_add_left, clie_neg_add,
      ← g.bracket_antisymm x y, ← g.bracket_antisymm x z]

theorem clie_bracket_smul_right (K : EuclideanField) (g : ComplexLieAlgebra K)
    (a : ComplexOver K) (x y : g.carrier) :
    g.bracket x (g.smul a y) = g.smul a (g.bracket x y) := by
  rw [g.bracket_antisymm, g.bracket_smul_left, ← clie_smul_neg, ← g.bracket_antisymm]

theorem clie_bracket_neg_left (K : EuclideanField) (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.bracket (g.neg x) y = g.neg (g.bracket x y) := by
  have h := g.bracket_smul_left (cNeg K (cOne K)) x y
  rw [clie_neg_smul, g.one_smul, clie_neg_smul, g.one_smul] at h
  exact h

theorem clie_bracket_neg_right (K : EuclideanField) (g : ComplexLieAlgebra K) (x y : g.carrier) :
    g.bracket x (g.neg y) = g.neg (g.bracket x y) := by
  rw [g.bracket_antisymm, clie_bracket_neg_left, ← g.bracket_antisymm]

theorem tau_map_neg (K : EuclideanField) (g : ComplexLieAlgebra K) (σ : CompactInvolution K g)
    (x : g.carrier) : σ.tau (g.neg x) = g.neg (σ.tau x) := by
  have h := σ.map_smul (cNeg K (cOne K)) x
  rw [clie_neg_smul, g.one_smul, cConj_neg, cConj_one, clie_neg_smul, g.one_smul] at h
  exact h

theorem part2_compact_existence (K : EuclideanField) (g : ComplexLieAlgebra K)
    (σ : CompactInvolution K g) (t : Sl2Triple K g)
    (hsym : IsTauSymmetricTriple K g σ t) :
    ∃ u₁ u₂ u₃ : g.carrier,
      σ.tau u₁ = u₁ ∧ σ.tau u₂ = u₂ ∧ σ.tau u₃ = u₃ ∧
      g.bracket u₁ u₂ = u₃ ∧ g.bracket u₂ u₃ = u₁ ∧ g.bracket u₃ u₁ = u₂ ∧
      t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁ ∧
      t.e = g.add u₂ (g.neg (g.smul (cI K) u₃)) ∧
      t.f = g.add (g.neg u₂) (g.neg (g.smul (cI K) u₃)) := by
  let zH : ComplexOver K := cOfReal K (half K)
  let zIH : ComplexOver K := cMul K (cOfReal K (half K)) (cI K)
  let u₁ : g.carrier := g.smul zIH t.h
  let u₂ : g.carrier := g.smul zH (g.add t.e (g.neg t.f))
  let u₃ : g.carrier := g.smul zIH (g.add t.e t.f)
  rcases hsym with ⟨hth, hte, htf⟩
  have hconj_zH : cConj K zH = zH := cConj_ofReal K (half K)
  have hconj_zIH : cConj K zIH = cNeg K zIH := by
    show cConj K (cMul K (cOfReal K (half K)) (cI K)) =
      cNeg K (cMul K (cOfReal K (half K)) (cI K))
    rw [cConj_mul, cConj_ofReal, cConj_cI, cMul_neg]
  have htau1 : σ.tau u₁ = u₁ := by
    show σ.tau (g.smul zIH t.h) = g.smul zIH t.h
    rw [σ.map_smul, hconj_zIH, hth, clie_neg_smul, clie_smul_neg, clie_neg_neg]
  have htau2 : σ.tau u₂ = u₂ := by
    show σ.tau (g.smul zH (g.add t.e (g.neg t.f))) = g.smul zH (g.add t.e (g.neg t.f))
    rw [σ.map_smul, hconj_zH, σ.map_add, tau_map_neg, hte, htf, clie_neg_neg, g.add_comm]
  have htau3 : σ.tau u₃ = u₃ := by
    show σ.tau (g.smul zIH (g.add t.e t.f)) = g.smul zIH (g.add t.e t.f)
    rw [σ.map_smul, hconj_zIH, σ.map_add, hte, htf, ← clie_neg_add,
        clie_neg_smul, clie_smul_neg, clie_neg_neg, g.add_comm]
  have hzH_two : cMul K zH (cOfReal K (two K)) = cOne K := by
    show cMul K (cOfReal K (half K)) (cOfReal K (two K)) = cOne K
    rw [← cOfReal_mul, k_half_mul_two]; rfl
  have hzIH_zH_two : cMul K (cMul K zIH zH) (cOfReal K (two K)) = zIH := by
    rw [cMul_assoc, hzH_two, cMul_one]
  have hzH_zIH_two : cMul K (cMul K zH zIH) (cOfReal K (two K)) = zIH := by
    rw [cMul_comm K zH zIH, hzIH_zH_two]
  have hbr12 : g.bracket u₁ u₂ = u₃ := by
    show g.bracket (g.smul zIH t.h) (g.smul zH (g.add t.e (g.neg t.f))) = g.smul zIH (g.add t.e t.f)
    rw [g.bracket_smul_left, clie_bracket_smul_right, ← g.mul_smul,
        clie_bracket_add_right, clie_bracket_neg_right, t.br_he, t.br_hf,
        clie_neg_smul, clie_neg_neg, ← g.smul_add, ← g.mul_smul, hzIH_zH_two]
  have hbr23 : g.bracket u₂ u₃ = u₁ := by
    show g.bracket (g.smul zH (g.add t.e (g.neg t.f))) (g.smul zIH (g.add t.e t.f)) = g.smul zIH t.h
    rw [g.bracket_smul_left, clie_bracket_smul_right, ← g.mul_smul,
        g.bracket_add_left, clie_bracket_add_right, clie_bracket_add_right,
        g.bracket_self, g.zero_add, t.br_ef,
        clie_bracket_neg_left, clie_bracket_neg_left, g.bracket_self,
        g.bracket_antisymm t.f t.e, t.br_ef, clie_neg_neg]
    have hneg0 : g.neg g.zero = g.zero := by
      symm; exact clie_neg_unique K g (g.zero_add g.zero)
    rw [hneg0, clie_add_zero]
    have h2h : g.add t.h t.h = g.smul (cOfReal K (two K)) t.h := by
      unfold two
      rw [cOfReal_add, g.add_smul]
      show g.add t.h t.h = g.add (g.smul (cOne K) t.h) (g.smul (cOne K) t.h)
      rw [g.one_smul]
    rw [h2h, ← g.mul_smul, hzH_zIH_two]
  have hzIH_sq_two : cMul K (cMul K zIH zIH) (cNeg K (cOfReal K (two K))) = zH := by
    show cMul K (cMul K (cMul K (cOfReal K (half K)) (cI K)) (cMul K (cOfReal K (half K)) (cI K)))
              (cNeg K (cOfReal K (two K))) = cOfReal K (half K)
    have h1 : cMul K (cMul K (cOfReal K (half K)) (cI K)) (cMul K (cOfReal K (half K)) (cI K)) =
        cNeg K (cOfReal K (K.mul (half K) (half K))) := by
      rw [cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
          cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one,
          cMul_neg, ← cOfReal_mul]
    rw [h1, cNeg_mul, cMul_neg, cNeg_neg, ← cOfReal_mul, K.mul_assoc, k_half_mul_two, k_mul_one]
  have hbr31 : g.bracket u₃ u₁ = u₂ := by
    show g.bracket (g.smul zIH (g.add t.e t.f)) (g.smul zIH t.h) = g.smul zH (g.add t.e (g.neg t.f))
    rw [g.bracket_smul_left, clie_bracket_smul_right, ← g.mul_smul,
        g.bracket_add_left, g.bracket_antisymm t.e t.h, g.bracket_antisymm t.f t.h,
        t.br_he, t.br_hf, clie_neg_smul, clie_neg_neg, ← clie_neg_smul]
    have h2f : g.smul (cOfReal K (two K)) t.f =
        g.smul (cNeg K (cOfReal K (two K))) (g.neg t.f) := by
      rw [clie_neg_smul, clie_smul_neg, clie_neg_neg]
    rw [h2f, ← g.smul_add, ← g.mul_smul, hzIH_sq_two]
  have hrec_h : t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁ := by
    show t.h = g.smul (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (g.smul zIH t.h)
    rw [← g.mul_smul]
    have hcoef : cMul K (cNeg K (cMul K (cOfReal K (two K)) (cI K))) zIH = cOne K := by
      show cMul K (cNeg K (cMul K (cOfReal K (two K)) (cI K)))
                  (cMul K (cOfReal K (half K)) (cI K)) = cOne K
      rw [cNeg_mul, cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
          cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one,
          cMul_neg, cNeg_neg, ← cOfReal_mul, k_two_mul_half]
      rfl
    rw [hcoef, g.one_smul]
  have hni_u3 : g.neg (g.smul (cI K) u₃) = g.smul zH (g.add t.e t.f) := by
    show g.neg (g.smul (cI K) (g.smul zIH (g.add t.e t.f))) = g.smul zH (g.add t.e t.f)
    rw [← g.mul_smul, ← clie_neg_smul]
    have hcoef : cNeg K (cMul K (cI K) zIH) = zH := by
      show cNeg K (cMul K (cI K) (cMul K (cOfReal K (half K)) (cI K))) = cOfReal K (half K)
      rw [← cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), cMul_assoc,
          cI_mul_cI, cMul_neg, cMul_one, cNeg_neg]
    rw [hcoef]
  have hrec_e : t.e = g.add u₂ (g.neg (g.smul (cI K) u₃)) := by
    rw [hni_u3]
    show t.e = g.add (g.smul zH (g.add t.e (g.neg t.f))) (g.smul zH (g.add t.e t.f))
    rw [← g.smul_add, g.add_assoc, ← g.add_assoc (g.neg t.f) t.e t.f,
        g.add_comm (g.neg t.f) t.e, g.add_assoc t.e (g.neg t.f) t.f,
        clie_neg_add_cancel, clie_add_zero]
    rw [g.smul_add, ← g.add_smul]
    have hsum : cAdd K zH zH = cOne K := by
      show cAdd K (cOfReal K (half K)) (cOfReal K (half K)) = cOne K
      rw [← cOfReal_add, k_half_add_half]; rfl
    rw [hsum, g.one_smul]
  have hrec_f : t.f = g.add (g.neg u₂) (g.neg (g.smul (cI K) u₃)) := by
    rw [hni_u3]
    show t.f = g.add (g.neg (g.smul zH (g.add t.e (g.neg t.f)))) (g.smul zH (g.add t.e t.f))
    rw [← clie_smul_neg, clie_neg_add, clie_neg_neg, ← g.smul_add,
        g.add_assoc, ← g.add_assoc t.f t.e t.f, g.add_comm t.f t.e, g.add_assoc t.e t.f t.f,
        ← g.add_assoc (g.neg t.e) t.e (g.add t.f t.f), clie_neg_add_cancel, g.zero_add,
        g.smul_add, ← g.add_smul]
    have hsum : cAdd K zH zH = cOne K := by
      show cAdd K (cOfReal K (half K)) (cOfReal K (half K)) = cOne K
      rw [← cOfReal_add, k_half_add_half]; rfl
    rw [hsum, g.one_smul]
  exact ⟨u₁, u₂, u₃, htau1, htau2, htau3, hbr12, hbr23, hbr31, hrec_h, hrec_e, hrec_f⟩

/-! ### Section 6: Part 3 — Explicit Spin-(n-1)/2 Principal su(2) inside su(n) -/

def spinWeight (K : EuclideanField) (n : Nat) (i : Fin n) : K.carrier :=
  sub K (ofNat K (n - 1)) (K.mul (two K) (ofNat K i.val))

def spinH (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j => if i = j then cOfReal K (spinWeight K n i) else cZero K

def spinCoeff (K : EuclideanField) (n : Nat) (k : Nat) (hk : k + 1 < n) : K.carrier :=
  K.sqrt (ofNat K ((k + 1) * (n - 1 - k)))
    (ofNat_pos K _ (Nat.mul_pos (Nat.succ_pos k) (by omega)))

def spinE (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j =>
    if h : i.val + 1 = j.val then
      cOfReal K (spinCoeff K n i.val (by omega))
    else cZero K

def spinF (K : EuclideanField) (n : Nat) : CMat K n :=
  fun i j =>
    if h : j.val + 1 = i.val then
      cOfReal K (spinCoeff K n j.val (by omega))
    else cZero K

theorem spinH_conjTranspose (K : EuclideanField) (n : Nat) :
    cMatConjTranspose K n (spinH K n) = spinH K n := by
  funext i j
  show cConj K (if j = i then cOfReal K (spinWeight K n j) else cZero K) =
       if i = j then cOfReal K (spinWeight K n i) else cZero K
  by_cases h : i = j
  · subst h; simp [cConj_ofReal]
  · have hji : j ≠ i := fun h' => h h'.symm
    simp [h, hji, cConj_zero]

theorem spinE_conjTranspose (K : EuclideanField) (n : Nat) :
    cMatConjTranspose K n (spinE K n) = spinF K n := by
  funext i j
  show cConj K (spinE K n j i) = spinF K n i j
  unfold spinE spinF
  by_cases h : j.val + 1 = i.val
  · simp [h, cConj_ofReal]
  · simp [h, cConj_zero]

theorem spinF_conjTranspose (K : EuclideanField) (n : Nat) :
    cMatConjTranspose K n (spinF K n) = spinE K n := by
  funext i j
  show cConj K (spinF K n j i) = spinE K n i j
  unfold spinE spinF
  by_cases h : i.val + 1 = j.val
  · simp [h, cConj_ofReal]
  · simp [h, cConj_zero]

theorem spinE_trace (K : EuclideanField) (n : Nat) :
    cMatTrace K n (spinE K n) = cZero K := by
  show finSum (cZero K) (cAdd K) (fun i => spinE K n i i) = cZero K
  have hcongr : finSum (cZero K) (cAdd K) (fun i => spinE K n i i) =
      finSum (cZero K) (cAdd K) (fun _ : Fin n => cZero K) := by
    apply finSum_congr
    intro i
    unfold spinE
    simp
  rw [hcongr, finSum_zero (cZero_add K (cZero K))]

theorem spinF_trace (K : EuclideanField) (n : Nat) :
    cMatTrace K n (spinF K n) = cZero K := by
  show finSum (cZero K) (cAdd K) (fun i => spinF K n i i) = cZero K
  have hcongr : finSum (cZero K) (cAdd K) (fun i => spinF K n i i) =
      finSum (cZero K) (cAdd K) (fun _ : Fin n => cZero K) := by
    apply finSum_congr
    intro i
    unfold spinF
    simp
  rw [hcongr, finSum_zero (cZero_add K (cZero K))]

theorem finSum_ofNat_doubled (K : EuclideanField) :
    ∀ m : Nat, finSum K.zero K.add (fun i : Fin m => K.mul (two K) (ofNat K i.val)) =
      ofNat K (m * (m - 1))
  | 0 => rfl
  | 1 => by
    show K.add K.zero (K.mul (two K) K.zero) = K.zero
    rw [K.zero_add, k_mul_zero]
  | m + 2 => by
    show K.add (finSum K.zero K.add (fun i : Fin (m + 1) => K.mul (two K) (ofNat K i.val)))
               (K.mul (two K) (ofNat K (m + 1))) = ofNat K ((m + 2) * (m + 1))
    rw [finSum_ofNat_doubled K (m + 1)]
    rw [← ofNat_two K, ← ofNat_mul, ← ofNat_add]
    have hnat : (m + 1) * (m + 1 - 1) + 2 * (m + 1) = (m + 2) * (m + 1) := by
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub, Nat.mul_comm (m + 1) m, ← Nat.add_mul]
    rw [hnat]

theorem finSum_const_k (K : EuclideanField) (c : K.carrier) :
    ∀ m : Nat, finSum K.zero K.add (fun _ : Fin m => c) = K.mul (ofNat K m) c
  | 0 => (k_zero_mul K c).symm
  | m + 1 => by
    show K.add (finSum K.zero K.add (fun _ : Fin m => c)) c =
      K.mul (K.add (ofNat K m) K.one) c
    rw [finSum_const_k K c m, k_right_distrib, K.one_mul]

theorem spinH_trace (K : EuclideanField) (n : Nat) :
    cMatTrace K n (spinH K n) = cZero K := by
  show finSum (cZero K) (cAdd K) (fun i : Fin n => spinH K n i i) = cZero K
  have h1 : finSum (cZero K) (cAdd K) (fun i : Fin n => spinH K n i i) =
      cOfReal K (finSum K.zero K.add (fun i : Fin n => spinWeight K n i)) := by
    rw [finSum_map (cOfReal K) rfl (fun x y => cOfReal_add K x y)]
    apply finSum_congr
    intro i
    unfold spinH
    simp
  rw [h1]
  have hsum : finSum K.zero K.add (fun i : Fin n => spinWeight K n i) = K.zero := by
    unfold spinWeight sub
    rw [finSum_add K.add_assoc K.add_comm (K.zero_add K.zero)]
    rw [finSum_const_k K (ofNat K (n - 1)) n]
    rw [← finSum_map K.neg (k_neg_zero K) (k_neg_add K)]
    rw [finSum_ofNat_doubled K n, ← ofNat_mul, K.add_neg_cancel]
  rw [hsum]; rfl

theorem spinWeight_step (K : EuclideanField) (n : Nat) (i j : Fin n) (h : i.val + 1 = j.val) :
    sub K (spinWeight K n i) (spinWeight K n j) = two K := by
  unfold spinWeight sub
  rw [← h]
  show K.add (K.add (ofNat K (n - 1)) (K.neg (K.mul (two K) (ofNat K i.val))))
             (K.neg (K.add (ofNat K (n - 1)) (K.neg (K.mul (two K) (K.add (ofNat K i.val) K.one))))) =
       two K
  rw [k_neg_add, k_neg_neg, K.left_distrib, k_mul_one]
  rw [K.add_assoc (ofNat K (n - 1)), ← K.add_assoc (K.neg (K.mul (two K) (ofNat K i.val))) (K.neg (ofNat K (n - 1))),
      K.add_comm (K.neg (K.mul (two K) (ofNat K i.val))) (K.neg (ofNat K (n - 1))),
      K.add_assoc (K.neg (ofNat K (n - 1))),
      ← K.add_assoc (ofNat K (n - 1)) (K.neg (ofNat K (n - 1))), K.add_neg_cancel, K.zero_add,
      ← K.add_assoc, k_neg_add_cancel, K.zero_add]

theorem spinH_mul_left (K : EuclideanField) (n : Nat) (A : CMat K n) (i j : Fin n) :
    cMatMul K n (spinH K n) A i j = cMul K (cOfReal K (spinWeight K n i)) (A i j) := by
  show finSum (cZero K) (cAdd K) (fun k => cMul K (spinH K n i k) (A k j)) = _
  rw [finSum_single (cZero_add K) (cAdd_zero K) i]
  · unfold spinH; simp
  · intro k hk
    unfold spinH
    have hne : i ≠ k := fun h => hk h.symm
    simp [hne, cZero_mul]

theorem spinH_mul_right (K : EuclideanField) (n : Nat) (A : CMat K n) (i j : Fin n) :
    cMatMul K n A (spinH K n) i j = cMul K (A i j) (cOfReal K (spinWeight K n j)) := by
  show finSum (cZero K) (cAdd K) (fun k => cMul K (A i k) (spinH K n k j)) = _
  rw [finSum_single (cZero_add K) (cAdd_zero K) j]
  · unfold spinH; simp
  · intro k hk
    unfold spinH
    simp [hk, cMul_zero]

theorem spin_comm_HE (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinH K n) (spinE K n) = cMatSmul K n (cOfReal K (two K)) (spinE K n) := by
  funext i j
  show cAdd K (cMatMul K n (spinH K n) (spinE K n) i j)
              (cNeg K (cMatMul K n (spinE K n) (spinH K n) i j)) =
       cMul K (cOfReal K (two K)) (spinE K n i j)
  rw [spinH_mul_left, spinH_mul_right, cMul_comm K (spinE K n i j), ← cNeg_mul, ← cRight_distrib,
      ← cOfReal_neg, ← cOfReal_add]
  unfold spinE
  by_cases h : i.val + 1 = j.val
  · simp only [h, dite_true]
    have hstep := spinWeight_step K n i j h
    unfold sub at hstep
    rw [hstep]
  · simp [h, cMul_zero]

theorem spin_comm_HF (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinH K n) (spinF K n) = cMatSmul K n (cNeg K (cOfReal K (two K))) (spinF K n) := by
  funext i j
  show cAdd K (cMatMul K n (spinH K n) (spinF K n) i j)
              (cNeg K (cMatMul K n (spinF K n) (spinH K n) i j)) =
       cMul K (cNeg K (cOfReal K (two K))) (spinF K n i j)
  rw [spinH_mul_left, spinH_mul_right, cMul_comm K (spinF K n i j), ← cNeg_mul, ← cRight_distrib,
      ← cOfReal_neg, ← cOfReal_add]
  unfold spinF
  by_cases h : j.val + 1 = i.val
  · simp only [h, dite_true]
    have hstep := spinWeight_step K n j i h
    unfold sub at hstep
    have hneg : K.add (spinWeight K n i) (K.neg (spinWeight K n j)) = K.neg (two K) := by
      rw [← hstep, k_neg_add, k_neg_neg, K.add_comm]
    rw [hneg, cOfReal_neg]
  · simp [h, cMul_zero]

theorem spin_EF_mul (K : EuclideanField) (n : Nat) (i j : Fin n) :
    cMatMul K n (spinE K n) (spinF K n) i j =
      if i = j then
        if i.val + 1 < n then cOfReal K (ofNat K ((i.val + 1) * (n - 1 - i.val)))
        else cZero K
      else cZero K := by
  show finSum (cZero K) (cAdd K) (fun k => cMul K (spinE K n i k) (spinF K n k j)) = _
  by_cases hi : i.val + 1 < n
  · let k₀ : Fin n := ⟨i.val + 1, hi⟩
    rw [finSum_single (cZero_add K) (cAdd_zero K) k₀]
    · by_cases hij : i = j
      · subst hij
        simp only [ite_true, hi]
        unfold spinE spinF
        have hk : i.val + 1 = k₀.val := rfl
        simp only [hk, dite_true]
        rw [← cOfReal_mul]
        unfold spinCoeff
        rw [K.sqrt_sq]
      · simp only [hij, ite_false]
        unfold spinF
        have hne : ¬ (j.val + 1 = k₀.val) := by
          intro heq
          apply hij
          exact Fin.ext (by
            have : i.val + 1 = k₀.val := rfl
            omega)
        simp [hne, cMul_zero]
    · intro k hk
      unfold spinE
      have hne : ¬ (i.val + 1 = k.val) := by
        intro heq
        apply hk
        exact Fin.ext heq.symm
      simp [hne, cZero_mul]
  · have hcongr : finSum (cZero K) (cAdd K) (fun k => cMul K (spinE K n i k) (spinF K n k j)) =
        finSum (cZero K) (cAdd K) (fun _ : Fin n => cZero K) := by
      apply finSum_congr
      intro k
      unfold spinE
      have hne : ¬ (i.val + 1 = k.val) := by omega
      simp [hne, cZero_mul]
    rw [hcongr, finSum_zero (cZero_add K (cZero K))]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hij]

theorem spin_FE_mul (K : EuclideanField) (n : Nat) (i j : Fin n) :
    cMatMul K n (spinF K n) (spinE K n) i j =
      if i = j then
        if 0 < i.val then cOfReal K (ofNat K (i.val * (n - i.val)))
        else cZero K
      else cZero K := by
  show finSum (cZero K) (cAdd K) (fun k => cMul K (spinF K n i k) (spinE K n k j)) = _
  by_cases hi : 0 < i.val
  · let k₀ : Fin n := ⟨i.val - 1, by omega⟩
    rw [finSum_single (cZero_add K) (cAdd_zero K) k₀]
    · by_cases hij : i = j
      · subst hij
        simp only [ite_true, hi]
        unfold spinF spinE
        have hk : k₀.val + 1 = i.val := by show i.val - 1 + 1 = i.val; omega
        simp only [hk, dite_true]
        rw [← cOfReal_mul]
        unfold spinCoeff
        rw [K.sqrt_sq]
        have hnat : (k₀.val + 1) * (n - 1 - k₀.val) = i.val * (n - i.val) := by
          have hk1 : k₀.val = i.val - 1 := rfl
          rw [hk1]
          have h1 : i.val - 1 + 1 = i.val := by omega
          have h2 : n - 1 - (i.val - 1) = n - i.val := by omega
          rw [h1, h2]
        rw [hnat]
      · simp only [hij, ite_false]
        unfold spinE
        have hne : ¬ (k₀.val + 1 = j.val) := by
          intro heq
          apply hij
          exact Fin.ext (by
            have : k₀.val = i.val - 1 := rfl
            omega)
        simp [hne, cMul_zero]
    · intro k hk
      unfold spinF
      have hne : ¬ (k.val + 1 = i.val) := by
        intro heq
        apply hk
        exact Fin.ext (by
          show k.val = i.val - 1
          omega)
      simp [hne, cZero_mul]
  · have hcongr : finSum (cZero K) (cAdd K) (fun k => cMul K (spinF K n i k) (spinE K n k j)) =
        finSum (cZero K) (cAdd K) (fun _ : Fin n => cZero K) := by
      apply finSum_congr
      intro k
      unfold spinF
      have hne : ¬ (k.val + 1 = i.val) := by omega
      simp [hne, cZero_mul]
    rw [hcongr, finSum_zero (cZero_add K (cZero K))]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [hij]

theorem spin_comm_EF (K : EuclideanField) (n : Nat) :
    cMatComm K n (spinE K n) (spinF K n) = spinH K n := by
  funext i j
  show cAdd K (cMatMul K n (spinE K n) (spinF K n) i j)
              (cNeg K (cMatMul K n (spinF K n) (spinE K n) i j)) = spinH K n i j
  rw [spin_EF_mul, spin_FE_mul]
  unfold spinH
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hnat_id : ∀ (a b : Nat), a < b →
        sub K (ofNat K ((a + 1) * (b - 1 - a))) (ofNat K (a * (b - a))) =
        sub K (ofNat K (b - 1)) (K.mul (two K) (ofNat K a)) := by
      intro a b hab
      have hge : (a + 1) * (b - 1 - a) + 2 * a = a * (b - a) + (b - 1) := by
        have h1 : (a + 1) * (b - 1 - a) = a * (b - 1 - a) + (b - 1 - a) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h2 : a * (b - a) = a * (b - 1 - a) + a := by
          have hb : b - a = (b - 1 - a) + 1 := by omega
          rw [hb, Nat.mul_add, Nat.mul_one]
        omega
      have hcast := congrArg (ofNat K) hge
      rw [ofNat_add, ofNat_add, ofNat_mul K 2 a, ofNat_two] at hcast
      unfold sub
      have h1 := congrArg (fun x => K.add x (K.neg (K.add (ofNat K (a * (b - a))) (K.mul (two K) (ofNat K a))))) hcast
      rw [k_neg_add] at h1
      have hlhs : K.add (K.add (ofNat K ((a + 1) * (b - 1 - a))) (K.mul (two K) (ofNat K a)))
            (K.add (K.neg (ofNat K (a * (b - a)))) (K.neg (K.mul (two K) (ofNat K a)))) =
          K.add (ofNat K ((a + 1) * (b - 1 - a))) (K.neg (ofNat K (a * (b - a)))) := by
        rw [K.add_assoc, ← K.add_assoc (K.mul (two K) (ofNat K a)) (K.neg (ofNat K (a * (b - a)))),
            K.add_comm (K.mul (two K) (ofNat K a)) (K.neg (ofNat K (a * (b - a)))),
            K.add_assoc (K.neg (ofNat K (a * (b - a)))), K.add_neg_cancel, k_add_zero]
      have hrhs : K.add (K.add (ofNat K (a * (b - a))) (ofNat K (b - 1)))
            (K.add (K.neg (ofNat K (a * (b - a)))) (K.neg (K.mul (two K) (ofNat K a)))) =
          K.add (ofNat K (b - 1)) (K.neg (K.mul (two K) (ofNat K a))) := by
        rw [K.add_assoc, ← K.add_assoc (ofNat K (b - 1)) (K.neg (ofNat K (a * (b - a)))),
            K.add_comm (ofNat K (b - 1)) (K.neg (ofNat K (a * (b - a)))),
            K.add_assoc (K.neg (ofNat K (a * (b - a)))),
            ← K.add_assoc (ofNat K (a * (b - a))) (K.neg (ofNat K (a * (b - a)))),
            K.add_neg_cancel, K.zero_add]
      rw [hlhs, hrhs] at h1
      exact h1
    have hhi : (if i.val + 1 < n then cOfReal K (ofNat K ((i.val + 1) * (n - 1 - i.val))) else cZero K) =
        cOfReal K (ofNat K ((i.val + 1) * (n - 1 - i.val))) := by
      by_cases h : i.val + 1 < n
      · simp [h]
      · have hzero : n - 1 - i.val = 0 := by omega
        simp only [h, ite_false, hzero, Nat.mul_zero, ofNat, cOfReal_zero]
    have hlo : (if 0 < i.val then cOfReal K (ofNat K (i.val * (n - i.val))) else cZero K) =
        cOfReal K (ofNat K (i.val * (n - i.val))) := by
      by_cases h : 0 < i.val
      · simp [h]
      · have hzero : i.val = 0 := by omega
        rw [if_neg h, hzero, Nat.zero_mul]; rfl
    rw [hhi, hlo, ← cOfReal_neg, ← cOfReal_add]
    exact congrArg (cOfReal K) (hnat_id i.val n i.isLt)
  · simp [hij, cNeg_zero, cZero_add]

theorem spin_schur_irreducible (K : EuclideanField) (n : Nat) (hn : 2 ≤ n) :
    ∀ M : CMat K n,
      cMatMul K n M (spinH K n) = cMatMul K n (spinH K n) M →
      cMatMul K n M (spinE K n) = cMatMul K n (spinE K n) M →
      ∃ c : ComplexOver K, M = cMatSmul K n c (cMatId K n) := by
  intro M hMH hME
  have hdiag : ∀ i j : Fin n, i ≠ j → M i j = cZero K := by
    intro i j hij
    have h1 := congrArg (fun A => A i j) hMH
    rw [spinH_mul_right, spinH_mul_left, cMul_comm K (M i j)] at h1
    have hdiff : cMul K (cOfReal K (sub K (spinWeight K n j) (spinWeight K n i))) (M i j) = cZero K := by
      unfold sub
      rw [cOfReal_add, cOfReal_neg, cRight_distrib, cNeg_mul, h1, cAdd_neg_cancel]
    have hne : sub K (spinWeight K n j) (spinWeight K n i) ≠ K.zero := by
      intro hzero
      have heq := (k_sub_eq_zero_iff K).mp hzero
      unfold spinWeight sub at heq
      have h1' := k_add_left_cancel K heq
      have h2' := congrArg K.neg h1'
      rw [k_neg_neg, k_neg_neg] at h2'
      have h3' : K.mul (two K) (sub K (ofNat K j.val) (ofNat K i.val)) = K.zero := by
        unfold sub
        rw [K.left_distrib, k_mul_neg, h2', K.add_neg_cancel]
      have h4' := k_mul_eq_zero_left K (k_two_ne_zero K) h3'
      have h5' := (k_sub_eq_zero_iff K).mp h4'
      have hval_ne : j.val ≠ i.val := fun hv => hij (Fin.ext hv.symm)
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hsub := ofNat_sub_eq K (Nat.le_of_lt hlt)
        have hpos : K.lt K.zero (ofNat K (i.val - j.val)) := ofNat_pos K _ (by omega)
        rw [← hsub, h5', k_sub_self] at hpos
        exact K.lt_irrefl K.zero hpos
      · have hsub := ofNat_sub_eq K (Nat.le_of_lt hgt)
        have hpos : K.lt K.zero (ofNat K (j.val - i.val)) := ofNat_pos K _ (by omega)
        rw [← hsub, h5', k_sub_self] at hpos
        exact K.lt_irrefl K.zero hpos
    exact cOfReal_mul_eq_zero_left K hne hdiff
  have hstep : ∀ (k : Nat) (hk : k + 1 < n),
      M ⟨k, by omega⟩ ⟨k, by omega⟩ = M ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    let i : Fin n := ⟨k, by omega⟩
    let j : Fin n := ⟨k + 1, hk⟩
    have h1 := congrArg (fun A => A i j) hME
    have hlhs : cMatMul K n M (spinE K n) i j = cMul K (M i i) (spinE K n i j) := by
      show finSum (cZero K) (cAdd K) (fun l => cMul K (M i l) (spinE K n l j)) = _
      rw [finSum_single (cZero_add K) (cAdd_zero K) i]
      intro l hl
      rw [hdiag i l (fun h => hl h.symm), cZero_mul]
    have hrhs : cMatMul K n (spinE K n) M i j = cMul K (spinE K n i j) (M j j) := by
      show finSum (cZero K) (cAdd K) (fun l => cMul K (spinE K n i l) (M l j)) = _
      rw [finSum_single (cZero_add K) (cAdd_zero K) j]
      intro l hl
      rw [hdiag l j hl, cMul_zero]
    rw [hlhs, hrhs, cMul_comm K (M i i)] at h1
    have hcoeff : spinE K n i j = cOfReal K (spinCoeff K n k hk) := by
      unfold spinE
      have heq : i.val + 1 = j.val := rfl
      simp only [heq, dite_true]; rfl
    rw [hcoeff] at h1
    have hdiff : cMul K (cOfReal K (spinCoeff K n k hk)) (cAdd K (M i i) (cNeg K (M j j))) = cZero K := by
      rw [cLeft_distrib, cMul_neg, h1, cAdd_neg_cancel]
    have hcne : spinCoeff K n k hk ≠ K.zero :=
      k_ne_zero_of_pos K (K.sqrt_pos _ _)
    have hzero := cOfReal_mul_eq_zero_left K hcne hdiff
    have h2 := congrArg (fun z => cAdd K z (M j j)) hzero
    rw [cAdd_assoc, cNeg_add_cancel, cAdd_zero, cZero_add] at h2
    exact h2
  have hconst : ∀ (k : Nat) (hk : k < n),
      M ⟨k, hk⟩ ⟨k, hk⟩ = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← hstep k hk, ih (by omega)]
  refine ⟨M ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
  funext i j
  show M i j = cMul K (M ⟨0, by omega⟩ ⟨0, by omega⟩) (if i = j then cOne K else cZero K)
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, cMul_one]
    exact hconst i.val i.isLt
  · simp only [hij, ite_false, cMul_zero]
    exact hdiag i j hij

def matComplexLie (K : EuclideanField) (n : Nat) : ComplexLieAlgebra K where
  carrier := CMat K n
  zero := fun _ _ => cZero K
  add := cMatAdd K n
  neg := cMatNeg K n
  smul := cMatSmul K n
  bracket := cMatComm K n
  add_assoc := cMatAdd_assoc K n
  add_comm := cMatAdd_comm K n
  zero_add := fun A => by funext i j; exact cZero_add K _
  add_neg_cancel := fun A => by funext i j; exact cAdd_neg_cancel K _
  smul_add := cMatSmul_add K n
  add_smul := fun a b A => by funext i j; exact cRight_distrib K a b _
  mul_smul := fun a b A => by funext i j; exact cMul_assoc K a b _
  one_smul := cMatOne_smul K n
  bracket_add_left := fun A B C => by
    unfold cMatComm
    rw [cMatMul_add_left, cMatMul_add_right, cMatNeg_add,
        cMatAdd_assoc, ← cMatAdd_assoc (K := K) (n := n) (cMatMul K n B C) (cMatNeg K n (cMatMul K n C A)),
        cMatAdd_comm (K := K) (n := n) (cMatMul K n B C) (cMatNeg K n (cMatMul K n C A)),
        cMatAdd_assoc (K := K) (n := n) (cMatNeg K n (cMatMul K n C A)), ← cMatAdd_assoc]
  bracket_smul_left := fun a A B => by
    unfold cMatComm
    rw [cMatMul_smul_left, cMatMul_smul_right, cMatSmul_add, cMatSmul_neg]
  bracket_self := fun A => by
    unfold cMatComm; funext i j; exact cAdd_neg_cancel K _
  bracket_antisymm := fun A B => by
    unfold cMatComm
    rw [cMatNeg_add, cMatNeg_neg, cMatAdd_comm]
  jacobi := fun A B C => by
    unfold cMatComm
    rw [cMatMul_add_right, cMatMul_neg_right, cMatMul_add_left, cMatMul_neg_left,
        cMatMul_add_right, cMatMul_neg_right, cMatMul_add_left, cMatMul_neg_left,
        cMatMul_add_right, cMatMul_neg_right, cMatMul_add_left, cMatMul_neg_left,
        cMatNeg_add, cMatNeg_add, cMatNeg_add, cMatNeg_neg, cMatNeg_neg, cMatNeg_neg,
        cMatMul_assoc, cMatMul_assoc, cMatMul_assoc, cMatMul_assoc, cMatMul_assoc, cMatMul_assoc]
    funext i j
    -- Pure abelian group cancellation of 6 pairs in ComplexOver K
    let t1 := cMatMul K n A (cMatMul K n B C) i j
    let t2 := cMatMul K n A (cMatMul K n C B) i j
    let t3 := cMatMul K n B (cMatMul K n C A) i j
    let t4 := cMatMul K n C (cMatMul K n B A) i j
    let t5 := cMatMul K n B (cMatMul K n A C) i j
    let t6 := cMatMul K n C (cMatMul K n A B) i j
    show cAdd K (cAdd K (cAdd K (cAdd K t1 (cNeg K t2)) (cAdd K (cNeg K t3) t4))
                        (cAdd K (cAdd K t3 (cNeg K t5)) (cAdd K (cNeg K t6) t2)))
                (cAdd K (cAdd K t6 (cNeg K t4)) (cAdd K (cNeg K t1) t5)) = cZero K
    have hA : ∀ x y z w : ComplexOver K,
        cAdd K (cAdd K x y) (cAdd K z w) = cAdd K (cAdd K x z) (cAdd K y w) := by
      intro x y z w
      rw [cAdd_assoc, ← cAdd_assoc K y z w, cAdd_comm K y z, cAdd_assoc K z y w, ← cAdd_assoc]
    have hcancel_mid : ∀ x y z : ComplexOver K,
        cAdd K (cAdd K x y) (cAdd K (cNeg K y) z) = cAdd K x z := by
      intro x y z
      rw [cAdd_assoc, ← cAdd_assoc K y (cNeg K y) z, cAdd_neg_cancel, cZero_add]
    have hpair1 : cAdd K (cAdd K (cAdd K t1 (cNeg K t2)) (cAdd K (cNeg K t3) t4))
                         (cAdd K (cAdd K t3 (cNeg K t5)) (cAdd K (cNeg K t6) t2)) =
                  cAdd K (cAdd K t1 t4) (cAdd K (cNeg K t5) (cNeg K t6)) := by
      rw [hA, hA t1 (cNeg K t2) t3 (cNeg K t5), hA (cNeg K t3) t4 (cNeg K t6) t2]
      rw [hA (cAdd K t1 t3) (cAdd K (cNeg K t2) (cNeg K t5))
             (cAdd K (cNeg K t3) (cNeg K t6)) (cAdd K t4 t2)]
      rw [hcancel_mid t1 t3 (cNeg K t6)]
      rw [cAdd_comm K t4 t2, hA (cNeg K t2) (cNeg K t5) t2 t4, cNeg_add_cancel, cZero_add]
      rw [cAdd_comm K (cNeg K t5) t4, hA t1 (cNeg K t6) t4 (cNeg K t5), cAdd_comm K (cNeg K t6) (cNeg K t5)]
    rw [hpair1]
    rw [hA, cAdd_comm K t6 (cNeg K t4), hcancel_mid t1 t4 t6]
    rw [cAdd_comm K (cNeg K t1) t5, hA (cNeg K t5) (cNeg K t6) t5 (cNeg K t1),
        cNeg_add_cancel, cZero_add, cAdd_comm K (cNeg K t6) (cNeg K t1)]
    rw [hA t1 t6 (cNeg K t1) (cNeg K t6), cAdd_neg_cancel, cAdd_neg_cancel, cZero_add]

def matCompactInv (K : EuclideanField) (n : Nat) : CompactInvolution K (matComplexLie K n) where
  tau := fun A => cMatNeg K n (cMatConjTranspose K n A)
  map_add := fun (A B : CMat K n) => by
    show cMatNeg K n (cMatConjTranspose K n (cMatAdd K n A B)) =
         cMatAdd K n (cMatNeg K n (cMatConjTranspose K n A)) (cMatNeg K n (cMatConjTranspose K n B))
    rw [cMatConjTranspose_add, cMatNeg_add]
  map_smul := fun z (A : CMat K n) => by
    show cMatNeg K n (cMatConjTranspose K n (cMatSmul K n z A)) =
         cMatSmul K n (cConj K z) (cMatNeg K n (cMatConjTranspose K n A))
    rw [cMatConjTranspose_smul, cMatSmul_neg]
  map_bracket := fun (A B : CMat K n) => by
    show cMatNeg K n (cMatConjTranspose K n (cMatComm K n A B)) =
         cMatComm K n (cMatNeg K n (cMatConjTranspose K n A)) (cMatNeg K n (cMatConjTranspose K n B))
    unfold cMatComm
    rw [cMatConjTranspose_add, cMatConjTranspose_neg, cMatConjTranspose_mul, cMatConjTranspose_mul,
        cMatNeg_add, cMatNeg_neg, cMatAdd_comm,
        cMatMul_neg_left, cMatMul_neg_right, cMatNeg_neg,
        cMatMul_neg_left, cMatMul_neg_right, cMatNeg_neg]
  involutive := fun A => by
    funext i j
    show cNeg K (cConj K (cNeg K (cConj K (A i j)))) = A i j
    rw [cConj_neg, cNeg_neg]
    exact cExt rfl (k_neg_neg K _)

theorem part3_explicit_principal_su_n (K : EuclideanField) (n : Nat) (hn : 2 ≤ n) :
    ∃ u₁ u₂ u₃ : CMat K n,
      IsInSu K n u₁ ∧ IsInSu K n u₂ ∧ IsInSu K n u₃ ∧
      cMatComm K n u₁ u₂ = u₃ ∧ cMatComm K n u₂ u₃ = u₁ ∧ cMatComm K n u₃ u₁ = u₂ ∧
      IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) := by
  let g := matComplexLie K n
  let σ := matCompactInv K n
  let t : Sl2Triple K g := {
    h := spinH K n
    e := spinE K n
    f := spinF K n
    br_he := spin_comm_HE K n
    br_hf := spin_comm_HF K n
    br_ef := spin_comm_EF K n
  }
  have hsym : IsTauSymmetricTriple K g σ t := by
    refine ⟨?_, ?_, ?_⟩
    · show cMatNeg K n (cMatConjTranspose K n (spinH K n)) = cMatNeg K n (spinH K n)
      rw [spinH_conjTranspose]
    · show cMatNeg K n (cMatConjTranspose K n (spinE K n)) = cMatNeg K n (spinF K n)
      rw [spinE_conjTranspose]
    · show cMatNeg K n (cMatConjTranspose K n (spinF K n)) = cMatNeg K n (spinE K n)
      rw [spinF_conjTranspose]
  rcases part2_compact_existence K g σ t hsym with
    ⟨u₁, u₂, u₃, ht1, ht2, ht3, hbr12, hbr23, hbr31, hrecH, hrecE, hrecF⟩
  change CMat K n at u₁ u₂ u₃
  have hskew : ∀ u : CMat K n, σ.tau u = u → cMatConjTranspose K n u = cMatNeg K n u := by
    intro u htu
    have h1 := congrArg (cMatNeg K n) htu
    show cMatConjTranspose K n u = cMatNeg K n u
    rw [← h1]
    exact (cMatNeg_neg K n _).symm
  have htr_u1 : cMatTrace K n u₁ = cZero K := by
    have h1 : cMatTrace K n (spinH K n) =
        cMatTrace K n (cMatSmul K n (cNeg K (cMul K (cOfReal K (two K)) (cI K))) u₁) :=
      congrArg (cMatTrace K n) hrecH
    rw [spinH_trace, cMatTrace_smul] at h1
    have h2 : cMul K (cMul K (cOfReal K (half K)) (cI K))
                (cNeg K (cMul K (cOfReal K (two K)) (cI K))) = cOne K := by
      rw [cMul_neg, cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (two K)),
          cMul_assoc K (cOfReal K (two K)), cI_mul_cI, cMul_neg, cMul_one,
          cMul_neg, cNeg_neg, ← cOfReal_mul, k_half_mul_two]; rfl
    have h3 := congrArg (cMul K (cMul K (cOfReal K (half K)) (cI K))) h1
    rw [cMul_zero, ← cMul_assoc, h2, cOne_mul] at h3
    exact h3.symm
  have htr_e : cMatTrace K n (spinE K n) =
      cMatTrace K n (cMatAdd K n u₂ (cMatNeg K n (cMatSmul K n (cI K) u₃))) :=
    congrArg (cMatTrace K n) hrecE
  have htr_f : cMatTrace K n (spinF K n) =
      cMatTrace K n (cMatAdd K n (cMatNeg K n u₂) (cMatNeg K n (cMatSmul K n (cI K) u₃))) :=
    congrArg (cMatTrace K n) hrecF
  rw [spinE_trace, cMatTrace_add, cMatTrace_neg, cMatTrace_smul] at htr_e
  rw [spinF_trace, cMatTrace_add, cMatTrace_neg, cMatTrace_neg, cMatTrace_smul] at htr_f
  have htr_u2 : cMatTrace K n u₂ = cZero K := by
    have h1 : cAdd K (cAdd K (cMatTrace K n u₂) (cNeg K (cMul K (cI K) (cMatTrace K n u₃))))
                     (cNeg K (cAdd K (cNeg K (cMatTrace K n u₂)) (cNeg K (cMul K (cI K) (cMatTrace K n u₃))))) =
              cZero K := by
      rw [← htr_e, ← htr_f, cNeg_zero, cZero_add]
    rw [cNeg_add, cNeg_neg, cNeg_neg, cAdd_assoc,
        ← cAdd_assoc K (cNeg K (cMul K (cI K) (cMatTrace K n u₃))) (cMatTrace K n u₂),
        cAdd_comm K (cNeg K (cMul K (cI K) (cMatTrace K n u₃))) (cMatTrace K n u₂),
        cAdd_assoc K (cMatTrace K n u₂), cNeg_add_cancel, cAdd_zero] at h1
    have h2 : cAdd K (cMatTrace K n u₂) (cMatTrace K n u₂) =
        cMul K (cOfReal K (two K)) (cMatTrace K n u₂) := by
      unfold two; rw [cOfReal_add, cRight_distrib]
      show cAdd K (cMatTrace K n u₂) (cMatTrace K n u₂) =
        cAdd K (cMul K (cOne K) (cMatTrace K n u₂)) (cMul K (cOne K) (cMatTrace K n u₂))
      rw [cOne_mul]
    rw [h2] at h1
    exact cOfReal_mul_eq_zero_left K (k_two_ne_zero K) h1
  have htr_u3 : cMatTrace K n u₃ = cZero K := by
    rw [htr_u2, cZero_add] at htr_e
    have h1 := congrArg (fun z => cMul K (cI K) (cNeg K z)) htr_e
    rw [cNeg_zero, cMul_zero, cNeg_neg, ← cMul_assoc, cI_mul_cI, cNeg_mul, cOne_mul] at h1
    have h2 := congrArg (cNeg K) h1
    rw [cNeg_zero, cNeg_neg] at h2
    exact h2.symm
  have hirr : IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃) := by
    intro M hM
    have hMu1 := hM u₁ (Or.inl rfl)
    have hMu2 := hM u₂ (Or.inr (Or.inl rfl))
    have hMu3 := hM u₃ (Or.inr (Or.inr rfl))
    have hMH : cMatMul K n M (spinH K n) = cMatMul K n (spinH K n) M := by
      show cMatMul K n M t.h = cMatMul K n t.h M
      rw [hrecH]
      show cMatMul K n M (cMatSmul K n _ u₁) = cMatMul K n (cMatSmul K n _ u₁) M
      rw [cMatMul_smul_right, cMatMul_smul_left, hMu1]
    have hME : cMatMul K n M (spinE K n) = cMatMul K n (spinE K n) M := by
      show cMatMul K n M t.e = cMatMul K n t.e M
      rw [hrecE]
      show cMatMul K n M (cMatAdd K n u₂ (cMatNeg K n (cMatSmul K n (cI K) u₃))) =
           cMatMul K n (cMatAdd K n u₂ (cMatNeg K n (cMatSmul K n (cI K) u₃))) M
      rw [cMatMul_add_right, cMatMul_add_left, cMatMul_neg_right, cMatMul_neg_left,
          cMatMul_smul_right, cMatMul_smul_left, hMu2, hMu3]
    exact spin_schur_irreducible K n hn M hMH hME
  exact ⟨u₁, u₂, u₃, ⟨hskew u₁ ht1, htr_u1⟩, ⟨hskew u₂ ht2, htr_u2⟩, ⟨hskew u₃ ht3, htr_u3⟩,
    hbr12, hbr23, hbr31, hirr⟩

/-! ### Section 7: Part 4 — Uniqueness up to Unitary Conjugacy in su(n) -/

theorem part4_unitary_uniqueness (K : EuclideanField) (n : Nat) (hn : 1 ≤ n)
    (u₁ u₂ u₃ v₁ v₂ v₃ : CMat K n)
    (hu₁ : IsInSu K n u₁) (hu₂ : IsInSu K n u₂) (hu₃ : IsInSu K n u₃)
    (hv₁ : IsInSu K n v₁) (hv₂ : IsInSu K n v₂) (hv₃ : IsInSu K n v₃)
    (hirr : IsSchurIrreducible K n (fun A => A = u₁ ∨ A = u₂ ∨ A = u₃))
    (hconj : ∃ G Ginv : CMat K n,
      cMatMul K n Ginv G = cMatId K n ∧ cMatMul K n G Ginv = cMatId K n ∧
      cMatMul K n G u₁ = cMatMul K n v₁ G ∧
      cMatMul K n G u₂ = cMatMul K n v₂ G ∧
      cMatMul K n G u₃ = cMatMul K n v₃ G) :
    ∃ U : CMat K n,
      IsUnitary K n U ∧
      cMatMul K n U u₁ = cMatMul K n v₁ U ∧
      cMatMul K n U u₂ = cMatMul K n v₂ U ∧
      cMatMul K n U u₃ = cMatMul K n v₃ U := by
  rcases hconj with ⟨G, Ginv, hGinvG, hGGinv, h1, h2, h3⟩
  let H : CMat K n := cMatMul K n (cMatConjTranspose K n G) G
  have hcomm_step : ∀ u v : CMat K n,
      IsInSu K n u → IsInSu K n v →
      cMatMul K n G u = cMatMul K n v G →
      cMatMul K n H u = cMatMul K n u H := by
    intro u v hu hv hGu
    have hct := congrArg (cMatConjTranspose K n) hGu
    rw [cMatConjTranspose_mul, cMatConjTranspose_mul, hu.1, hv.1,
        cMatMul_neg_left, cMatMul_neg_right] at hct
    have hct' := congrArg (cMatNeg K n) hct
    rw [cMatNeg_neg, cMatNeg_neg] at hct'
    -- hct' : u * G^* = G^* * v
    show cMatMul K n (cMatMul K n (cMatConjTranspose K n G) G) u =
         cMatMul K n u (cMatMul K n (cMatConjTranspose K n G) G)
    rw [cMatMul_assoc, hGu, ← cMatMul_assoc, ← hct', cMatMul_assoc]
  have hHcomm : ∀ A, (A = u₁ ∨ A = u₂ ∨ A = u₃) → cMatMul K n H A = cMatMul K n A H := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact hcomm_step A v₁ hu₁ hv₁ h1
    · exact hcomm_step A v₂ hu₂ hv₂ h2
    · exact hcomm_step A v₃ hu₃ hv₃ h3
  rcases hirr H hHcomm with ⟨c, hHc⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hHc00 : H i₀ i₀ = c := by
    have he := congrArg (fun M => M i₀ i₀) hHc
    show H i₀ i₀ = c
    rw [he]
    show cMul K c (if i₀ = i₀ then cOne K else cZero K) = c
    simp [cMul_one]
  have hH00_val : H i₀ i₀ =
      cOfReal K (finSum K.zero K.add (fun k => K.add (K.mul (G k i₀).re (G k i₀).re)
                                                     (K.mul (G k i₀).im (G k i₀).im))) := by
    show finSum (cZero K) (cAdd K) (fun k => cMul K (cConj K (G k i₀)) (G k i₀)) = _
    rw [finSum_map (cOfReal K) rfl (fun x y => cOfReal_add K x y)]
    exact finSum_congr (fun k => cConj_mul_self K (G k i₀))
  let s : K.carrier := finSum K.zero K.add (fun k => K.add (K.mul (G k i₀).re (G k i₀).re)
                                                           (K.mul (G k i₀).im (G k i₀).im))
  have hc_eq : c = cOfReal K s := by rw [← hHc00, hH00_val]
  have hs_nonneg_terms : ∀ k : Fin n,
      K.add (K.mul (G k i₀).re (G k i₀).re) (K.mul (G k i₀).im (G k i₀).im) = K.zero ∨
      K.lt K.zero (K.add (K.mul (G k i₀).re (G k i₀).re) (K.mul (G k i₀).im (G k i₀).im)) :=
    fun k => k_nonneg_add K (k_sq_nonneg K (G k i₀).re) (k_sq_nonneg K (G k i₀).im)
  have hs_ne_zero : s ≠ K.zero := by
    intro hs0
    have hterms0 := finSum_k_eq_zero_of_nonneg K _ hs_nonneg_terms hs0
    have hcol0 : ∀ k : Fin n, G k i₀ = cZero K := by
      intro k
      have ⟨hre2, him2⟩ := k_nonneg_add_eq_zero K
        (k_sq_nonneg K (G k i₀).re) (k_sq_nonneg K (G k i₀).im) (hterms0 k)
      exact cExt (k_sq_eq_zero K hre2) (k_sq_eq_zero K him2)
    have hprod0 : cMatMul K n Ginv G i₀ i₀ = cZero K := by
      show finSum (cZero K) (cAdd K) (fun k => cMul K (Ginv i₀ k) (G k i₀)) = cZero K
      have hcongr : finSum (cZero K) (cAdd K) (fun k => cMul K (Ginv i₀ k) (G k i₀)) =
          finSum (cZero K) (cAdd K) (fun _ : Fin n => cZero K) :=
        finSum_congr (fun k => by rw [hcol0 k, cMul_zero])
      rw [hcongr, finSum_zero (cZero_add K (cZero K))]
    rw [hGinvG] at hprod0
    have h10 : cOne K = cZero K := by
      simpa [cMatId] using hprod0
    exact K.zero_ne_one (congrArg ComplexOver.re h10).symm
  have hs_pos : K.lt K.zero s := by
    rcases finSum_k_nonneg K _ hs_nonneg_terms with h0 | hlt
    · exact absurd h0 hs_ne_zero
    · exact hlt
  let r : K.carrier := K.sqrt s hs_pos
  have hr_ne : r ≠ K.zero := k_ne_zero_of_pos K (K.sqrt_pos s hs_pos)
  let invr : K.carrier := K.inv r
  let U : CMat K n := cMatSmul K n (cOfReal K invr) G
  have hinvr_sq_s : cMul K (cMul K (cOfReal K invr) (cOfReal K invr)) (cOfReal K s) = cOne K := by
    rw [← cOfReal_mul, ← cOfReal_mul, ← K.sqrt_sq s hs_pos]
    show cOfReal K (K.mul (K.mul invr invr) (K.mul r r)) = cOne K
    have hmul : K.mul (K.mul invr invr) (K.mul r r) = K.one := by
      rw [K.mul_assoc invr invr, ← K.mul_assoc invr r r, K.inv_mul_cancel r hr_ne,
          K.one_mul, K.inv_mul_cancel r hr_ne]
    rw [hmul]; rfl
  have hU_left : cMatMul K n (cMatConjTranspose K n U) U = cMatId K n := by
    show cMatMul K n (cMatConjTranspose K n (cMatSmul K n (cOfReal K invr) G))
                     (cMatSmul K n (cOfReal K invr) G) = cMatId K n
    rw [cMatConjTranspose_smul, cConj_ofReal, cMatMul_smul_left, cMatMul_smul_right,
        cMatSmul_smul]
    show cMatSmul K n (cMul K (cOfReal K invr) (cOfReal K invr)) H = cMatId K n
    rw [hHc, hc_eq, cMatSmul_smul, hinvr_sq_s, cMatOne_smul]
  have hGGstar : cMatMul K n G (cMatConjTranspose K n G) = cMatSmul K n (cOfReal K s) (cMatId K n) := by
    have hGstar_eq : cMatConjTranspose K n G = cMatSmul K n (cOfReal K s) Ginv := by
      calc cMatConjTranspose K n G
          = cMatMul K n (cMatConjTranspose K n G) (cMatId K n) := (cMatMul_id_right K n _).symm
        _ = cMatMul K n (cMatConjTranspose K n G) (cMatMul K n G Ginv) := by rw [hGGinv]
        _ = cMatMul K n H Ginv := (cMatMul_assoc K n _ _ _).symm
        _ = cMatMul K n (cMatSmul K n (cOfReal K s) (cMatId K n)) Ginv := by rw [hHc, hc_eq]
        _ = cMatSmul K n (cOfReal K s) (cMatMul K n (cMatId K n) Ginv) := cMatMul_smul_left K n _ _ _
        _ = cMatSmul K n (cOfReal K s) Ginv := by rw [cMatMul_id_left]
    rw [hGstar_eq, cMatMul_smul_right, hGGinv]
  have hU_right : cMatMul K n U (cMatConjTranspose K n U) = cMatId K n := by
    show cMatMul K n (cMatSmul K n (cOfReal K invr) G)
                     (cMatConjTranspose K n (cMatSmul K n (cOfReal K invr) G)) = cMatId K n
    rw [cMatConjTranspose_smul, cConj_ofReal, cMatMul_smul_left, cMatMul_smul_right,
        cMatSmul_smul, hGGstar, cMatSmul_smul, hinvr_sq_s, cMatOne_smul]
  refine ⟨U, ⟨hU_left, hU_right⟩, ?_, ?_, ?_⟩
  · show cMatMul K n (cMatSmul K n (cOfReal K invr) G) u₁ =
         cMatMul K n v₁ (cMatSmul K n (cOfReal K invr) G)
    rw [cMatMul_smul_left, cMatMul_smul_right, h1]
  · show cMatMul K n (cMatSmul K n (cOfReal K invr) G) u₂ =
         cMatMul K n v₂ (cMatSmul K n (cOfReal K invr) G)
    rw [cMatMul_smul_left, cMatMul_smul_right, h2]
  · show cMatMul K n (cMatSmul K n (cOfReal K invr) G) u₃ =
         cMatMul K n v₃ (cMatSmul K n (cOfReal K invr) G)
    rw [cMatMul_smul_left, cMatMul_smul_right, h3]

/-! ### Section 8: Part 5 — Non-Uniqueness in Noncompact Real Forms -/

theorem part5a_sl2_nilpotent_orbits (K : EuclideanField) :
    (∃ G Ginv : CMat K 2,
      IsInSL2Complex K G ∧
      cMatMul K 2 Ginv G = cMatId K 2 ∧ cMatMul K 2 G Ginv = cMatId K 2 ∧
      cMatMul K 2 G (cMatOfReal K 2 (sl2E K)) =
        cMatMul K 2 (cMatNeg K 2 (cMatOfReal K 2 (sl2E K))) G) ∧
    (∀ G : RMat K 2,
      IsInSL2Real K G →
      rMatMul K 2 G (sl2E K) ≠ rMatMul K 2 (rMatNeg K 2 (sl2E K)) G) := by
  constructor
  · let G : CMat K 2 := fun i j =>
      match i.val, j.val with
      | 0, 0 => cI K
      | 1, 1 => cNeg K (cI K)
      | _, _ => cZero K
    let Ginv : CMat K 2 := fun i j =>
      match i.val, j.val with
      | 0, 0 => cNeg K (cI K)
      | 1, 1 => cI K
      | _, _ => cZero K
    refine ⟨G, Ginv, ?_, ?_, ?_, ?_⟩
    · show cAdd K (cMul K (cI K) (cNeg K (cI K))) (cNeg K (cMul K (cZero K) (cZero K))) = cOne K
      rw [cMul_neg, cI_mul_cI, cNeg_neg, cZero_mul, cNeg_zero, cAdd_zero]
    · funext i j
      show finSum (cZero K) (cAdd K) (fun k => cMul K (Ginv i k) (G k j)) = cMatId K 2 i j
      rw [finSum_two (cZero_add K)]
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cNeg K (cI K)) (cI K)) (cMul K (cZero K) (cZero K)) = cOne K
        rw [cNeg_mul, cI_mul_cI, cNeg_neg, cZero_mul, cAdd_zero]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cNeg K (cI K)) (cZero K)) (cMul K (cZero K) (cNeg K (cI K))) = cZero K
        rw [cMul_zero, cZero_mul, cZero_add]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cZero K) (cI K)) (cMul K (cI K) (cZero K)) = cZero K
        rw [cZero_mul, cMul_zero, cZero_add]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cZero K) (cZero K)) (cMul K (cI K) (cNeg K (cI K))) = cOne K
        rw [cZero_mul, cZero_add, cMul_neg, cI_mul_cI, cNeg_neg]
    · funext i j
      show finSum (cZero K) (cAdd K) (fun k => cMul K (G i k) (Ginv k j)) = cMatId K 2 i j
      rw [finSum_two (cZero_add K)]
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cI K) (cNeg K (cI K))) (cMul K (cZero K) (cZero K)) = cOne K
        rw [cMul_neg, cI_mul_cI, cNeg_neg, cZero_mul, cAdd_zero]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cI K) (cZero K)) (cMul K (cZero K) (cI K)) = cZero K
        rw [cMul_zero, cZero_mul, cZero_add]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cZero K) (cNeg K (cI K))) (cMul K (cNeg K (cI K)) (cZero K)) = cZero K
        rw [cZero_mul, cMul_zero, cZero_add]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cZero K) (cZero K)) (cMul K (cNeg K (cI K)) (cI K)) = cOne K
        rw [cZero_mul, cZero_add, cNeg_mul, cI_mul_cI, cNeg_neg]
    · funext i j
      show finSum (cZero K) (cAdd K) (fun k => cMul K (G i k) (cMatOfReal K 2 (sl2E K) k j)) =
           finSum (cZero K) (cAdd K) (fun k => cMul K (cNeg K (cMatOfReal K 2 (sl2E K) i k)) (G k j))
      rw [finSum_two (cZero_add K), finSum_two (cZero_add K)]
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cI K) (cZero K)) (cMul K (cZero K) (cZero K)) =
             cAdd K (cMul K (cNeg K (cZero K)) (cI K)) (cMul K (cNeg K (cOne K)) (cZero K))
        rw [cMul_zero, cZero_mul, cNeg_zero, cZero_mul, cMul_zero]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cI K) (cOne K)) (cMul K (cZero K) (cZero K)) =
             cAdd K (cMul K (cNeg K (cZero K)) (cZero K)) (cMul K (cNeg K (cOne K)) (cNeg K (cI K)))
        rw [cMul_one, cZero_mul, cAdd_zero, cMul_zero, cZero_add, cNeg_mul, cOne_mul, cNeg_neg]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        show cAdd K (cMul K (cZero K) (cZero K)) (cMul K (cNeg K (cI K)) (cZero K)) =
             cAdd K (cMul K (cNeg K (cZero K)) (cI K)) (cMul K (cNeg K (cZero K)) (cZero K))
        rw [cZero_mul, cMul_zero, cNeg_zero, cZero_mul, cMul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        show cAdd K (cMul K (cZero K) (cOne K)) (cMul K (cNeg K (cI K)) (cZero K)) =
             cAdd K (cMul K (cNeg K (cZero K)) (cZero K)) (cMul K (cNeg K (cZero K)) (cNeg K (cI K)))
        rw [cZero_mul, cMul_zero, cNeg_zero, cZero_mul, cZero_mul]
  · intro G hdet hconj
    have h00 := congrArg (fun M => M 0 0) hconj
    have h01 := congrArg (fun M => M 0 1) hconj
    have h00' : K.zero = K.neg (G 1 0) := by
      change finSum K.zero K.add (fun k => K.mul (G 0 k) (sl2E K k 0)) =
             finSum K.zero K.add (fun k => K.mul (K.neg (sl2E K 0 k)) (G k 0)) at h00
      rw [finSum_two K.zero_add, finSum_two K.zero_add] at h00
      change K.add (K.mul (G 0 0) K.zero) (K.mul (G 0 1) K.zero) =
             K.add (K.mul (K.neg K.zero) (G 0 0)) (K.mul (K.neg K.one) (G 1 0)) at h00
      rw [k_mul_zero, k_mul_zero, K.zero_add, k_neg_zero, k_zero_mul, K.zero_add,
          k_neg_mul, K.one_mul] at h00
      exact h00
    have h10 : G 1 0 = K.zero := by
      have h1 := congrArg K.neg h00'
      rw [k_neg_zero, k_neg_neg] at h1
      exact h1.symm
    have h01' : G 0 0 = K.neg (G 1 1) := by
      change finSum K.zero K.add (fun k => K.mul (G 0 k) (sl2E K k 1)) =
             finSum K.zero K.add (fun k => K.mul (K.neg (sl2E K 0 k)) (G k 1)) at h01
      rw [finSum_two K.zero_add, finSum_two K.zero_add] at h01
      change K.add (K.mul (G 0 0) K.one) (K.mul (G 0 1) K.zero) =
             K.add (K.mul (K.neg K.zero) (G 0 1)) (K.mul (K.neg K.one) (G 1 1)) at h01
      rw [k_mul_one, k_mul_zero, k_add_zero, k_neg_zero, k_zero_mul, K.zero_add,
          k_neg_mul, K.one_mul] at h01
      exact h01
    have h11 : G 1 1 = K.neg (G 0 0) := by
      have h1 := congrArg K.neg h01'
      rw [k_neg_neg] at h1
      exact h1.symm
    unfold IsInSL2Real at hdet
    rw [h10, h11, k_mul_zero, k_sub_zero, k_mul_neg] at hdet
    have hsq_neg : K.mul (G 0 0) (G 0 0) = K.neg K.one := by
      have h1 := congrArg K.neg hdet
      rw [k_neg_neg] at h1
      exact h1
    rcases k_sq_nonneg K (G 0 0) with h0 | hpos
    · rw [h0] at hsq_neg
      have h1 := congrArg K.neg hsq_neg
      rw [k_neg_zero, k_neg_neg] at h1
      exact K.zero_ne_one h1
    · rw [hsq_neg] at hpos
      have hlt := k_lt_zero_one K
      have hneg := k_pos_add_pos K hlt hpos
      rw [K.add_neg_cancel] at hneg
      exact K.lt_irrefl K.zero hneg

def so3X1 (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 1, 2 => K.neg K.one
  | 2, 1 => K.one
  | _, _ => K.zero

def so3X2 (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 2 => K.one
  | 2, 0 => K.neg K.one
  | _, _ => K.zero

def so3X3 (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => K.neg K.one
  | 1, 0 => K.one
  | _, _ => K.zero

def sl3H (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => two K
  | 2, 2 => K.neg (two K)
  | _, _ => K.zero

def sl3E (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => K.one
  | 1, 2 => K.one
  | _, _ => K.zero

def sl3F (K : EuclideanField) : RMat K 3 := fun i j =>
  match i.val, j.val with
  | 1, 0 => two K
  | 2, 1 => two K
  | _, _ => K.zero

def conjP (K : EuclideanField) : CMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => cOne K
  | 0, 2 => cNeg K (cOfReal K (half K))
  | 1, 0 => cNeg K (cI K)
  | 1, 2 => cNeg K (cMul K (cOfReal K (half K)) (cI K))
  | 2, 1 => cOne K
  | _, _ => cZero K

def conjPinv (K : EuclideanField) : CMat K 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => cOfReal K (half K)
  | 0, 1 => cMul K (cOfReal K (half K)) (cI K)
  | 1, 2 => cOne K
  | 2, 0 => cNeg K (cOne K)
  | 2, 1 => cI K
  | _, _ => cZero K

theorem k_neg_half_add_half (K : EuclideanField) :
    K.add (K.neg (half K)) (half K) = K.zero :=
  k_neg_add_cancel K (half K)

theorem c_half_mul_neg_half_plus_halfI_mul_neg_halfI (K : EuclideanField) :
    cAdd K (cMul K (cOfReal K (half K)) (cNeg K (cOfReal K (half K))))
           (cMul K (cMul K (cOfReal K (half K)) (cI K))
                   (cNeg K (cMul K (cOfReal K (half K)) (cI K)))) = cZero K := by
  have h1 : cMul K (cMul K (cOfReal K (half K)) (cI K))
                   (cNeg K (cMul K (cOfReal K (half K)) (cI K))) =
            cMul K (cOfReal K (half K)) (cOfReal K (half K)) := by
    rw [cMul_neg, cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
        cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one,
        cMul_neg, cNeg_neg]
  rw [h1, cMul_neg, cNeg_add_cancel]

theorem c_half_plus_halfI_negI (K : EuclideanField) :
    cAdd K (cMul K (cOfReal K (half K)) (cOne K))
           (cMul K (cMul K (cOfReal K (half K)) (cI K)) (cNeg K (cI K))) = cOne K := by
  rw [cMul_one, cMul_neg, cMul_assoc, cI_mul_cI, cMul_neg, cMul_one, cNeg_neg,
      ← cOfReal_add, k_half_add_half]; rfl

theorem c_negOne_negHalf_plus_I_negHalfI (K : EuclideanField) :
    cAdd K (cMul K (cNeg K (cOne K)) (cNeg K (cOfReal K (half K))))
           (cMul K (cI K) (cNeg K (cMul K (cOfReal K (half K)) (cI K)))) = cOne K := by
  rw [cNeg_mul, cMul_neg, cNeg_neg, cOne_mul, cMul_neg,
      ← cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), cMul_assoc,
      cI_mul_cI, cMul_neg, cMul_one, cNeg_neg, ← cOfReal_add, k_half_add_half]; rfl

theorem c_negI_mul_I (K : EuclideanField) : cMul K (cNeg K (cI K)) (cI K) = cOne K := by
  rw [cNeg_mul, cI_mul_cI, cNeg_neg]

theorem c_I_mul_negI (K : EuclideanField) : cMul K (cI K) (cNeg K (cI K)) = cOne K := by
  rw [cMul_neg, cI_mul_cI, cNeg_neg]

theorem c_two_mul_half_c (K : EuclideanField) :
    cMul K (cOfReal K (two K)) (cOfReal K (half K)) = cOne K := by
  rw [← cOfReal_mul, k_two_mul_half]; rfl

theorem c_half_mul_two_c (K : EuclideanField) :
    cMul K (cOfReal K (half K)) (cOfReal K (two K)) = cOne K := by
  rw [← cOfReal_mul, k_half_mul_two]; rfl

theorem c_twoI_mul_negI (K : EuclideanField) :
    cMul K (cMul K (cOfReal K (two K)) (cI K)) (cNeg K (cI K)) = cOfReal K (two K) := by
  rw [cMul_assoc, c_I_mul_negI, cMul_one]

theorem c_twoI_mul_I (K : EuclideanField) :
    cMul K (cMul K (cOfReal K (two K)) (cI K)) (cI K) = cNeg K (cOfReal K (two K)) := by
  rw [cMul_assoc, cI_mul_cI, cMul_neg, cMul_one]

theorem c_twoI_mul_negHalfI (K : EuclideanField) :
    cMul K (cMul K (cOfReal K (two K)) (cI K)) (cNeg K (cMul K (cOfReal K (half K)) (cI K))) = cOne K := by
  rw [cMul_neg, cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
      cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one,
      cMul_neg, cNeg_neg, c_two_mul_half_c]

theorem c_twoI_mul_negHalf (K : EuclideanField) :
    cMul K (cMul K (cOfReal K (two K)) (cI K)) (cNeg K (cOfReal K (half K))) = cNeg K (cI K) := by
  rw [cMul_neg, cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), ← cMul_assoc,
      c_two_mul_half_c, cOne_mul]

theorem rMat3_simp {K : EuclideanField} (A B : RMat K 3) (i j : Fin 3) :
    rMatMul K 3 A B i j = K.add (K.add (K.mul (A i 0) (B 0 j)) (K.mul (A i 1) (B 1 j)))
                                (K.mul (A i 2) (B 2 j)) :=
  finSum_three K.zero_add _

theorem cMat3_simp {K : EuclideanField} (A B : CMat K 3) (i j : Fin 3) :
    cMatMul K 3 A B i j = cAdd K (cAdd K (cMul K (A i 0) (B 0 j)) (cMul K (A i 1) (B 1 j)))
                                 (cMul K (A i 2) (B 2 j)) :=
  finSum_three (cZero_add K) _

section Part5bSimp

@[local simp] theorem ls_k_add_zero (K : EuclideanField) (a : K.carrier) : K.add a K.zero = a := k_add_zero K a
@[local simp] theorem ls_k_neg_zero (K : EuclideanField) : K.neg K.zero = K.zero := k_neg_zero K
@[local simp] theorem ls_k_neg_neg (K : EuclideanField) (a : K.carrier) : K.neg (K.neg a) = a := k_neg_neg K a
@[local simp] theorem ls_k_mul_one (K : EuclideanField) (a : K.carrier) : K.mul a K.one = a := k_mul_one K a
@[local simp] theorem ls_k_mul_zero (K : EuclideanField) (a : K.carrier) : K.mul a K.zero = K.zero := k_mul_zero K a
@[local simp] theorem ls_k_zero_mul (K : EuclideanField) (a : K.carrier) : K.mul K.zero a = K.zero := k_zero_mul K a
@[local simp] theorem ls_k_mul_neg (K : EuclideanField) (a b : K.carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := k_mul_neg K a b
@[local simp] theorem ls_k_neg_mul (K : EuclideanField) (a b : K.carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := k_neg_mul K a b
@[local simp] theorem ls_k_neg_mul_neg (K : EuclideanField) (a b : K.carrier) : K.mul (K.neg a) (K.neg b) = K.mul a b := k_neg_mul_neg K a b
@[local simp] theorem ls_cZero_add (K : EuclideanField) (a : ComplexOver K) : cAdd K (cZero K) a = a := cZero_add K a
@[local simp] theorem ls_cAdd_zero (K : EuclideanField) (a : ComplexOver K) : cAdd K a (cZero K) = a := cAdd_zero K a
@[local simp] theorem ls_cNeg_zero (K : EuclideanField) : cNeg K (cZero K) = cZero K := cNeg_zero K
@[local simp] theorem ls_cNeg_neg (K : EuclideanField) (a : ComplexOver K) : cNeg K (cNeg K a) = a := cNeg_neg K a
@[local simp] theorem ls_cOne_mul (K : EuclideanField) (a : ComplexOver K) : cMul K (cOne K) a = a := cOne_mul K a
@[local simp] theorem ls_cMul_one (K : EuclideanField) (a : ComplexOver K) : cMul K a (cOne K) = a := cMul_one K a
@[local simp] theorem ls_cZero_mul (K : EuclideanField) (a : ComplexOver K) : cMul K (cZero K) a = cZero K := cZero_mul K a
@[local simp] theorem ls_cMul_zero (K : EuclideanField) (a : ComplexOver K) : cMul K a (cZero K) = cZero K := cMul_zero K a
@[local simp] theorem ls_cMul_neg (K : EuclideanField) (a b : ComplexOver K) : cMul K a (cNeg K b) = cNeg K (cMul K a b) := cMul_neg K a b
@[local simp] theorem ls_cNeg_mul (K : EuclideanField) (a b : ComplexOver K) : cMul K (cNeg K a) b = cNeg K (cMul K a b) := cNeg_mul K a b
@[local simp] theorem ls_cOfReal_zero (K : EuclideanField) : cOfReal K K.zero = cZero K := rfl
@[local simp] theorem ls_cOfReal_one (K : EuclideanField) : cOfReal K K.one = cOne K := rfl
@[local simp] theorem ls_cOfReal_neg (K : EuclideanField) (a : K.carrier) : cOfReal K (K.neg a) = cNeg K (cOfReal K a) := cOfReal_neg K a
@[local simp] theorem ls_cMatAdd (K : EuclideanField) (n : Nat) (A B : CMat K n) (i j : Fin n) : cMatAdd K n A B i j = cAdd K (A i j) (B i j) := rfl
@[local simp] theorem ls_cMatNeg (K : EuclideanField) (n : Nat) (A : CMat K n) (i j : Fin n) : cMatNeg K n A i j = cNeg K (A i j) := rfl
@[local simp] theorem ls_cMatSmul (K : EuclideanField) (n : Nat) (z : ComplexOver K) (A : CMat K n) (i j : Fin n) : cMatSmul K n z A i j = cMul K z (A i j) := rfl
@[local simp] theorem ls_cMatOfReal (K : EuclideanField) (n : Nat) (A : RMat K n) (i j : Fin n) : cMatOfReal K n A i j = cOfReal K (A i j) := rfl
@[local simp] theorem ls_cMatId (K : EuclideanField) (n : Nat) (i j : Fin n) : cMatId K n i j = if i = j then cOne K else cZero K := rfl
@[local simp] theorem ls_so3X1 (K : EuclideanField) (i j : Fin 3) : so3X1 K i j = match i.val, j.val with | 1, 2 => K.neg K.one | 2, 1 => K.one | _, _ => K.zero := rfl
@[local simp] theorem ls_so3X2 (K : EuclideanField) (i j : Fin 3) : so3X2 K i j = match i.val, j.val with | 0, 2 => K.one | 2, 0 => K.neg K.one | _, _ => K.zero := rfl
@[local simp] theorem ls_so3X3 (K : EuclideanField) (i j : Fin 3) : so3X3 K i j = match i.val, j.val with | 0, 1 => K.neg K.one | 1, 0 => K.one | _, _ => K.zero := rfl
@[local simp] theorem ls_sl3H (K : EuclideanField) (i j : Fin 3) : sl3H K i j = match i.val, j.val with | 0, 0 => two K | 2, 2 => K.neg (two K) | _, _ => K.zero := rfl
@[local simp] theorem ls_sl3E (K : EuclideanField) (i j : Fin 3) : sl3E K i j = match i.val, j.val with | 0, 1 => K.one | 1, 2 => K.one | _, _ => K.zero := rfl
@[local simp] theorem ls_sl3F (K : EuclideanField) (i j : Fin 3) : sl3F K i j = match i.val, j.val with | 1, 0 => two K | 2, 1 => two K | _, _ => K.zero := rfl
@[local simp] theorem ls_conjP (K : EuclideanField) (i j : Fin 3) : conjP K i j = match i.val, j.val with | 0, 0 => cOne K | 0, 2 => cNeg K (cOfReal K (half K)) | 1, 0 => cNeg K (cI K) | 1, 2 => cNeg K (cMul K (cOfReal K (half K)) (cI K)) | 2, 1 => cOne K | _, _ => cZero K := rfl
@[local simp] theorem ls_conjPinv (K : EuclideanField) (i j : Fin 3) : conjPinv K i j = match i.val, j.val with | 0, 0 => cOfReal K (half K) | 0, 1 => cMul K (cOfReal K (half K)) (cI K) | 1, 2 => cOne K | 2, 0 => cNeg K (cOne K) | 2, 1 => cI K | _, _ => cZero K := rfl

theorem part5b_sl3_two_principal_tdss (K : EuclideanField) :
    ∃ (X₁ X₂ X₃ H E F : RMat K 3) (P Pinv : CMat K 3),
      rMatTrace K 3 X₁ = K.zero ∧ rMatTrace K 3 X₂ = K.zero ∧ rMatTrace K 3 X₃ = K.zero ∧
      rMatComm K 3 X₁ X₂ = X₃ ∧ rMatComm K 3 X₂ X₃ = X₁ ∧ rMatComm K 3 X₃ X₁ = X₂ ∧
      rMatTrace K 3 H = K.zero ∧ rMatTrace K 3 E = K.zero ∧ rMatTrace K 3 F = K.zero ∧
      rMatComm K 3 H E = rMatSmul K 3 (two K) E ∧
      rMatComm K 3 H F = rMatSmul K 3 (K.neg (two K)) F ∧
      rMatComm K 3 E F = H ∧
      E ≠ rMatZero K 3 ∧
      cMatMul K 3 Pinv P = cMatId K 3 ∧ cMatMul K 3 P Pinv = cMatId K 3 ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatSmul K 3 (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (cMatOfReal K 3 X₃)) P) =
        cMatOfReal K 3 H ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatAdd K 3 (cMatOfReal K 3 X₂) (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
        cMatOfReal K 3 E ∧
      cMatMul K 3 Pinv
        (cMatMul K 3
          (cMatAdd K 3 (cMatNeg K 3 (cMatOfReal K 3 X₂))
            (cMatSmul K 3 (cI K) (cMatOfReal K 3 X₁))) P) =
        cMatOfReal K 3 F := by
  refine ⟨so3X1 K, so3X2 K, so3X3 K, sl3H K, sl3E K, sl3F K, conjP K, conjPinv K, ?_⟩
  have htrX1 : rMatTrace K 3 (so3X1 K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.zero_add]
  have htrX2 : rMatTrace K 3 (so3X2 K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.zero_add]
  have htrX3 : rMatTrace K 3 (so3X3 K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.zero_add]
  have htrH : rMatTrace K 3 (sl3H K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.add_neg_cancel]
  have htrE : rMatTrace K 3 (sl3E K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.zero_add]
  have htrF : rMatTrace K 3 (sl3F K) = K.zero := by
    show finSum K.zero K.add _ = K.zero
    rw [finSum_three K.zero_add]; simp [K.zero_add]
  have hX12 : rMatComm K 3 (so3X1 K) (so3X2 K) = so3X3 K := by
    funext i j
    show K.add (rMatMul K 3 (so3X1 K) (so3X2 K) i j) (K.neg (rMatMul K 3 (so3X2 K) (so3X1 K) i j)) = so3X3 K i j
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add, K.one_mul]
  have hX23 : rMatComm K 3 (so3X2 K) (so3X3 K) = so3X1 K := by
    funext i j
    show K.add (rMatMul K 3 (so3X2 K) (so3X3 K) i j) (K.neg (rMatMul K 3 (so3X3 K) (so3X2 K) i j)) = so3X1 K i j
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add, K.one_mul]
  have hX31 : rMatComm K 3 (so3X3 K) (so3X1 K) = so3X2 K := by
    funext i j
    show K.add (rMatMul K 3 (so3X3 K) (so3X1 K) i j) (K.neg (rMatMul K 3 (so3X1 K) (so3X3 K) i j)) = so3X2 K i j
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add, K.one_mul]
  have hHE : rMatComm K 3 (sl3H K) (sl3E K) = rMatSmul K 3 (two K) (sl3E K) := by
    funext i j
    show K.add (rMatMul K 3 (sl3H K) (sl3E K) i j) (K.neg (rMatMul K 3 (sl3E K) (sl3H K) i j)) =
         K.mul (two K) (sl3E K i j)
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add, K.one_mul]
  have hHF : rMatComm K 3 (sl3H K) (sl3F K) = rMatSmul K 3 (K.neg (two K)) (sl3F K) := by
    funext i j
    show K.add (rMatMul K 3 (sl3H K) (sl3F K) i j) (K.neg (rMatMul K 3 (sl3F K) (sl3H K) i j)) =
         K.mul (K.neg (two K)) (sl3F K i j)
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add]
  have hEF : rMatComm K 3 (sl3E K) (sl3F K) = sl3H K := by
    funext i j
    show K.add (rMatMul K 3 (sl3E K) (sl3F K) i j) (K.neg (rMatMul K 3 (sl3F K) (sl3E K) i j)) =
         sl3H K i j
    rw [rMat3_simp, rMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [K.zero_add, K.one_mul, K.add_neg_cancel]
  have hEne : sl3E K ≠ rMatZero K 3 := by
    intro h0
    have h01 := congrArg (fun M => M 0 1) h0
    exact K.zero_ne_one h01.symm
  have hPinvP : cMatMul K 3 (conjPinv K) (conjP K) = cMatId K 3 := by
    funext i j
    rw [cMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp; rw [cMul_assoc, cI_mul_cI, cMul_neg, cMul_one, cNeg_neg, ← cOfReal_add, k_half_add_half]; rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
      simp
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp; rw [cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
                cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one, cMul_neg, cNeg_neg, cNeg_add_cancel]
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp; rw [cI_mul_cI, cNeg_neg, cNeg_add_cancel]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp; rw [← cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), cMul_assoc,
                cI_mul_cI, cMul_neg, cMul_one, cNeg_neg, ← cOfReal_add, k_half_add_half]; rfl
  have hPPinv : cMatMul K 3 (conjP K) (conjPinv K) = cMatId K 3 := by
    funext i j
    rw [cMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp; rw [← cOfReal_add, k_half_add_half]; rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp; exact cAdd_neg_cancel K _
    | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp; rw [cMul_comm K (cI K) (cOfReal K (half K)), cNeg_add_cancel]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp; rw [cMul_comm K (cI K) (cMul K (cOfReal K (half K)) (cI K)),
                cMul_assoc, cI_mul_cI, cMul_neg, cMul_one, cNeg_neg,
                ← cOfReal_add, k_half_add_half]; rfl
  have hconj_from_intertwine : ∀ A B : CMat K 3,
      cMatMul K 3 A (conjP K) = cMatMul K 3 (conjP K) B →
      cMatMul K 3 (conjPinv K) (cMatMul K 3 A (conjP K)) = B := by
    intro A B hAB
    rw [hAB, ← cMatMul_assoc, hPinvP, cMatMul_id_left]
  have hconjH : cMatMul K 3 (conjPinv K)
      (cMatMul K 3
        (cMatSmul K 3 (cNeg K (cMul K (cOfReal K (two K)) (cI K))) (cMatOfReal K 3 (so3X3 K)))
        (conjP K)) = cMatOfReal K 3 (sl3H K) := by
    apply hconj_from_intertwine
    funext i j
    rw [cMat3_simp, cMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp; rw [cMul_assoc, cI_mul_cI, cMul_neg, cMul_one, cNeg_neg]
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp
      have hl : cNeg K (cMul K (cMul K (cOfReal K (two K)) (cI K)) (cMul K (cOfReal K (half K)) (cI K))) = cOne K := by
        rw [cMul_assoc, ← cMul_assoc K (cI K), cMul_comm K (cI K) (cOfReal K (half K)),
            cMul_assoc K (cOfReal K (half K)), cI_mul_cI, cMul_neg, cMul_one, cMul_neg, cNeg_neg, c_two_mul_half_c]
      exact hl.trans (c_half_mul_two_c K).symm
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp; rw [cMul_comm K (cOfReal K (two K)) (cI K)]
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp
      have hl : cMul K (cMul K (cOfReal K (two K)) (cI K)) (cOfReal K (half K)) = cI K := by
        rw [cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), ← cMul_assoc, c_two_mul_half_c, cOne_mul]
      have hr : cMul K (cMul K (cOfReal K (half K)) (cI K)) (cOfReal K (two K)) = cI K := by
        rw [cMul_assoc, cMul_comm K (cI K) (cOfReal K (two K)), ← cMul_assoc, c_half_mul_two_c, cOne_mul]
      exact hl.trans hr.symm
  have hconjE : cMatMul K 3 (conjPinv K)
      (cMatMul K 3
        (cMatAdd K 3 (cMatOfReal K 3 (so3X2 K)) (cMatSmul K 3 (cI K) (cMatOfReal K 3 (so3X1 K))))
        (conjP K)) = cMatOfReal K 3 (sl3E K) := by
    apply hconj_from_intertwine
    funext i j
    rw [cMat3_simp, cMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp; rw [cI_mul_cI, cNeg_neg, cNeg_add_cancel]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp; rw [← cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), cMul_assoc,
                cI_mul_cI, cMul_neg, cMul_one, cNeg_neg, ← cOfReal_add, k_half_add_half]; rfl
  have hconjF : cMatMul K 3 (conjPinv K)
      (cMatMul K 3
        (cMatAdd K 3 (cMatNeg K 3 (cMatOfReal K 3 (so3X2 K)))
          (cMatSmul K 3 (cI K) (cMatOfReal K 3 (so3X1 K))))
        (conjP K)) = cMatOfReal K 3 (sl3F K) := by
    apply hconj_from_intertwine
    funext i j
    rw [cMat3_simp, cMat3_simp]
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp; rw [c_half_mul_two_c]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp; rw [cMul_assoc, cMul_comm K (cI K) (cOfReal K (two K)), ← cMul_assoc, c_half_mul_two_c, cOne_mul]
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp; rw [cI_mul_cI, cNeg_neg]; unfold two; rw [cOfReal_add]; rfl
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp; rw [← cMul_assoc, cMul_comm K (cI K) (cOfReal K (half K)), cMul_assoc,
                cI_mul_cI, cMul_neg, cMul_one, cNeg_neg, cNeg_add_cancel]
  exact ⟨htrX1, htrX2, htrX3, hX12, hX23, hX31, htrH, htrE, htrF, hHE, hHF, hEF, hEne,
    hPinvP, hPPinv, hconjH, hconjE, hconjF⟩

end Part5bSimp

end OMA.P_mo_431471

theorem OMA.solution : type_of% @OMA.S_mo_431471.main :=
  ⟨OMA.P_mo_431471.part1_compact_obstruction,
   OMA.P_mo_431471.part2_compact_existence,
   OMA.P_mo_431471.part3_explicit_principal_su_n,
   OMA.P_mo_431471.part4_unitary_uniqueness,
   OMA.P_mo_431471.part5a_sl2_nilpotent_orbits,
   OMA.P_mo_431471.part5b_sl3_two_principal_tdss⟩
