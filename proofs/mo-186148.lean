import OMAStatements.S_mo_186148

namespace OMA.P_mo_186148

open OMA.S_mo_186148

/-! ### 1. RingHalf, `intToR`, `rSum`, and `Fin (m * n)` Algebra -/

private theorem r_add_zero (R : RingHalf) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_right_neg (R : RingHalf) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_cancel_left (R : RingHalf) {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_zero (R : RingHalf) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [r_add_zero] at h
  exact h

private theorem r_neg_neg (R : RingHalf) (a : R.carrier) : R.neg (R.neg a) = a := by
  have h : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [r_add_right_neg, R.add_left_neg]
  exact r_cancel_left R h

private theorem r_neg_add (R : RingHalf) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.neg (R.add a b)) =
      R.add (R.add a b) (R.add (R.neg a) (R.neg b)) := by
    rw [r_add_right_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
        R.add_comm b (R.neg a), R.add_assoc (R.neg a) b (R.neg b),
        r_add_right_neg, r_add_zero, r_add_right_neg]
  exact r_cancel_left R h

private theorem r_mul_zero (R : RingHalf) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h0 := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h0
  have h1 : R.add (R.mul a R.zero) R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [r_add_zero]; exact h0
  exact (r_cancel_left R h1).symm

private theorem r_zero_mul (R : RingHalf) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_one (R : RingHalf) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (R : RingHalf) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_neg (R : RingHalf) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← R.left_distrib, r_add_right_neg, r_mul_zero, r_add_right_neg]
  exact r_cancel_left R h

private theorem r_neg_mul (R : RingHalf) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (R : RingHalf) (a b : R.carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_mul_two_half (R : RingHalf) (a : R.carrier) :
    R.mul (R.add a a) R.half = a := by
  rw [r_right_distrib, ← R.left_distrib, R.half_add_half, r_mul_one]

private theorem r_four_quarter (R : RingHalf) :
    R.mul (R.add (R.add (R.add R.one R.one) R.one) R.one) (R.mul R.half R.half) = R.one := by
  have h2 : R.mul (R.add R.one R.one) R.half = R.one := r_mul_two_half R R.one
  have h4 : R.add (R.add (R.add R.one R.one) R.one) R.one =
      R.mul (R.add R.one R.one) (R.add R.one R.one) := by
    rw [R.left_distrib, r_mul_one, R.add_assoc]
  rw [h4, R.mul_assoc, ← R.mul_assoc (R.add R.one R.one) R.half R.half, h2, R.one_mul, h2]

private def natToR (R : RingHalf) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (natToR R n) R.one

private def intToR (R : RingHalf) : Int → R.carrier
  | Int.ofNat n => natToR R n
  | Int.negSucc n => R.neg (natToR R (n + 1))

private theorem natToR_add (R : RingHalf) (a b : Nat) :
    natToR R (a + b) = R.add (natToR R a) (natToR R b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (r_add_zero R _).symm
  | succ b ih =>
    change natToR R ((a + b) + 1) = R.add (natToR R a) (R.add (natToR R b) R.one)
    change R.add (natToR R (a + b)) R.one = R.add (natToR R a) (R.add (natToR R b) R.one)
    rw [ih, R.add_assoc]

private theorem natToR_mul (R : RingHalf) (a b : Nat) :
    natToR R (a * b) = R.mul (natToR R a) (natToR R b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; exact (r_mul_zero R _).symm
  | succ b ih =>
    rw [Nat.mul_succ, natToR_add, ih]
    change R.add (R.mul (natToR R a) (natToR R b)) (natToR R a) =
      R.mul (natToR R a) (R.add (natToR R b) R.one)
    rw [R.left_distrib, r_mul_one]

private theorem intToR_neg (R : RingHalf) (x : Int) :
    intToR R (-x) = R.neg (intToR R x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact (r_neg_zero R).symm
    | succ n => rfl
  | negSucc n =>
    change natToR R (n + 1) = R.neg (R.neg (natToR R (n + 1)))
    exact (r_neg_neg R _).symm

private theorem intToR_zero (R : RingHalf) : intToR R 0 = R.zero := rfl

private theorem intToR_one (R : RingHalf) : intToR R 1 = R.one := R.zero_add R.one

private theorem intToR_neg_one (R : RingHalf) : intToR R (-1) = R.neg R.one := by
  rw [intToR_neg, intToR_one]

private theorem intToR_sub_nat (R : RingHalf) (a b : Nat) :
    intToR R ((a : Int) - (b : Int)) = R.add (natToR R a) (R.neg (natToR R b)) := by
  cases Decidable.em (b ≤ a) with
  | inl h =>
    have hEq : (a : Int) - (b : Int) = Int.ofNat (a - b) := by change (a : Int) - (b : Int) = ((a - b : Nat) : Int); omega
    rw [hEq]
    change natToR R (a - b) = R.add (natToR R a) (R.neg (natToR R b))
    have ha : a - b + b = a := Nat.sub_add_cancel h
    have h1 := congrArg (natToR R) ha
    rw [natToR_add] at h1
    have h2 := congrArg (fun t => R.add t (R.neg (natToR R b))) h1
    rw [R.add_assoc, r_add_right_neg, r_add_zero] at h2
    exact h2
  | inr h =>
    have hlt : a < b := by omega
    have hEq : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [hEq]
    change R.neg (natToR R (b - a - 1 + 1)) = R.add (natToR R a) (R.neg (natToR R b))
    have hb : b - a - 1 + 1 + a = b := by omega
    have h1 := congrArg (natToR R) hb
    rw [natToR_add] at h1
    have h2 : R.add (natToR R b) (R.neg (natToR R (b - a - 1 + 1))) =
        R.add (natToR R b) (R.add (natToR R a) (R.neg (natToR R b))) := by
      rw [R.add_comm (natToR R a) (R.neg (natToR R b)), ← R.add_assoc, r_add_right_neg,
          R.zero_add, ← h1, R.add_comm (natToR R (b - a - 1 + 1)) (natToR R a),
          R.add_assoc, r_add_right_neg, r_add_zero]
    exact r_cancel_left R h2

private theorem intToR_add (R : RingHalf) (x y : Int) :
    intToR R (x + y) = R.add (intToR R x) (intToR R y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change natToR R (a + b) = R.add (natToR R a) (natToR R b)
      exact natToR_add R a b
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by change (a : Int) + -((b + 1 : Nat) : Int) = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [h, intToR_sub_nat]
      rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by change -((a + 1 : Nat) : Int) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [h, intToR_sub_nat, R.add_comm]
      rfl
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [h]
      change R.neg (natToR R (a + b + 1 + 1)) = R.add (R.neg (natToR R (a + 1))) (R.neg (natToR R (b + 1)))
      have he : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [he, natToR_add, r_neg_add]

private theorem intToR_mul (R : RingHalf) (x y : Int) :
    intToR R (x * y) = R.mul (intToR R x) (intToR R y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change natToR R (a * b) = R.mul (natToR R a) (natToR R b)
      exact natToR_mul R a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -(Int.ofNat (a * (b + 1))) := by
        change (a : Int) * -((b + 1 : Nat) : Int) = -(((a * (b + 1) : Nat) : Int))
        rw [Int.mul_neg, Int.natCast_mul]
      rw [h, intToR_neg]
      change R.neg (natToR R (a * (b + 1))) = R.mul (natToR R a) (R.neg (natToR R (b + 1)))
      rw [natToR_mul, r_mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(Int.ofNat ((a + 1) * b)) := by
        change -((a + 1 : Nat) : Int) * (b : Int) = -((((a + 1) * b : Nat) : Int))
        rw [Int.neg_mul, Int.natCast_mul]
      rw [h, intToR_neg]
      change R.neg (natToR R ((a + 1) * b)) = R.mul (R.neg (natToR R (a + 1))) (natToR R b)
      rw [natToR_mul, r_neg_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change -((a + 1 : Nat) : Int) * -((b + 1 : Nat) : Int) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [h]
      change natToR R ((a + 1) * (b + 1)) = R.mul (R.neg (natToR R (a + 1))) (R.neg (natToR R (b + 1)))
      rw [natToR_mul, r_neg_mul_neg]

private def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem intToR_sum (R : RingHalf) :
    ∀ {n : Nat} (f : Fin n → Int), intToR R (intSum f) = rSum R (fun i => intToR R (f i))
  | 0, _ => rfl
  | n + 1, f => by
    change intToR R (intSum (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) =
      R.add (rSum R (fun i => intToR R (f i.castSucc))) (intToR R (f ⟨n, Nat.lt_succ_self n⟩))
    rw [intToR_add, intToR_sum R (fun i => f i.castSucc)]

private theorem koszul_sq (R : RingHalf) (p q : Bool) :
    R.mul (koszulSign R p q) (koszulSign R p q) = R.one := by
  cases p <;> cases q <;> simp [koszulSign, R.one_mul, r_neg_mul_neg]

private theorem koszul_xor_left (R : RingHalf) (p1 p2 q : Bool) :
    koszulSign R (xor p1 p2) q = R.mul (koszulSign R p1 q) (koszulSign R p2 q) := by
  cases p1 <;> cases p2 <;> cases q <;>
    simp [koszulSign, R.one_mul, r_mul_one, r_neg_mul_neg]

private theorem koszul_xor_right (R : RingHalf) (p q1 q2 : Bool) :
    koszulSign R p (xor q1 q2) = R.mul (koszulSign R p q1) (koszulSign R p q2) := by
  cases p <;> cases q1 <;> cases q2 <;>
    simp [koszulSign, R.one_mul, r_mul_one, r_neg_mul_neg]

private theorem koszul_false_left (R : RingHalf) (q : Bool) :
    koszulSign R false q = R.one := rfl

private theorem koszul_false_right (R : RingHalf) (p : Bool) :
    koszulSign R p false = R.one := by cases p <;> rfl

private theorem rSum_congr (R : RingHalf) :
    ∀ {n : Nat} {f g : Fin n → R.carrier}, (∀ i, f i = g i) → rSum R f = rSum R g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change R.add (rSum R (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) =
      R.add (rSum R (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩)
    rw [rSum_congr R (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem rSum_zero (R : RingHalf) :
    ∀ {n : Nat}, rSum R (fun _ : Fin n => R.zero) = R.zero
  | 0 => rfl
  | n + 1 => by
    change R.add (rSum R (fun _ : Fin n => R.zero)) R.zero = R.zero
    rw [rSum_zero R, R.zero_add]

private theorem rSum_add (R : RingHalf) :
    ∀ {n : Nat} (f g : Fin n → R.carrier),
      rSum R (fun i => R.add (f i) (g i)) = R.add (rSum R f) (rSum R g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, f, g => by
    change R.add (rSum R (fun i => R.add (f i.castSucc) (g i.castSucc)))
        (R.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)) =
      R.add (R.add (rSum R (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩))
        (R.add (rSum R (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩))
    rw [rSum_add R (fun i => f i.castSucc) (fun i => g i.castSucc),
        R.add_assoc, ← R.add_assoc (rSum R (fun i => g i.castSucc)) (f ⟨n, _⟩) (g ⟨n, _⟩),
        R.add_comm (rSum R (fun i => g i.castSucc)) (f ⟨n, _⟩),
        R.add_assoc (f ⟨n, _⟩) (rSum R (fun i => g i.castSucc)) (g ⟨n, _⟩), ← R.add_assoc]

private theorem rSum_mul_left (R : RingHalf) (c : R.carrier) :
    ∀ {n : Nat} (f : Fin n → R.carrier),
      R.mul c (rSum R f) = rSum R (fun i => R.mul c (f i))
  | 0, _ => r_mul_zero R c
  | n + 1, f => by
    change R.mul c (R.add (rSum R (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)) =
      R.add (rSum R (fun i => R.mul c (f i.castSucc))) (R.mul c (f ⟨n, Nat.lt_succ_self n⟩))
    rw [R.left_distrib, rSum_mul_left R c (fun i => f i.castSucc)]

private theorem rSum_mul_right (R : RingHalf) (c : R.carrier) {n : Nat} (f : Fin n → R.carrier) :
    R.mul (rSum R f) c = rSum R (fun i => R.mul (f i) c) := by
  rw [R.mul_comm, rSum_mul_left]
  exact rSum_congr R (fun i => R.mul_comm c (f i))

private theorem rSum_swap (R : RingHalf) :
    ∀ {m n : Nat} (f : Fin m → Fin n → R.carrier),
      rSum R (fun i => rSum R (fun j => f i j)) =
      rSum R (fun j => rSum R (fun i => f i j))
  | 0, _, _ => (rSum_zero R).symm
  | m + 1, n, f => by
    change R.add (rSum R (fun i : Fin m => rSum R (fun j : Fin n => f i.castSucc j)))
        (rSum R (fun j : Fin n => f ⟨m, Nat.lt_succ_self m⟩ j)) =
      rSum R (fun j : Fin n => R.add (rSum R (fun i : Fin m => f i.castSucc j))
        (f ⟨m, Nat.lt_succ_self m⟩ j))
    rw [rSum_swap R (fun i j => f i.castSucc j), ← rSum_add R]

private theorem rSum_ite_eq (R : RingHalf) :
    ∀ {n : Nat} (j : Fin n) (g : Fin n → R.carrier),
      rSum R (fun i : Fin n => if i = j then g i else R.zero) = g j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, g => by
    change R.add (rSum R (fun i : Fin n => if i.castSucc = j then g i.castSucc else R.zero))
      (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then g ⟨n, Nat.lt_succ_self n⟩ else R.zero) = g j
    cases Decidable.em (j.1 = n) with
    | inl hj =>
      have hjEq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
      have hleft : rSum R (fun i : Fin n => if i.castSucc = j then g i.castSucc else R.zero) = R.zero := by
        rw [rSum_congr R (g := fun _ => R.zero) (fun i => by
          have hne : i.castSucc ≠ j := fun h => by
            have hv : i.1 = j.1 := congrArg Fin.val h
            omega
          rw [if_neg hne]), rSum_zero R]
      rw [hleft, R.zero_add, if_pos hjEq, hjEq]
    | inr hj =>
      let j' : Fin n := ⟨j.1, by omega⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h =>
        hj (congrArg Fin.val h).symm
      have hleft : rSum R (fun i : Fin n => if i.castSucc = j then g i.castSucc else R.zero) =
          rSum R (fun i : Fin n => if i = j' then g i.castSucc else R.zero) := by
        apply rSum_congr R
        intro i
        cases Decidable.em (i = j') with
        | inl hi =>
          have hi' : i.castSucc = j := Fin.ext (show i.1 = j.1 from congrArg Fin.val hi)
          rw [if_pos hi', if_pos hi]
        | inr hi =>
          have hi' : i.castSucc ≠ j := fun h => by
            have hv : i.1 = j.1 := congrArg Fin.val h
            exact hi (Fin.ext hv)
          rw [if_neg hi', if_neg hi]
      rw [hleft, rSum_ite_eq R j' (fun i => g i.castSucc), if_neg hne, r_add_zero]
      exact congrArg g (Fin.ext rfl)

private theorem rSum_ite_eq_right (R : RingHalf) {n : Nat} (j : Fin n) (g : Fin n → R.carrier) :
    rSum R (fun i : Fin n => if j = i then g i else R.zero) = g j := by
  rw [rSum_congr R (g := fun i => if i = j then g i else R.zero) (fun i => by
    cases Decidable.em (i = j) with
    | inl h => rw [if_pos h.symm, if_pos h]
    | inr h => rw [if_neg (fun h' => h h'.symm), if_neg h])]
  exact rSum_ite_eq R j g

private theorem rSum_add_fin (R : RingHalf) :
    ∀ {a b : Nat} (f : Fin (a + b) → R.carrier),
      rSum R f = R.add (rSum R (fun i : Fin a => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩))
                       (rSum R (fun j : Fin b => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩))
  | _, 0, _ => (r_add_zero R _).symm
  | a, b + 1, f => by
    change R.add (rSum R (fun i : Fin (a + b) => f i.castSucc)) (f ⟨a + b, Nat.lt_succ_self (a + b)⟩) =
      R.add (rSum R (fun i : Fin a => f ⟨i.1, _⟩))
            (R.add (rSum R (fun j : Fin b => f ⟨a + j.1, _⟩)) (f ⟨a + b, _⟩))
    rw [rSum_add_fin R (fun i : Fin (a + b) => f i.castSucc), R.add_assoc]
    rfl

private def pairFin {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.1 * n + j.1, by
    have h1 : (i.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem fstFin_pair {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    fstFin hn (pairFin i j) = i := by
  apply Fin.ext
  change (i.1 * n + j.1) / n = i.1
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, Nat.add_zero]

private theorem sndFin_pair {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    sndFin hn (pairFin i j) = j := by
  apply Fin.ext
  change (i.1 * n + j.1) % n = j.1
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private theorem pairFin_fst_snd {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) :
    pairFin (fstFin hn k) (sndFin hn k) = k := by
  apply Fin.ext
  change (k.1 / n) * n + k.1 % n = k.1
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k.1 n

private theorem rSum_cast (R : RingHalf) {m n : Nat} (h : m = n) (f : Fin m → R.carrier) :
    rSum R f = rSum R (fun i : Fin n => f (h ▸ i)) := by
  subst h; rfl

private theorem rSum_pair (R : RingHalf) :
    ∀ {m n : Nat} (f : Fin (m * n) → R.carrier),
      rSum R f = rSum R (fun i : Fin m => rSum R (fun j : Fin n => f (pairFin i j)))
  | 0, n, f => by
    rw [rSum_cast R (Nat.zero_mul n)]
    rfl
  | m + 1, n, f => by
    have hmul : (m + 1) * n = m * n + n := Nat.succ_mul m n
    have hval : ∀ {a b : Nat} (h : a = b) (x : Fin b), (h ▸ x : Fin a).1 = x.1 := by
      intro a b h x; subst h; rfl
    rw [rSum_cast R hmul, rSum_add_fin R, rSum_pair R]
    change R.add (rSum R (fun i : Fin m => rSum R (fun j : Fin n => f (hmul ▸ ⟨(pairFin i j).1, _⟩))))
                 (rSum R (fun j : Fin n => f (hmul ▸ ⟨m * n + j.1, _⟩))) =
      R.add (rSum R (fun i : Fin m => rSum R (fun j : Fin n => f (pairFin i.castSucc j))))
            (rSum R (fun j : Fin n => f (pairFin ⟨m, Nat.lt_succ_self m⟩ j)))
    have h1 : rSum R (fun i : Fin m => rSum R (fun j : Fin n => f (hmul ▸ ⟨(pairFin i j).1, Nat.lt_of_lt_of_le (pairFin i j).2 (Nat.le_add_right (m * n) n)⟩))) =
        rSum R (fun i : Fin m => rSum R (fun j : Fin n => f (pairFin i.castSucc j))) := by
      apply rSum_congr R; intro i; apply rSum_congr R; intro j
      apply congrArg f; apply Fin.ext; exact hval hmul _
    have h2 : rSum R (fun j : Fin n => f (hmul ▸ ⟨m * n + j.1, Nat.add_lt_add_left j.2 (m * n)⟩)) =
        rSum R (fun j : Fin n => f (pairFin ⟨m, Nat.lt_succ_self m⟩ j)) := by
      apply rSum_congr R; intro j
      apply congrArg f; apply Fin.ext; exact hval hmul _
    rw [h1, h2]

/-! ### 2. Superalgebra Homomorphisms, Isomorphisms, and Signed Permutations -/

private def compHom {R : RingHalf} {A B C : SuperAlg R}
    (f : SuperAlgHom A B) (g : SuperAlgHom B C) : SuperAlgHom A C where
  mat := compMat f.mat g.mat
  graded i l h := by
    -- Constructively find the parity by scanning `Fin B.dim`
    have hscan : ∀ {n : Nat} (p : Fin n → R.carrier) (q : Fin n → R.carrier),
        (∀ k, R.mul (p k) (q k) ≠ R.zero → C.deg l = A.deg i) →
        rSum R (fun k => R.mul (p k) (q k)) ≠ R.zero → C.deg l = A.deg i := by
      intro n p q hdeg
      induction n with
      | zero => intro h0; exfalso; exact h0 rfl
      | succ n ih =>
        intro hne
        cases Decidable.em (C.deg l = A.deg i) with
        | inl heq => exact heq
        | inr hneq =>
          exfalso
          apply hne
          change R.add (rSum R (fun k : Fin n => R.mul (p k.castSucc) (q k.castSucc)))
            (R.mul (p ⟨n, Nat.lt_succ_self n⟩) (q ⟨n, Nat.lt_succ_self n⟩)) = R.zero
          have h1 : ∀ k : Fin (n + 1), R.mul (p k) (q k) = R.zero := fun k => by
            cases Classical.em (R.mul (p k) (q k) = R.zero) with
            | inl hz => exact hz
            | inr hnz => exfalso; exact hneq (hdeg k hnz)
          rw [rSum_congr R (fun k => h1 k.castSucc), rSum_zero, h1 ⟨n, Nat.lt_succ_self n⟩, R.zero_add]
    exact hscan (fun k => f.mat i k) (fun k => g.mat k l) (fun k hnz => by
      have hf : f.mat i k ≠ R.zero := fun hz => hnz (by rw [hz, r_zero_mul])
      have hg : g.mat k l ≠ R.zero := fun hz => hnz (by rw [hz, r_mul_zero])
      rw [g.graded k l hg, f.graded i k hf]) h
  map_unit l := by
    change rSum R (fun i => R.mul (A.unit i) (rSum R (fun k => R.mul (f.mat i k) (g.mat k l)))) = C.unit l
    rw [rSum_congr R (fun i => rSum_mul_left R (A.unit i) (fun k => R.mul (f.mat i k) (g.mat k l))),
        rSum_swap R]
    rw [rSum_congr R (fun k => by
      rw [rSum_congr R (fun i => (R.mul_assoc (A.unit i) (f.mat i k) (g.mat k l)).symm),
          ← rSum_mul_right R (g.mat k l) (fun i => R.mul (A.unit i) (f.mat i k)),
          f.map_unit k])]
    exact g.map_unit l
  map_mul i j m := by
    change rSum R (fun k => R.mul (A.mul i j k) (rSum R (fun s => R.mul (f.mat k s) (g.mat s m)))) =
      rSum R (fun p => rSum R (fun q =>
        R.mul (R.mul (rSum R (fun a => R.mul (f.mat i a) (g.mat a p)))
                     (rSum R (fun b => R.mul (f.mat j b) (g.mat b q)))) (C.mul p q m)))
    have hlhs : rSum R (fun k => R.mul (A.mul i j k) (rSum R (fun s => R.mul (f.mat k s) (g.mat s m)))) =
        rSum R (fun a => rSum R (fun b => R.mul (R.mul (f.mat i a) (f.mat j b))
          (rSum R (fun s => R.mul (B.mul a b s) (g.mat s m))))) := by
      rw [rSum_congr R (fun k => rSum_mul_left R (A.mul i j k) _), rSum_swap R]
      rw [rSum_congr R (fun s => by
        rw [rSum_congr R (fun k => (R.mul_assoc (A.mul i j k) (f.mat k s) (g.mat s m)).symm),
            ← rSum_mul_right R (g.mat s m) (fun k => R.mul (A.mul i j k) (f.mat k s)),
            f.map_mul i j s, rSum_mul_right R (g.mat s m)])]
      rw [rSum_swap R]
      apply rSum_congr R; intro a
      rw [rSum_congr R (fun s => rSum_mul_right R (g.mat s m) _), rSum_swap R]
      apply rSum_congr R; intro b
      rw [rSum_mul_left R (R.mul (f.mat i a) (f.mat j b))]
      exact rSum_congr R (fun s => R.mul_assoc (R.mul (f.mat i a) (f.mat j b)) (B.mul a b s) (g.mat s m))
    rw [hlhs]
    rw [rSum_congr R (fun a => rSum_congr R (fun b => by
      rw [g.map_mul a b m, rSum_mul_left R (R.mul (f.mat i a) (f.mat j b))]))]
    -- Reorder sums: (a, b, p, q) -> (p, q, a, b)
    rw [rSum_congr R (fun a => rSum_swap R (fun b p =>
      R.mul (R.mul (f.mat i a) (f.mat j b)) (rSum R (fun q => R.mul (R.mul (g.mat a p) (g.mat b q)) (C.mul p q m))))),
        rSum_swap R]
    apply rSum_congr R; intro p
    rw [rSum_congr R (fun a => rSum_congr R (fun b => rSum_mul_left R (R.mul (f.mat i a) (f.mat j b)) _))]
    rw [rSum_congr R (fun a => rSum_swap R (fun b q =>
      R.mul (R.mul (f.mat i a) (f.mat j b)) (R.mul (R.mul (g.mat a p) (g.mat b q)) (C.mul p q m)))),
        rSum_swap R]
    apply rSum_congr R; intro q
    rw [rSum_mul_right R (rSum R (fun b => R.mul (f.mat j b) (g.mat b q))),
        rSum_mul_right R (C.mul p q m)]
    apply rSum_congr R; intro a
    rw [rSum_mul_left R (R.mul (f.mat i a) (g.mat a p)),
        rSum_mul_right R (C.mul p q m)]
    apply rSum_congr R; intro b
    rw [← R.mul_assoc (R.mul (f.mat i a) (f.mat j b)) (R.mul (g.mat a p) (g.mat b q)) (C.mul p q m)]
    apply congrArg (fun t => R.mul t (C.mul p q m))
    rw [R.mul_assoc (f.mat i a) (f.mat j b), ← R.mul_assoc (f.mat j b) (g.mat a p),
        R.mul_comm (f.mat j b) (g.mat a p), R.mul_assoc (g.mat a p) (f.mat j b),
        ← R.mul_assoc (f.mat i a) (g.mat a p)]

private theorem compMat_assoc {R : RingHalf} {a b c d : Nat}
    (M : Fin a → Fin b → R.carrier) (N : Fin b → Fin c → R.carrier) (P : Fin c → Fin d → R.carrier) :
    compMat (compMat M N) P = compMat M (compMat N P) := by
  funext i l
  unfold compMat
  rw [rSum_congr R (fun k => rSum_mul_right R (P k l) (fun j => R.mul (M i j) (N j k))),
      rSum_swap R]
  apply rSum_congr R; intro j
  rw [rSum_mul_left R (M i j)]
  exact rSum_congr R (fun k => R.mul_assoc (M i j) (N j k) (P k l))

private def isoSymm {R : RingHalf} {A B : SuperAlg R} (φ : SuperAlgIso A B) : SuperAlgIso B A where
  toHom := φ.invHom
  invHom := φ.toHom
  left_inv := φ.right_inv
  right_inv := φ.left_inv

private def isoTrans {R : RingHalf} {A B C : SuperAlg R}
    (φ : SuperAlgIso A B) (ψ : SuperAlgIso B C) : SuperAlgIso A C where
  toHom := compHom φ.toHom ψ.toHom
  invHom := compHom ψ.invHom φ.invHom
  left_inv i j := by
    change compMat (compMat φ.toHom.mat ψ.toHom.mat) (compMat ψ.invHom.mat φ.invHom.mat) i j =
      if i = j then R.one else R.zero
    rw [compMat_assoc, ← compMat_assoc ψ.toHom.mat ψ.invHom.mat φ.invHom.mat]
    have hmid : compMat (compMat ψ.toHom.mat ψ.invHom.mat) φ.invHom.mat = φ.invHom.mat := by
      funext a b
      change rSum R (fun k => R.mul (compMat ψ.toHom.mat ψ.invHom.mat a k) (φ.invHom.mat k b)) = φ.invHom.mat a b
      rw [rSum_congr R (g := fun k => if a = k then φ.invHom.mat k b else R.zero) (fun k => by
        rw [ψ.left_inv a k]
        cases Decidable.em (a = k) with
        | inl h => rw [if_pos h, if_pos h, R.one_mul]
        | inr h => rw [if_neg h, if_neg h, r_zero_mul])]
      exact rSum_ite_eq_right R a (fun k => φ.invHom.mat k b)
    rw [hmid]
    exact φ.left_inv i j
  right_inv i j := by
    change compMat (compMat ψ.invHom.mat φ.invHom.mat) (compMat φ.toHom.mat ψ.toHom.mat) i j =
      if i = j then R.one else R.zero
    rw [compMat_assoc, ← compMat_assoc φ.invHom.mat φ.toHom.mat ψ.toHom.mat]
    have hmid : compMat (compMat φ.invHom.mat φ.toHom.mat) ψ.toHom.mat = ψ.toHom.mat := by
      funext a b
      change rSum R (fun k => R.mul (compMat φ.invHom.mat φ.toHom.mat a k) (ψ.toHom.mat k b)) = ψ.toHom.mat a b
      rw [rSum_congr R (g := fun k => if a = k then ψ.toHom.mat k b else R.zero) (fun k => by
        rw [φ.right_inv a k]
        cases Decidable.em (a = k) with
        | inl h => rw [if_pos h, if_pos h, R.one_mul]
        | inr h => rw [if_neg h, if_neg h, r_zero_mul])]
      exact rSum_ite_eq_right R a (fun k => ψ.toHom.mat k b)
    rw [hmid]
    exact ψ.right_inv i j

/-- Signed permutation isomorphism builder `A ≃ B`. -/
private def permIso {R : RingHalf} (A B : SuperAlg R)
    (σ : Fin A.dim → Fin B.dim) (τ : Fin B.dim → Fin A.dim)
    (hστ : ∀ y, σ (τ y) = y) (hτσ : ∀ x, τ (σ x) = x)
    (sgn : Fin A.dim → R.carrier)
    (hsgn : ∀ x, R.mul (sgn x) (sgn x) = R.one)
    (hdeg : ∀ x, B.deg (σ x) = A.deg x)
    (hunit : ∀ x, R.mul (A.unit x) (sgn x) = B.unit (σ x))
    (hmul : ∀ i j k, R.mul (A.mul i j k) (sgn k) =
      R.mul (R.mul (sgn i) (sgn j)) (B.mul (σ i) (σ j) (σ k))) :
    SuperAlgIso A B where
  toHom :=
    { mat := fun i k => if σ i = k then sgn i else R.zero
      graded := fun i k h => by
        cases Decidable.em (σ i = k) with
        | inl he => rw [← he, hdeg i]
        | inr he => exfalso; exact h (if_neg he)
      map_unit := fun k => by
        rw [rSum_congr R (g := fun i => if i = τ k then R.mul (A.unit i) (sgn i) else R.zero) (fun i => by
          cases Decidable.em (i = τ k) with
          | inl hi =>
            have hs : σ i = k := by rw [hi, hστ]
            rw [if_pos hs, if_pos hi]
          | inr hi =>
            have hs : σ i ≠ k := fun h => hi (by rw [← hτσ i, h])
            rw [if_neg hs, r_mul_zero, if_neg hi])]
        rw [rSum_ite_eq R (τ k) (fun i => R.mul (A.unit i) (sgn i)), hunit (τ k), hστ k]
      map_mul := fun i j m => by
        have hlhs : rSum R (fun k => R.mul (A.mul i j k) (if σ k = m then sgn k else R.zero)) =
            R.mul (A.mul i j (τ m)) (sgn (τ m)) := by
          rw [rSum_congr R (g := fun k => if k = τ m then R.mul (A.mul i j k) (sgn k) else R.zero) (fun k => by
            cases Decidable.em (k = τ m) with
            | inl hk =>
              have hs : σ k = m := by rw [hk, hστ]
              rw [if_pos hs, if_pos hk]
            | inr hk =>
              have hs : σ k ≠ m := fun h => hk (by rw [← hτσ k, h])
              rw [if_neg hs, r_mul_zero, if_neg hk])]
          exact rSum_ite_eq R (τ m) (fun k => R.mul (A.mul i j k) (sgn k))
        have hrhs : rSum R (fun p => rSum R (fun q =>
            R.mul (R.mul (if σ i = p then sgn i else R.zero) (if σ j = q then sgn j else R.zero))
              (B.mul p q m))) = R.mul (R.mul (sgn i) (sgn j)) (B.mul (σ i) (σ j) m) := by
          rw [rSum_congr R (g := fun p => if p = σ i then R.mul (R.mul (sgn i) (sgn j)) (B.mul p (σ j) m) else R.zero) (fun p => by
            cases Decidable.em (p = σ i) with
            | inl hp =>
              rw [if_pos hp]
              rw [rSum_congr R (g := fun q => if q = σ j then R.mul (R.mul (sgn i) (sgn j)) (B.mul p q m) else R.zero) (fun q => by
                cases Decidable.em (q = σ j) with
                | inl hq => rw [if_pos hp.symm, if_pos hq.symm, if_pos hq]
                | inr hq => rw [if_pos hp.symm, if_neg (fun h => hq h.symm), r_mul_zero, r_zero_mul, if_neg hq])]
              exact rSum_ite_eq R (σ j) (fun q => R.mul (R.mul (sgn i) (sgn j)) (B.mul p q m))
            | inr hp =>
              rw [if_neg hp]
              rw [rSum_congr R (g := fun _ => R.zero) (fun q => by
                rw [if_neg (fun h => hp h.symm), r_zero_mul, r_zero_mul]), rSum_zero])]
          exact rSum_ite_eq R (σ i) (fun p => R.mul (R.mul (sgn i) (sgn j)) (B.mul p (σ j) m))
        rw [hlhs, hrhs, hmul i j (τ m), hστ m] }
  invHom :=
    { mat := fun m i => if τ m = i then sgn (τ m) else R.zero
      graded := fun m i h => by
        cases Decidable.em (τ m = i) with
        | inl he => rw [← he, ← hdeg (τ m), hστ m]
        | inr he => exfalso; exact h (if_neg he)
      map_unit := fun i => by
        rw [rSum_congr R (g := fun m => if m = σ i then R.mul (B.unit m) (sgn (τ m)) else R.zero) (fun m => by
          cases Decidable.em (m = σ i) with
          | inl hm =>
            have ht : τ m = i := by rw [hm, hτσ]
            rw [if_pos ht, if_pos hm]
          | inr hm =>
            have ht : τ m ≠ i := fun h => hm (by rw [← hστ m, h])
            rw [if_neg ht, r_mul_zero, if_neg hm])]
        rw [rSum_ite_eq R (σ i) (fun m => R.mul (B.unit m) (sgn (τ m))),
            hτσ i, ← hunit i, R.mul_assoc, hsgn i, r_mul_one]
      map_mul := fun m1 m2 i => by
        have hlhs : rSum R (fun k => R.mul (B.mul m1 m2 k) (if τ k = i then sgn (τ k) else R.zero)) =
            R.mul (B.mul m1 m2 (σ i)) (sgn i) := by
          rw [rSum_congr R (g := fun k => if k = σ i then R.mul (B.mul m1 m2 k) (sgn (τ k)) else R.zero) (fun k => by
            cases Decidable.em (k = σ i) with
            | inl hk =>
              have ht : τ k = i := by rw [hk, hτσ]
              rw [if_pos ht, if_pos hk]
            | inr hk =>
              have ht : τ k ≠ i := fun h => hk (by rw [← hστ k, h])
              rw [if_neg ht, r_mul_zero, if_neg hk])]
          rw [rSum_ite_eq R (σ i) (fun k => R.mul (B.mul m1 m2 k) (sgn (τ k))), hτσ i]
        have hrhs : rSum R (fun p => rSum R (fun q =>
            R.mul (R.mul (if τ m1 = p then sgn (τ m1) else R.zero)
                         (if τ m2 = q then sgn (τ m2) else R.zero)) (A.mul p q i))) =
            R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (A.mul (τ m1) (τ m2) i) := by
          rw [rSum_congr R (g := fun p => if p = τ m1 then R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (A.mul p (τ m2) i) else R.zero) (fun p => by
            cases Decidable.em (p = τ m1) with
            | inl hp =>
              rw [if_pos hp]
              rw [rSum_congr R (g := fun q => if q = τ m2 then R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (A.mul p q i) else R.zero) (fun q => by
                cases Decidable.em (q = τ m2) with
                | inl hq => rw [if_pos hp.symm, if_pos hq.symm, if_pos hq]
                | inr hq => rw [if_pos hp.symm, if_neg (fun h => hq h.symm), r_mul_zero, r_zero_mul, if_neg hq])]
              exact rSum_ite_eq R (τ m2) (fun q => R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (A.mul p q i))
            | inr hp =>
              rw [if_neg hp]
              rw [rSum_congr R (g := fun _ => R.zero) (fun q => by
                rw [if_neg (fun h => hp h.symm), r_zero_mul, r_zero_mul]), rSum_zero])]
          exact rSum_ite_eq R (τ m1) (fun p => R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (A.mul p (τ m2) i))
        rw [hlhs, hrhs]
        have h0 := hmul (τ m1) (τ m2) i
        rw [hστ m1, hστ m2] at h0
        have h1 := congrArg (fun t => R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (R.mul t (sgn i))) h0
        have hsq : R.mul (R.mul (sgn (τ m1)) (sgn (τ m2))) (R.mul (sgn (τ m1)) (sgn (τ m2))) = R.one := by
          rw [R.mul_assoc (sgn (τ m1)) (sgn (τ m2)),
              ← R.mul_assoc (sgn (τ m2)) (sgn (τ m1)),
              R.mul_comm (sgn (τ m2)) (sgn (τ m1)),
              R.mul_assoc (sgn (τ m1)) (sgn (τ m2)), hsgn (τ m2), r_mul_one, hsgn (τ m1)]
        rw [R.mul_assoc (A.mul (τ m1) (τ m2) i) (sgn i) (sgn i), hsgn i, r_mul_one] at h1
        rw [R.mul_assoc (R.mul (sgn (τ m1)) (sgn (τ m2))) (B.mul m1 m2 (σ i)) (sgn i),
            ← R.mul_assoc (R.mul (sgn (τ m1)) (sgn (τ m2))) (R.mul (sgn (τ m1)) (sgn (τ m2))),
            hsq, R.one_mul] at h1
        exact h1.symm }
  left_inv i j := by
    change rSum R (fun k => R.mul (if σ i = k then sgn i else R.zero) (if τ k = j then sgn (τ k) else R.zero)) =
      if i = j then R.one else R.zero
    rw [rSum_congr R (g := fun k => if k = σ i then R.mul (sgn i) (if τ k = j then sgn (τ k) else R.zero) else R.zero) (fun k => by
      cases Decidable.em (k = σ i) with
      | inl hk => rw [if_pos hk.symm, if_pos hk]
      | inr hk => rw [if_neg (fun h => hk h.symm), r_zero_mul, if_neg hk])]
    rw [rSum_ite_eq R (σ i) (fun k => R.mul (sgn i) (if τ k = j then sgn (τ k) else R.zero)),
        hτσ i]
    cases Decidable.em (i = j) with
    | inl h => rw [if_pos h, if_pos h, hsgn i]
    | inr h => rw [if_neg h, if_neg h, r_mul_zero]
  right_inv m1 m2 := by
    change rSum R (fun i => R.mul (if τ m1 = i then sgn (τ m1) else R.zero) (if σ i = m2 then sgn i else R.zero)) =
      if m1 = m2 then R.one else R.zero
    rw [rSum_congr R (g := fun i => if i = τ m1 then R.mul (sgn (τ m1)) (if σ i = m2 then sgn i else R.zero) else R.zero) (fun i => by
      cases Decidable.em (i = τ m1) with
      | inl hi => rw [if_pos hi.symm, if_pos hi]
      | inr hi => rw [if_neg (fun h => hi h.symm), r_zero_mul, if_neg hi])]
    rw [rSum_ite_eq R (τ m1) (fun i => R.mul (sgn (τ m1)) (if σ i = m2 then sgn i else R.zero)),
        hστ m1]
    cases Decidable.em (m1 = m2) with
    | inl h => rw [if_pos h, if_pos h, hsgn (τ m1)]
    | inr h => rw [if_neg h, if_neg h, r_mul_zero]

/-! ### 3. Koszul Graded Tensor Product & Symmetric Monoidal Structure (Part 1) -/

private theorem gradedTensorDeg_pos {R : RingHalf} (A B : SuperAlg R)
    (hpos : 0 < B.dim) (p : Fin (A.dim * B.dim)) :
    gradedTensorDeg A B p = xor (A.deg (fstFin hpos p)) (B.deg (sndFin hpos p)) := by
  unfold gradedTensorDeg; split
  · next h => omega
  · rfl

private theorem gradedTensorUnit_pos {R : RingHalf} (A B : SuperAlg R)
    (hpos : 0 < B.dim) (p : Fin (A.dim * B.dim)) :
    gradedTensorUnit A B p = R.mul (A.unit (fstFin hpos p)) (B.unit (sndFin hpos p)) := by
  unfold gradedTensorUnit; split
  · next h => omega
  · rfl

private theorem gradedTensorMul_pos {R : RingHalf} (A B : SuperAlg R)
    (hpos : 0 < B.dim) (p q s : Fin (A.dim * B.dim)) :
    gradedTensorMul A B p q s =
      R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q)))
        (R.mul (A.mul (fstFin hpos p) (fstFin hpos q) (fstFin hpos s))
               (B.mul (sndFin hpos p) (sndFin hpos q) (sndFin hpos s))) := by
  unfold gradedTensorMul; split
  · next h => omega
  · rfl

private theorem matSuperDeg_pos (p q : Nat) (hpos : 0 < p + q) (idx : Fin ((p + q) * (p + q))) :
    matSuperDeg p q idx = xor (decide (p ≤ (fstFin hpos idx).1)) (decide (p ≤ (sndFin hpos idx).1)) := by
  unfold matSuperDeg; split
  · next h => omega
  · rfl

private theorem matSuperUnit_pos (R : RingHalf) (p q : Nat) (hpos : 0 < p + q) (idx : Fin ((p + q) * (p + q))) :
    matSuperUnit R p q idx = if fstFin hpos idx = sndFin hpos idx then R.one else R.zero := by
  unfold matSuperUnit; split
  · next h => omega
  · rfl

private theorem matSuperMul_pos (R : RingHalf) (p q : Nat) (hpos : 0 < p + q)
    (a b c : Fin ((p + q) * (p + q))) :
    matSuperMul R p q a b c =
      if sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c
      then R.one else R.zero := by
  unfold matSuperMul; split
  · next h => omega
  · rfl

private def gradedTensor {R : RingHalf} (A B : SuperAlg R) : SuperAlg R where
  dim := A.dim * B.dim
  deg := gradedTensorDeg A B
  unit := gradedTensorUnit A B
  mul := gradedTensorMul A B
  unit_even p hp := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h0 : A.dim * B.dim = 0 := by rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h0 ▸ p)
    | inr hB =>
      have hpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      rw [gradedTensorUnit_pos A B hpos] at hp
      rw [gradedTensorDeg_pos A B hpos]
      have ha : A.unit (fstFin hpos p) ≠ R.zero := fun hz => hp (by rw [hz, r_zero_mul])
      have hb : B.unit (sndFin hpos p) ≠ R.zero := fun hz => hp (by rw [hz, r_mul_zero])
      rw [A.unit_even _ ha, B.unit_even _ hb]
      rfl
  mul_graded p q s h := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h0 : A.dim * B.dim = 0 := by rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h0 ▸ p)
    | inr hB =>
      have hpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      rw [gradedTensorMul_pos A B hpos] at h
      rw [gradedTensorDeg_pos A B hpos, gradedTensorDeg_pos A B hpos, gradedTensorDeg_pos A B hpos]
      have ha : A.mul (fstFin hpos p) (fstFin hpos q) (fstFin hpos s) ≠ R.zero := fun hz =>
        h (by rw [hz, r_zero_mul, r_mul_zero])
      have hb : B.mul (sndFin hpos p) (sndFin hpos q) (sndFin hpos s) ≠ R.zero := fun hz =>
        h (by rw [hz, r_mul_zero, r_mul_zero])
      rw [A.mul_graded _ _ _ ha, B.mul_graded _ _ _ hb]
      cases A.deg (fstFin hpos p) <;> cases A.deg (fstFin hpos q) <;>
      cases B.deg (sndFin hpos p) <;> cases B.deg (sndFin hpos q) <;> rfl
  mul_assoc p q s m := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h0 : A.dim * B.dim = 0 := by rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h0 ▸ p)
    | inr hB =>
      have hpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      rw [rSum_pair R, rSum_pair R]
      have hL : ∀ i j,
          R.mul (gradedTensorMul A B p q (pairFin i j)) (gradedTensorMul A B (pairFin i j) s m) =
          R.mul (R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q)))
                 (R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos s)))
                        (koszulSign R (B.deg (sndFin hpos q)) (A.deg (fstFin hpos s)))))
                (R.mul (R.mul (A.mul (fstFin hpos p) (fstFin hpos q) i) (A.mul i (fstFin hpos s) (fstFin hpos m)))
                       (R.mul (B.mul (sndFin hpos p) (sndFin hpos q) j) (B.mul j (sndFin hpos s) (sndFin hpos m)))) := by
        intro i j
        rw [gradedTensorMul_pos A B hpos, gradedTensorMul_pos A B hpos, fstFin_pair hpos, sndFin_pair hpos]
        cases Classical.em (B.mul (sndFin hpos p) (sndFin hpos q) j = R.zero) with
        | inl hbz => rw [hbz, r_mul_zero, r_mul_zero, r_zero_mul, r_zero_mul, r_mul_zero, r_mul_zero]
        | inr hbnz =>
          rw [B.mul_graded _ _ _ hbnz, koszul_xor_left]
          let s1 := koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q))
          let s2 := koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos s))
          let s3 := koszulSign R (B.deg (sndFin hpos q)) (A.deg (fstFin hpos s))
          let a1 := A.mul (fstFin hpos p) (fstFin hpos q) i
          let a2 := A.mul i (fstFin hpos s) (fstFin hpos m)
          let b1 := B.mul (sndFin hpos p) (sndFin hpos q) j
          let b2 := B.mul j (sndFin hpos s) (sndFin hpos m)
          change R.mul (R.mul s1 (R.mul a1 b1)) (R.mul (R.mul s2 s3) (R.mul a2 b2)) =
            R.mul (R.mul s1 (R.mul s2 s3)) (R.mul (R.mul a1 a2) (R.mul b1 b2))
          calc R.mul (R.mul s1 (R.mul a1 b1)) (R.mul (R.mul s2 s3) (R.mul a2 b2))
              = R.mul (R.mul s1 (R.mul s2 s3)) (R.mul (R.mul a1 b1) (R.mul a2 b2)) := by
                  rw [R.mul_assoc s1, ← R.mul_assoc (R.mul a1 b1) (R.mul s2 s3),
                      R.mul_comm (R.mul a1 b1) (R.mul s2 s3), R.mul_assoc (R.mul s2 s3), ← R.mul_assoc s1]
            _ = R.mul (R.mul s1 (R.mul s2 s3)) (R.mul (R.mul a1 a2) (R.mul b1 b2)) := by
                  apply congrArg (R.mul (R.mul s1 (R.mul s2 s3)))
                  rw [R.mul_assoc a1 b1, ← R.mul_assoc b1 a2 b2, R.mul_comm b1 a2,
                      R.mul_assoc a2 b1 b2, ← R.mul_assoc a1 a2]
      have hR : ∀ i j,
          R.mul (gradedTensorMul A B q s (pairFin i j)) (gradedTensorMul A B p (pairFin i j) m) =
          R.mul (R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q)))
                 (R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos s)))
                        (koszulSign R (B.deg (sndFin hpos q)) (A.deg (fstFin hpos s)))))
                (R.mul (R.mul (A.mul (fstFin hpos q) (fstFin hpos s) i) (A.mul (fstFin hpos p) i (fstFin hpos m)))
                       (R.mul (B.mul (sndFin hpos q) (sndFin hpos s) j) (B.mul (sndFin hpos p) j (sndFin hpos m)))) := by
        intro i j
        rw [gradedTensorMul_pos A B hpos, gradedTensorMul_pos A B hpos, fstFin_pair hpos, sndFin_pair hpos]
        cases Classical.em (A.mul (fstFin hpos q) (fstFin hpos s) i = R.zero) with
        | inl haz => rw [haz, r_zero_mul, r_mul_zero, r_zero_mul, r_zero_mul, r_zero_mul, r_mul_zero]
        | inr hanz =>
          rw [A.mul_graded _ _ _ hanz, koszul_xor_right]
          let s1 := koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q))
          let s2 := koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos s))
          let s3 := koszulSign R (B.deg (sndFin hpos q)) (A.deg (fstFin hpos s))
          let a1 := A.mul (fstFin hpos q) (fstFin hpos s) i
          let a2 := A.mul (fstFin hpos p) i (fstFin hpos m)
          let b1 := B.mul (sndFin hpos q) (sndFin hpos s) j
          let b2 := B.mul (sndFin hpos p) j (sndFin hpos m)
          change R.mul (R.mul s3 (R.mul a1 b1)) (R.mul (R.mul s1 s2) (R.mul a2 b2)) =
            R.mul (R.mul s1 (R.mul s2 s3)) (R.mul (R.mul a1 a2) (R.mul b1 b2))
          calc R.mul (R.mul s3 (R.mul a1 b1)) (R.mul (R.mul s1 s2) (R.mul a2 b2))
              = R.mul (R.mul s3 (R.mul s1 s2)) (R.mul (R.mul a1 b1) (R.mul a2 b2)) := by
                  rw [R.mul_assoc s3, ← R.mul_assoc (R.mul a1 b1) (R.mul s1 s2),
                      R.mul_comm (R.mul a1 b1) (R.mul s1 s2), R.mul_assoc (R.mul s1 s2), ← R.mul_assoc s3]
            _ = R.mul (R.mul s1 (R.mul s2 s3)) (R.mul (R.mul a1 a2) (R.mul b1 b2)) := by
                  have hs : R.mul s3 (R.mul s1 s2) = R.mul s1 (R.mul s2 s3) := by
                    rw [R.mul_comm s3, R.mul_assoc]
                  rw [hs]
                  apply congrArg (R.mul (R.mul s1 (R.mul s2 s3)))
                  rw [R.mul_assoc a1 b1, ← R.mul_assoc b1 a2 b2, R.mul_comm b1 a2,
                      R.mul_assoc a2 b1 b2, ← R.mul_assoc a1 a2]
      rw [rSum_congr R (fun i => rSum_congr R (fun j => hL i j)),
          rSum_congr R (fun i => rSum_congr R (fun j => hR i j))]
      let K := R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos q)))
                 (R.mul (koszulSign R (B.deg (sndFin hpos p)) (A.deg (fstFin hpos s)))
                        (koszulSign R (B.deg (sndFin hpos q)) (A.deg (fstFin hpos s))))
      rw [rSum_congr R (fun i => (rSum_mul_left R K _).symm), ← rSum_mul_left R K,
          rSum_congr R (fun i => (rSum_mul_left R K _).symm), ← rSum_mul_left R K]
      apply congrArg (R.mul K)
      rw [rSum_congr R (fun i => (rSum_mul_left R _ _).symm), ← rSum_mul_right R,
          rSum_congr R (fun i => (rSum_mul_left R _ _).symm), ← rSum_mul_right R,
          A.mul_assoc, B.mul_assoc]
  one_mul q s := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h0 : A.dim * B.dim = 0 := by rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h0 ▸ q)
    | inr hB =>
      have hpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      rw [rSum_pair R]
      have hterm : ∀ i j,
          R.mul (gradedTensorUnit A B (pairFin i j)) (gradedTensorMul A B (pairFin i j) q s) =
          R.mul (R.mul (A.unit i) (A.mul i (fstFin hpos q) (fstFin hpos s)))
                (R.mul (B.unit j) (B.mul j (sndFin hpos q) (sndFin hpos s))) := by
        intro i j
        rw [gradedTensorUnit_pos A B hpos, gradedTensorMul_pos A B hpos, fstFin_pair hpos, sndFin_pair hpos]
        cases Classical.em (B.unit j = R.zero) with
        | inl hbz => rw [hbz, r_mul_zero, r_zero_mul, r_zero_mul, r_mul_zero]
        | inr hbnz =>
          rw [B.unit_even j hbnz, koszul_false_left, R.one_mul,
              R.mul_assoc (A.unit i), ← R.mul_assoc (B.unit j) (A.mul i _ _),
              R.mul_comm (B.unit j) (A.mul i _ _), R.mul_assoc (A.mul i _ _), ← R.mul_assoc (A.unit i)]
      rw [rSum_congr R (fun i => rSum_congr R (fun j => hterm i j)),
          rSum_congr R (fun i => (rSum_mul_left R _ _).symm), ← rSum_mul_right R,
          A.one_mul, B.one_mul]
      cases Decidable.em (q = s) with
      | inl hqs =>
        rw [if_pos hqs, hqs, if_pos rfl, if_pos rfl, R.one_mul]
      | inr hqs =>
        rw [if_neg hqs]
        cases Decidable.em (fstFin hpos q = fstFin hpos s) with
        | inl hf =>
          have hsn : sndFin hpos q ≠ sndFin hpos s := fun hs => hqs (by
            rw [← pairFin_fst_snd hpos q, ← pairFin_fst_snd hpos s, hf, hs])
          rw [if_pos hf, if_neg hsn, r_mul_zero]
        | inr hf =>
          rw [if_neg hf, r_zero_mul]
  mul_one p s := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h0 : A.dim * B.dim = 0 := by rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h0 ▸ p)
    | inr hB =>
      have hpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      rw [rSum_pair R]
      have hterm : ∀ i j,
          R.mul (gradedTensorUnit A B (pairFin i j)) (gradedTensorMul A B p (pairFin i j) s) =
          R.mul (R.mul (A.unit i) (A.mul (fstFin hpos p) i (fstFin hpos s)))
                (R.mul (B.unit j) (B.mul (sndFin hpos p) j (sndFin hpos s))) := by
        intro i j
        rw [gradedTensorUnit_pos A B hpos, gradedTensorMul_pos A B hpos, fstFin_pair hpos, sndFin_pair hpos]
        cases Classical.em (A.unit i = R.zero) with
        | inl haz => rw [haz, r_zero_mul, r_zero_mul, r_zero_mul, r_zero_mul]
        | inr hanz =>
          rw [A.unit_even i hanz, koszul_false_right, R.one_mul,
              R.mul_assoc (A.unit i), ← R.mul_assoc (B.unit j) (A.mul _ i _),
              R.mul_comm (B.unit j) (A.mul _ i _), R.mul_assoc (A.mul _ i _), ← R.mul_assoc (A.unit i)]
      rw [rSum_congr R (fun i => rSum_congr R (fun j => hterm i j)),
          rSum_congr R (fun i => (rSum_mul_left R _ _).symm), ← rSum_mul_right R,
          A.mul_one, B.mul_one]
      cases Decidable.em (p = s) with
      | inl hps =>
        rw [if_pos hps, hps, if_pos rfl, if_pos rfl, R.one_mul]
      | inr hps =>
        rw [if_neg hps]
        cases Decidable.em (fstFin hpos p = fstFin hpos s) with
        | inl hf =>
          have hsn : sndFin hpos p ≠ sndFin hpos s := fun hs => hps (by
            rw [← pairFin_fst_snd hpos p, ← pairFin_fst_snd hpos s, hf, hs])
          rw [if_pos hf, if_neg hsn, r_mul_zero]
        | inr hf =>
          rw [if_neg hf, r_zero_mul]

private theorem isGradedTensor_self {R : RingHalf} (A B : SuperAlg R) :
    IsGradedTensor A B (gradedTensor A B) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private theorem fin_cast_eq_rec {m n : Nat} (h : m = n) (i : Fin m) :
    (⟨i.1, Nat.lt_of_lt_of_eq i.2 h⟩ : Fin n) = h ▸ i := by
  cases h; rfl

private theorem tensorSpecIso {R : RingHalf} {A B C : SuperAlg R}
    (h : IsGradedTensor A B C) : Nonempty (SuperAlgIso C (gradedTensor A B)) := by
  rcases h with ⟨hdim, hdeg, hunit, hmul⟩
  exact ⟨permIso C (gradedTensor A B)
    (fun p => ⟨p.1, Nat.lt_of_lt_of_eq p.2 hdim⟩) (fun q => ⟨q.1, Nat.lt_of_lt_of_eq q.2 hdim.symm⟩)
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
    (fun _ => R.one) (fun _ => R.one_mul R.one)
    (fun p => by
      change gradedTensorDeg A B ⟨p.1, Nat.lt_of_lt_of_eq p.2 hdim⟩ = C.deg p
      rw [fin_cast_eq_rec hdim]; exact (hdeg p).symm)
    (fun p => by
      rw [r_mul_one]
      change C.unit p = gradedTensorUnit A B ⟨p.1, Nat.lt_of_lt_of_eq p.2 hdim⟩
      rw [fin_cast_eq_rec hdim]; exact hunit p)
    (fun i j k => by
      rw [r_mul_one, R.one_mul, R.one_mul]
      change C.mul i j k = gradedTensorMul A B ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdim⟩
        ⟨j.1, Nat.lt_of_lt_of_eq j.2 hdim⟩ ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdim⟩
      rw [fin_cast_eq_rec hdim, fin_cast_eq_rec hdim, fin_cast_eq_rec hdim]; exact hmul i j k)⟩

private def braidIso {R : RingHalf} (A B : SuperAlg R) :
    SuperAlgIso (gradedTensor A B) (gradedTensor B A) :=
  if hA : A.dim = 0 then
    have h1 : (gradedTensor A B).dim = 0 := by change A.dim * B.dim = 0; rw [hA, Nat.zero_mul]
    have h2 : (gradedTensor B A).dim = 0 := by change B.dim * A.dim = 0; rw [hA, Nat.mul_zero]
    permIso (gradedTensor A B) (gradedTensor B A)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (h2 ▸ q))
      (fun q => Fin.elim0 (h2 ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else if hB : B.dim = 0 then
    have h1 : (gradedTensor A B).dim = 0 := by change A.dim * B.dim = 0; rw [hB, Nat.mul_zero]
    have h2 : (gradedTensor B A).dim = 0 := by change B.dim * A.dim = 0; rw [hB, Nat.zero_mul]
    permIso (gradedTensor A B) (gradedTensor B A)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (h2 ▸ q))
      (fun q => Fin.elim0 (h2 ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else by
      have hApos : 0 < A.dim := Nat.pos_of_ne_zero hA
      have hBpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      exact permIso (gradedTensor A B) (gradedTensor B A)
        (fun p => pairFin (sndFin hBpos p) (fstFin hBpos p))
        (fun q => pairFin (sndFin hApos q) (fstFin hApos q))
        (fun (q : Fin (B.dim * A.dim)) => by
          change pairFin (sndFin hBpos (pairFin (sndFin hApos q) (fstFin hApos q)))
                         (fstFin hBpos (pairFin (sndFin hApos q) (fstFin hApos q))) = q
          rw [sndFin_pair hBpos, fstFin_pair hBpos, pairFin_fst_snd hApos])
        (fun (p : Fin (A.dim * B.dim)) => by
          change pairFin (sndFin hApos (pairFin (sndFin hBpos p) (fstFin hBpos p)))
                         (fstFin hApos (pairFin (sndFin hBpos p) (fstFin hBpos p))) = p
          rw [sndFin_pair hApos, fstFin_pair hApos, pairFin_fst_snd hBpos])
        (fun p => koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p)))
        (fun p => koszul_sq R _ _)
        (fun (p : Fin (A.dim * B.dim)) => by
          change gradedTensorDeg B A (pairFin (sndFin hBpos p) (fstFin hBpos p)) = gradedTensorDeg A B p
          rw [gradedTensorDeg_pos B A hApos, gradedTensorDeg_pos A B hBpos, fstFin_pair hApos, sndFin_pair hApos]
          cases A.deg (fstFin hBpos p) <;> cases B.deg (sndFin hBpos p) <;> rfl)
        (fun (p : Fin (A.dim * B.dim)) => by
          change R.mul (gradedTensorUnit A B p) (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p))) =
            gradedTensorUnit B A (pairFin (sndFin hBpos p) (fstFin hBpos p))
          rw [gradedTensorUnit_pos A B hBpos, gradedTensorUnit_pos B A hApos, fstFin_pair hApos, sndFin_pair hApos]
          cases Classical.em (A.unit (fstFin hBpos p) = R.zero) with
          | inl haz => rw [haz, r_zero_mul, r_zero_mul, r_mul_zero]
          | inr hanz =>
            rw [A.unit_even _ hanz, koszul_false_left, r_mul_one, R.mul_comm])
        (fun (p q s : Fin (A.dim * B.dim)) => by
          change R.mul (gradedTensorMul A B p q s)
              (koszulSign R (A.deg (fstFin hBpos s)) (B.deg (sndFin hBpos s))) =
            R.mul (R.mul (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p)))
                         (koszulSign R (A.deg (fstFin hBpos q)) (B.deg (sndFin hBpos q))))
              (gradedTensorMul B A (pairFin (sndFin hBpos p) (fstFin hBpos p))
                (pairFin (sndFin hBpos q) (fstFin hBpos q)) (pairFin (sndFin hBpos s) (fstFin hBpos s)))
          rw [gradedTensorMul_pos A B hBpos, gradedTensorMul_pos B A hApos,
              fstFin_pair hApos, sndFin_pair hApos, fstFin_pair hApos, sndFin_pair hApos,
              fstFin_pair hApos, sndFin_pair hApos]
          cases Classical.em (A.mul (fstFin hBpos p) (fstFin hBpos q) (fstFin hBpos s) = R.zero) with
          | inl haz => rw [haz, r_zero_mul, r_mul_zero, r_zero_mul, r_mul_zero, r_mul_zero, r_mul_zero]
          | inr hanz =>
            cases Classical.em (B.mul (sndFin hBpos p) (sndFin hBpos q) (sndFin hBpos s) = R.zero) with
            | inl hbz => rw [hbz, r_mul_zero, r_mul_zero, r_zero_mul, r_zero_mul, r_mul_zero, r_mul_zero]
            | inr hbnz =>
              rw [A.mul_graded _ _ _ hanz, B.mul_graded _ _ _ hbnz,
                  koszul_xor_left, koszul_xor_right, koszul_xor_right]
              let ma := A.mul (fstFin hBpos p) (fstFin hBpos q) (fstFin hBpos s)
              let mb := B.mul (sndFin hBpos p) (sndFin hBpos q) (sndFin hBpos s)
              have hsgn : R.mul (koszulSign R (B.deg (sndFin hBpos p)) (A.deg (fstFin hBpos q)))
                  (R.mul (R.mul (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p)))
                                (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos q))))
                         (R.mul (koszulSign R (A.deg (fstFin hBpos q)) (B.deg (sndFin hBpos p)))
                                (koszulSign R (A.deg (fstFin hBpos q)) (B.deg (sndFin hBpos q))))) =
                  R.mul (R.mul (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p)))
                               (koszulSign R (A.deg (fstFin hBpos q)) (B.deg (sndFin hBpos q))))
                        (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos q))) := by
                cases A.deg (fstFin hBpos p) <;> cases A.deg (fstFin hBpos q) <;>
                cases B.deg (sndFin hBpos p) <;> cases B.deg (sndFin hBpos q) <;>
                simp [koszulSign, R.one_mul, r_mul_one, r_neg_mul_neg]
              change R.mul (R.mul (koszulSign R (B.deg (sndFin hBpos p)) (A.deg (fstFin hBpos q))) (R.mul ma mb)) _ =
                R.mul (R.mul (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos p)))
                             (koszulSign R (A.deg (fstFin hBpos q)) (B.deg (sndFin hBpos q))))
                  (R.mul (koszulSign R (A.deg (fstFin hBpos p)) (B.deg (sndFin hBpos q))) (R.mul mb ma))
              rw [R.mul_assoc (koszulSign R (B.deg (sndFin hBpos p)) (A.deg (fstFin hBpos q))) (R.mul ma mb),
                  R.mul_comm (R.mul ma mb),
                  ← R.mul_assoc (koszulSign R (B.deg (sndFin hBpos p)) (A.deg (fstFin hBpos q))),
                  hsgn, R.mul_comm ma mb, R.mul_assoc])

private def assocIso {R : RingHalf} (A B C : SuperAlg R) :
    SuperAlgIso (gradedTensor (gradedTensor A B) C) (gradedTensor A (gradedTensor B C)) :=
  if hA : A.dim = 0 then
    have h1 : (gradedTensor (gradedTensor A B) C).dim = 0 := by
      change A.dim * B.dim * C.dim = 0; rw [hA, Nat.zero_mul, Nat.zero_mul]
    have h2 : (gradedTensor A (gradedTensor B C)).dim = 0 := by
      change A.dim * (B.dim * C.dim) = 0; rw [hA, Nat.zero_mul]
    permIso _ _ (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (h2 ▸ q))
      (fun q => Fin.elim0 (h2 ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else if hB : B.dim = 0 then
    have h1 : (gradedTensor (gradedTensor A B) C).dim = 0 := by
      change A.dim * B.dim * C.dim = 0; rw [hB, Nat.mul_zero, Nat.zero_mul]
    have h2 : (gradedTensor A (gradedTensor B C)).dim = 0 := by
      change A.dim * (B.dim * C.dim) = 0; rw [hB, Nat.zero_mul, Nat.mul_zero]
    permIso _ _ (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (h2 ▸ q))
      (fun q => Fin.elim0 (h2 ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else if hC : C.dim = 0 then
    have h1 : (gradedTensor (gradedTensor A B) C).dim = 0 := by
      change A.dim * B.dim * C.dim = 0; rw [hC, Nat.mul_zero]
    have h2 : (gradedTensor A (gradedTensor B C)).dim = 0 := by
      change A.dim * (B.dim * C.dim) = 0; rw [hC, Nat.mul_zero, Nat.mul_zero]
    permIso _ _ (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (h2 ▸ q))
      (fun q => Fin.elim0 (h2 ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else by
        have hBpos : 0 < B.dim := Nat.pos_of_ne_zero hB
        have hCpos : 0 < C.dim := Nat.pos_of_ne_zero hC
        have hBCpos : 0 < B.dim * C.dim := Nat.mul_pos hBpos hCpos
        let σ : Fin ((A.dim * B.dim) * C.dim) → Fin (A.dim * (B.dim * C.dim)) := fun p =>
          pairFin (fstFin hBpos (fstFin hCpos p))
                  (pairFin (sndFin hBpos (fstFin hCpos p)) (sndFin hCpos p))
        let τ : Fin (A.dim * (B.dim * C.dim)) → Fin ((A.dim * B.dim) * C.dim) := fun q =>
          pairFin (pairFin (fstFin hBCpos q) (fstFin hCpos (sndFin hBCpos q)))
                  (sndFin hCpos (sndFin hBCpos q))
        exact permIso (gradedTensor (gradedTensor A B) C) (gradedTensor A (gradedTensor B C))
          σ τ
          (fun (q : Fin (A.dim * (B.dim * C.dim))) => by
            dsimp only [σ, τ]
            rw [fstFin_pair hCpos, sndFin_pair hCpos, fstFin_pair hBpos, sndFin_pair hBpos,
                pairFin_fst_snd hCpos, pairFin_fst_snd hBCpos])
          (fun (p : Fin ((A.dim * B.dim) * C.dim)) => by
            dsimp only [σ, τ]
            rw [fstFin_pair hBCpos, sndFin_pair hBCpos, fstFin_pair hCpos, sndFin_pair hCpos,
                pairFin_fst_snd hBpos, pairFin_fst_snd hCpos])
          (fun _ => R.one) (fun _ => R.one_mul R.one)
          (fun (p : Fin ((A.dim * B.dim) * C.dim)) => by
            have h1 := gradedTensorDeg_pos A (gradedTensor B C) hBCpos (σ p)
            have h2 := gradedTensorDeg_pos (gradedTensor A B) C hCpos p
            change gradedTensorDeg A (gradedTensor B C) (σ p) = gradedTensorDeg (gradedTensor A B) C p
            rw [h1, h2]
            change xor (A.deg (fstFin hBCpos (σ p))) (gradedTensorDeg B C (sndFin hBCpos (σ p))) =
              xor (gradedTensorDeg A B (fstFin hCpos p)) (C.deg (sndFin hCpos p))
            dsimp only [σ]
            rw [fstFin_pair hBCpos, sndFin_pair hBCpos,
                gradedTensorDeg_pos B C hCpos, gradedTensorDeg_pos A B hBpos, fstFin_pair hCpos, sndFin_pair hCpos]
            cases A.deg (fstFin hBpos (fstFin hCpos p)) <;>
            cases B.deg (sndFin hBpos (fstFin hCpos p)) <;>
            cases C.deg (sndFin hCpos p) <;> rfl)
          (fun (p : Fin ((A.dim * B.dim) * C.dim)) => by
            rw [r_mul_one]
            have h1 := gradedTensorUnit_pos (gradedTensor A B) C hCpos p
            have h2 := gradedTensorUnit_pos A (gradedTensor B C) hBCpos (σ p)
            change gradedTensorUnit (gradedTensor A B) C p = gradedTensorUnit A (gradedTensor B C) (σ p)
            rw [h1, h2]
            change R.mul (gradedTensorUnit A B (fstFin hCpos p)) (C.unit (sndFin hCpos p)) =
              R.mul (A.unit (fstFin hBCpos (σ p))) (gradedTensorUnit B C (sndFin hBCpos (σ p)))
            dsimp only [σ]
            rw [fstFin_pair hBCpos, sndFin_pair hBCpos,
                gradedTensorUnit_pos A B hBpos, gradedTensorUnit_pos B C hCpos, fstFin_pair hCpos, sndFin_pair hCpos]
            exact R.mul_assoc _ _ _)
          (fun (p q s : Fin ((A.dim * B.dim) * C.dim)) => by
            rw [r_mul_one, R.one_mul, R.one_mul]
            have h1 := gradedTensorMul_pos (gradedTensor A B) C hCpos p q s
            have h2 := gradedTensorMul_pos A (gradedTensor B C) hBCpos (σ p) (σ q) (σ s)
            change gradedTensorMul (gradedTensor A B) C p q s =
              gradedTensorMul A (gradedTensor B C) (σ p) (σ q) (σ s)
            rw [h1, h2]
            change R.mul (koszulSign R (C.deg (sndFin hCpos p)) (gradedTensorDeg A B (fstFin hCpos q)))
                (R.mul (gradedTensorMul A B (fstFin hCpos p) (fstFin hCpos q) (fstFin hCpos s))
                       (C.mul (sndFin hCpos p) (sndFin hCpos q) (sndFin hCpos s))) =
              R.mul (koszulSign R (gradedTensorDeg B C (sndFin hBCpos (σ p))) (A.deg (fstFin hBCpos (σ q))))
                (R.mul (A.mul (fstFin hBCpos (σ p)) (fstFin hBCpos (σ q)) (fstFin hBCpos (σ s)))
                       (gradedTensorMul B C (sndFin hBCpos (σ p)) (sndFin hBCpos (σ q)) (sndFin hBCpos (σ s))))
            dsimp only [σ]
            rw [fstFin_pair hBCpos, sndFin_pair hBCpos, fstFin_pair hBCpos, sndFin_pair hBCpos,
                fstFin_pair hBCpos, sndFin_pair hBCpos]
            rw [gradedTensorDeg_pos A B hBpos, gradedTensorDeg_pos B C hCpos,
                gradedTensorMul_pos A B hBpos, gradedTensorMul_pos B C hCpos,
                fstFin_pair hCpos, sndFin_pair hCpos, fstFin_pair hCpos, sndFin_pair hCpos,
                fstFin_pair hCpos, sndFin_pair hCpos,
                koszul_xor_right, koszul_xor_left]
            let s1 := koszulSign R (C.deg (sndFin hCpos p)) (A.deg (fstFin hBpos (fstFin hCpos q)))
            let s2 := koszulSign R (C.deg (sndFin hCpos p)) (B.deg (sndFin hBpos (fstFin hCpos q)))
            let s3 := koszulSign R (B.deg (sndFin hBpos (fstFin hCpos p))) (A.deg (fstFin hBpos (fstFin hCpos q)))
            let ma := A.mul (fstFin hBpos (fstFin hCpos p)) (fstFin hBpos (fstFin hCpos q)) (fstFin hBpos (fstFin hCpos s))
            let mb := B.mul (sndFin hBpos (fstFin hCpos p)) (sndFin hBpos (fstFin hCpos q)) (sndFin hBpos (fstFin hCpos s))
            let mc := C.mul (sndFin hCpos p) (sndFin hCpos q) (sndFin hCpos s)
            change R.mul (R.mul s1 s2) (R.mul (R.mul s3 (R.mul ma mb)) mc) =
              R.mul (R.mul s3 s1) (R.mul ma (R.mul s2 (R.mul mb mc)))
            calc R.mul (R.mul s1 s2) (R.mul (R.mul s3 (R.mul ma mb)) mc)
                = R.mul (R.mul (R.mul s1 s2) s3) (R.mul (R.mul ma mb) mc) := by
                    rw [R.mul_assoc s3, ← R.mul_assoc (R.mul s1 s2) s3]
              _ = R.mul (R.mul (R.mul s3 s1) s2) (R.mul ma (R.mul mb mc)) := by
                    rw [R.mul_assoc ma mb mc, R.mul_comm (R.mul s1 s2) s3, ← R.mul_assoc s3 s1 s2]
              _ = R.mul (R.mul s3 s1) (R.mul ma (R.mul s2 (R.mul mb mc))) := by
                    rw [R.mul_assoc (R.mul s3 s1) s2, ← R.mul_assoc s2 ma, R.mul_comm s2 ma, R.mul_assoc ma s2])

private def leftUnitorIso {R : RingHalf} (A : SuperAlg R) :
    SuperAlgIso (gradedTensor (clZero R) A) A :=
  if hA : A.dim = 0 then
    have h1 : (gradedTensor (clZero R) A).dim = 0 := by change 1 * A.dim = 0; rw [hA]
    permIso _ _ (fun p => Fin.elim0 (h1 ▸ p)) (fun q => Fin.elim0 (hA ▸ q))
      (fun q => Fin.elim0 (hA ▸ q)) (fun p => Fin.elim0 (h1 ▸ p))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p)) (fun p => Fin.elim0 (h1 ▸ p))
  else by
    have hApos : 0 < A.dim := Nat.pos_of_ne_zero hA
    exact permIso (gradedTensor (clZero R) A) A
      (fun p => sndFin hApos p)
      (fun q => pairFin (⟨0, Nat.zero_lt_one⟩ : Fin (clZero R).dim) q)
      (fun q => sndFin_pair hApos (⟨0, Nat.zero_lt_one⟩ : Fin (clZero R).dim) q)
      (fun (p : Fin ((clZero R).dim * A.dim)) => by
        have hlt : (fstFin hApos p).1 < 1 := (fstFin hApos p).2
        have hf : fstFin hApos p = (⟨0, Nat.zero_lt_one⟩ : Fin (clZero R).dim) := Fin.ext (by
          change (fstFin hApos p).1 = 0; omega)
        rw [← hf, pairFin_fst_snd hApos])
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun (p : Fin ((clZero R).dim * A.dim)) => by
        change A.deg (sndFin hApos p) = gradedTensorDeg (clZero R) A p
        rw [gradedTensorDeg_pos (clZero R) A hApos]
        change A.deg (sndFin hApos p) = xor false (A.deg (sndFin hApos p))
        cases A.deg (sndFin hApos p) <;> rfl)
      (fun (p : Fin ((clZero R).dim * A.dim)) => by
        rw [r_mul_one]
        change gradedTensorUnit (clZero R) A p = A.unit (sndFin hApos p)
        rw [gradedTensorUnit_pos (clZero R) A hApos]
        exact R.one_mul _)
      (fun (p q s : Fin ((clZero R).dim * A.dim)) => by
        rw [r_mul_one, R.one_mul, R.one_mul]
        change gradedTensorMul (clZero R) A p q s = A.mul (sndFin hApos p) (sndFin hApos q) (sndFin hApos s)
        rw [gradedTensorMul_pos (clZero R) A hApos]
        change R.mul (koszulSign R (A.deg (sndFin hApos p)) false) (R.mul R.one (A.mul (sndFin hApos p) (sndFin hApos q) (sndFin hApos s))) = _
        rw [koszul_false_right, R.one_mul, R.one_mul])

private def isoRefl {R : RingHalf} (A : SuperAlg R) : SuperAlgIso A A :=
  permIso A A id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => R.one) (fun _ => R.one_mul R.one)
    (fun _ => rfl) (fun _ => r_mul_one R _)
    (fun _ _ _ => by rw [r_mul_one, R.one_mul, R.one_mul]; rfl)

private def isoOfMatInv {R : RingHalf} {A B : SuperAlg R}
    (f : SuperAlgHom A B)
    (gMat : Fin B.dim → Fin A.dim → R.carrier)
    (hgraded : ∀ i k, gMat i k ≠ R.zero → A.deg k = B.deg i)
    (hleft : ∀ i j, compMat f.mat gMat i j = if i = j then R.one else R.zero)
    (hright : ∀ i j, compMat gMat f.mat i j = if i = j then R.one else R.zero) :
    SuperAlgIso A B where
  toHom := f
  invHom :=
    { mat := gMat
      graded := hgraded
      map_unit := fun k => by
        rw [rSum_congr R (fun i => by rw [← f.map_unit i, rSum_mul_right R (gMat i k)]),
            rSum_swap R]
        rw [rSum_congr R (fun j => by
          rw [rSum_congr R (fun i => R.mul_assoc (A.unit j) (f.mat j i) (gMat i k)),
              ← rSum_mul_left R (A.unit j),
              show rSum R (fun i => R.mul (f.mat j i) (gMat i k)) = compMat f.mat gMat j k from rfl,
              hleft j k])]
        rw [rSum_congr R (g := fun j => if j = k then A.unit j else R.zero) (fun j => by
          cases Decidable.em (j = k) with
          | inl h => rw [if_pos h, r_mul_one, if_pos h]
          | inr h => rw [if_neg h, r_mul_zero, if_neg h])]
        exact rSum_ite_eq R k A.unit
      map_mul := fun i j m => by
        have hstep : ∀ s, rSum R (fun p => rSum R (fun q =>
            R.mul (R.mul (gMat i p) (gMat j q)) (rSum R (fun k => R.mul (A.mul p q k) (f.mat k s))))) =
            B.mul i j s := by
          intro s
          rw [rSum_congr R (fun p => rSum_congr R (fun q => by
            rw [f.map_mul p q s, rSum_mul_left R (R.mul (gMat i p) (gMat j q))]))]
          rw [rSum_congr R (fun p => rSum_swap R (fun q a =>
            R.mul (R.mul (gMat i p) (gMat j q)) (rSum R (fun b => R.mul (R.mul (f.mat p a) (f.mat q b)) (B.mul a b s))))),
              rSum_swap R]
          rw [rSum_congr R (g := fun a => rSum R (fun b => R.mul (R.mul (if i = a then R.one else R.zero) (if j = b then R.one else R.zero)) (B.mul a b s))) (fun a => by
            rw [rSum_congr R (fun p => rSum_congr R (fun q => rSum_mul_left R (R.mul (gMat i p) (gMat j q)) _)),
                rSum_congr R (fun p => rSum_swap R (fun q b =>
                  R.mul (R.mul (gMat i p) (gMat j q)) (R.mul (R.mul (f.mat p a) (f.mat q b)) (B.mul a b s)))),
                rSum_swap R]
            apply rSum_congr R; intro b
            rw [rSum_congr R (g := fun p => rSum R (fun q => R.mul (R.mul (R.mul (gMat i p) (f.mat p a)) (R.mul (gMat j q) (f.mat q b))) (B.mul a b s))) (fun p =>
              rSum_congr R (fun q => by
                rw [← R.mul_assoc (R.mul (gMat i p) (gMat j q)) (R.mul (f.mat p a) (f.mat q b)) (B.mul a b s)]
                apply congrArg (fun t => R.mul t (B.mul a b s))
                rw [R.mul_assoc (gMat i p) (gMat j q), ← R.mul_assoc (gMat j q) (f.mat p a),
                    R.mul_comm (gMat j q) (f.mat p a), R.mul_assoc (f.mat p a) (gMat j q),
                    ← R.mul_assoc (gMat i p) (f.mat p a)]))]
            rw [rSum_congr R (fun p => (rSum_mul_right R (B.mul a b s) _).symm),
                ← rSum_mul_right R (B.mul a b s),
                rSum_congr R (fun p => (rSum_mul_left R (R.mul (gMat i p) (f.mat p a)) _).symm),
                ← rSum_mul_right R (rSum R (fun q => R.mul (gMat j q) (f.mat q b))),
                show rSum R (fun p => R.mul (gMat i p) (f.mat p a)) = compMat gMat f.mat i a from rfl,
                show rSum R (fun q => R.mul (gMat j q) (f.mat q b)) = compMat gMat f.mat j b from rfl,
                hright i a, hright j b])]
          rw [rSum_congr R (g := fun a => if i = a then B.mul a j s else R.zero) (fun a => by
            cases Decidable.em (i = a) with
            | inl ha =>
              rw [if_pos ha, if_pos ha]
              rw [rSum_congr R (g := fun b => if j = b then B.mul a b s else R.zero) (fun b => by
                cases Decidable.em (j = b) with
                | inl hb => rw [if_pos hb, R.one_mul, R.one_mul, if_pos hb]
                | inr hb => rw [if_neg hb, r_mul_zero, r_zero_mul, if_neg hb])]
              exact rSum_ite_eq_right R j (fun b => B.mul a b s)
            | inr ha =>
              rw [if_neg ha, if_neg ha]
              rw [rSum_congr R (g := fun _ => R.zero) (fun b => by rw [r_zero_mul, r_zero_mul]), rSum_zero R])]
          exact rSum_ite_eq_right R i (fun a => B.mul a j s)
        have h1 : rSum R (fun s => R.mul (B.mul i j s) (gMat s m)) =
            rSum R (fun s => R.mul (rSum R (fun p => rSum R (fun q =>
              R.mul (R.mul (gMat i p) (gMat j q)) (rSum R (fun k => R.mul (A.mul p q k) (f.mat k s)))))) (gMat s m)) :=
          rSum_congr R (fun s => congrArg (fun t => R.mul t (gMat s m)) (hstep s).symm)
        rw [h1]
        rw [rSum_congr R (fun s => rSum_mul_right R (gMat s m) _), rSum_swap R]
        apply rSum_congr R; intro p
        rw [rSum_congr R (fun s => rSum_mul_right R (gMat s m) _), rSum_swap R]
        apply rSum_congr R; intro q
        rw [rSum_congr R (fun s => R.mul_assoc (R.mul (gMat i p) (gMat j q)) _ (gMat s m)),
            ← rSum_mul_left R (R.mul (gMat i p) (gMat j q))]
        apply congrArg (R.mul (R.mul (gMat i p) (gMat j q)))
        rw [rSum_congr R (fun s => rSum_mul_right R (gMat s m) _), rSum_swap R]
        rw [rSum_congr R (fun k => by
          rw [rSum_congr R (fun s => R.mul_assoc (A.mul p q k) (f.mat k s) (gMat s m)),
              ← rSum_mul_left R (A.mul p q k),
              show rSum R (fun s => R.mul (f.mat k s) (gMat s m)) = compMat f.mat gMat k m from rfl,
              hleft k m])]
        rw [rSum_congr R (g := fun k => if k = m then A.mul p q k else R.zero) (fun k => by
          cases Decidable.em (k = m) with
          | inl hk => rw [if_pos hk, r_mul_one, if_pos hk]
          | inr hk => rw [if_neg hk, r_mul_zero, if_neg hk])]
        exact rSum_ite_eq R m (fun k => A.mul p q k) }
  left_inv := hleft
  right_inv := hright

private def tensorHom {R : RingHalf} {A A' B B' : SuperAlg R}
    (f : SuperAlgHom A A') (g : SuperAlgHom B B') :
    SuperAlgHom (gradedTensor A B) (gradedTensor A' B') :=
  if hB : B.dim = 0 then
    have h1 : (gradedTensor A B).dim = 0 := by change A.dim * B.dim = 0; rw [hB, Nat.mul_zero]
    have hB'u : ∀ l : Fin B'.dim, B'.unit l = R.zero := fun l => by
      have hu := g.map_unit l
      rw [rSum_cast R hB] at hu
      exact hu.symm
    { mat := fun p => Fin.elim0 (h1 ▸ p)
      graded := fun p => Fin.elim0 (h1 ▸ p)
      map_unit := fun (k : Fin (A'.dim * B'.dim)) => by
        rw [rSum_cast R h1]
        change R.zero = gradedTensorUnit A' B' k
        cases Decidable.em (B'.dim = 0) with
        | inl hB' =>
          have h2 : A'.dim * B'.dim = 0 := by rw [hB', Nat.mul_zero]
          exact Fin.elim0 (h2 ▸ k)
        | inr hB' =>
          have hB'pos : 0 < B'.dim := Nat.pos_of_ne_zero hB'
          rw [gradedTensorUnit_pos A' B' hB'pos, hB'u, r_mul_zero]
      map_mul := fun p => Fin.elim0 (h1 ▸ p) }
  else if hB' : B'.dim = 0 then
    have h2 : (gradedTensor A' B').dim = 0 := by change A'.dim * B'.dim = 0; rw [hB', Nat.mul_zero]
    { mat := fun _ q => Fin.elim0 (h2 ▸ q)
      graded := fun _ q => Fin.elim0 (h2 ▸ q)
      map_unit := fun q => Fin.elim0 (h2 ▸ q)
      map_mul := fun _ _ q => Fin.elim0 (h2 ▸ q) }
  else by
      have hBpos : 0 < B.dim := Nat.pos_of_ne_zero hB
      have hB'pos : 0 < B'.dim := Nat.pos_of_ne_zero hB'
      exact
        { mat := fun p q => R.mul (f.mat (fstFin hBpos p) (fstFin hB'pos q))
                                  (g.mat (sndFin hBpos p) (sndFin hB'pos q))
          graded := fun (p : Fin (A.dim * B.dim)) (q : Fin (A'.dim * B'.dim)) h => by
            have hf : f.mat (fstFin hBpos p) (fstFin hB'pos q) ≠ R.zero := fun hz =>
              h (by rw [hz, r_zero_mul])
            have hg : g.mat (sndFin hBpos p) (sndFin hB'pos q) ≠ R.zero := fun hz =>
              h (by rw [hz, r_mul_zero])
            change gradedTensorDeg A' B' q = gradedTensorDeg A B p
            rw [gradedTensorDeg_pos A' B' hB'pos, gradedTensorDeg_pos A B hBpos,
                f.graded _ _ hf, g.graded _ _ hg]
          map_unit := fun (q : Fin (A'.dim * B'.dim)) => by
            change rSum R (fun p => R.mul (gradedTensorUnit A B p)
              (R.mul (f.mat (fstFin hBpos p) (fstFin hB'pos q))
                     (g.mat (sndFin hBpos p) (sndFin hB'pos q)))) = gradedTensorUnit A' B' q
            rw [rSum_pair R, gradedTensorUnit_pos A' B' hB'pos]
            rw [rSum_congr R (fun i => rSum_congr R (fun j => by
              rw [gradedTensorUnit_pos A B hBpos, fstFin_pair hBpos, sndFin_pair hBpos,
                  R.mul_assoc (A.unit i) (B.unit j),
                  ← R.mul_assoc (B.unit j) (f.mat i (fstFin hB'pos q)),
                  R.mul_comm (B.unit j) (f.mat i (fstFin hB'pos q)),
                  R.mul_assoc (f.mat i (fstFin hB'pos q)) (B.unit j),
                  ← R.mul_assoc (A.unit i) (f.mat i (fstFin hB'pos q))]))]
            rw [rSum_congr R (fun i => (rSum_mul_left R _ _).symm),
                ← rSum_mul_right R, f.map_unit, g.map_unit]
          map_mul := fun (p q : Fin (A.dim * B.dim)) (m : Fin (A'.dim * B'.dim)) => by
            change rSum R (fun k => R.mul (gradedTensorMul A B p q k)
                (R.mul (f.mat (fstFin hBpos k) (fstFin hB'pos m))
                       (g.mat (sndFin hBpos k) (sndFin hB'pos m)))) =
              rSum R (fun u => rSum R (fun v =>
                R.mul (R.mul (R.mul (f.mat (fstFin hBpos p) (fstFin hB'pos u))
                                    (g.mat (sndFin hBpos p) (sndFin hB'pos u)))
                             (R.mul (f.mat (fstFin hBpos q) (fstFin hB'pos v))
                                    (g.mat (sndFin hBpos q) (sndFin hB'pos v))))
                      (gradedTensorMul A' B' u v m)))
            rw [rSum_pair R, rSum_pair R]
            rw [rSum_congr R (fun u1 => rSum_congr R (fun u2 => rSum_pair R _))]
            let pa := fstFin hBpos p
            let pb := sndFin hBpos p
            let qa := fstFin hBpos q
            let qb := sndFin hBpos q
            let ma := fstFin hB'pos m
            let mb := sndFin hB'pos m
            have hL : rSum R (fun i => rSum R (fun j =>
                R.mul (gradedTensorMul A B p q (pairFin i j))
                      (R.mul (f.mat (fstFin hBpos (pairFin i j)) ma) (g.mat (sndFin hBpos (pairFin i j)) mb)))) =
                R.mul (koszulSign R (B.deg pb) (A.deg qa))
                      (R.mul (rSum R (fun u1 => rSum R (fun v1 => R.mul (R.mul (f.mat pa u1) (f.mat qa v1)) (A'.mul u1 v1 ma))))
                             (rSum R (fun u2 => rSum R (fun v2 => R.mul (R.mul (g.mat pb u2) (g.mat qb v2)) (B'.mul u2 v2 mb))))) := by
              rw [← f.map_mul pa qa ma, ← g.map_mul pb qb mb]
              rw [rSum_congr R (g := fun i => rSum R (fun j => R.mul (koszulSign R (B.deg pb) (A.deg qa)) (R.mul (R.mul (A.mul pa qa i) (f.mat i ma)) (R.mul (B.mul pb qb j) (g.mat j mb))))) (fun i =>
                rSum_congr R (fun j => by
                  rw [gradedTensorMul_pos A B hBpos, fstFin_pair hBpos, sndFin_pair hBpos,
                      R.mul_assoc (koszulSign R (B.deg pb) (A.deg qa))]
                  apply congrArg (R.mul (koszulSign R (B.deg pb) (A.deg qa)))
                  rw [R.mul_assoc (A.mul pa qa i) (B.mul pb qb j),
                      ← R.mul_assoc (B.mul pb qb j) (f.mat i ma),
                      R.mul_comm (B.mul pb qb j) (f.mat i ma),
                      R.mul_assoc (f.mat i ma) (B.mul pb qb j),
                      ← R.mul_assoc (A.mul pa qa i) (f.mat i ma)]))]
              rw [rSum_congr R (fun i => (rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa)) _).symm),
                  ← rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa)),
                  rSum_congr R (fun i => (rSum_mul_left R (R.mul (A.mul pa qa i) (f.mat i ma)) _).symm),
                  ← rSum_mul_right R]
            rw [hL]
            rw [rSum_mul_right R (rSum R (fun u2 => rSum R (fun v2 => R.mul (R.mul (g.mat pb u2) (g.mat qb v2)) (B'.mul u2 v2 mb)))),
                rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa))]
            apply rSum_congr R; intro u1
            rw [rSum_mul_right R (rSum R (fun u2 => rSum R (fun v2 => R.mul (R.mul (g.mat pb u2) (g.mat qb v2)) (B'.mul u2 v2 mb)))),
                rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa))]
            rw [rSum_congr R (fun v1 => by
              rw [rSum_mul_left R (R.mul (R.mul (f.mat pa u1) (f.mat qa v1)) (A'.mul u1 v1 ma)),
                  rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa))]),
                rSum_swap R]
            apply rSum_congr R; intro u2
            apply rSum_congr R; intro v1
            rw [rSum_mul_left R (R.mul (R.mul (f.mat pa u1) (f.mat qa v1)) (A'.mul u1 v1 ma)),
                rSum_mul_left R (koszulSign R (B.deg pb) (A.deg qa))]
            apply rSum_congr R; intro v2
            rw [gradedTensorMul_pos A' B' hB'pos, fstFin_pair hB'pos, sndFin_pair hB'pos,
                fstFin_pair hB'pos, sndFin_pair hB'pos]
            cases Classical.em (f.mat qa v1 = R.zero) with
            | inl hfz =>
              have hfz' : f.mat (fstFin hBpos q) v1 = R.zero := hfz
              simp only [hfz, hfz', r_mul_zero, r_zero_mul]
            | inr hfnz =>
              cases Classical.em (g.mat pb u2 = R.zero) with
              | inl hgz =>
                have hgz' : g.mat (sndFin hBpos p) u2 = R.zero := hgz
                simp only [hgz, hgz', r_mul_zero, r_zero_mul]
              | inr hgnz =>
                rw [f.graded qa v1 hfnz, g.graded pb u2 hgnz]
                let K := koszulSign R (B.deg pb) (A.deg qa)
                let f1 := f.mat pa u1
                let f2 := f.mat qa v1
                let g1 := g.mat pb u2
                let g2 := g.mat qb v2
                let ma' := A'.mul u1 v1 ma
                let mb' := B'.mul u2 v2 mb
                change R.mul K (R.mul (R.mul (R.mul f1 f2) ma') (R.mul (R.mul g1 g2) mb')) =
                  R.mul (R.mul (R.mul f1 g1) (R.mul f2 g2)) (R.mul K (R.mul ma' mb'))
                calc R.mul K (R.mul (R.mul (R.mul f1 f2) ma') (R.mul (R.mul g1 g2) mb'))
                    = R.mul K (R.mul (R.mul (R.mul f1 f2) (R.mul g1 g2)) (R.mul ma' mb')) := by
                        apply congrArg (R.mul K)
                        rw [R.mul_assoc (R.mul f1 f2) ma', ← R.mul_assoc ma' (R.mul g1 g2),
                            R.mul_comm ma' (R.mul g1 g2), R.mul_assoc (R.mul g1 g2) ma',
                            ← R.mul_assoc (R.mul f1 f2) (R.mul g1 g2)]
                  _ = R.mul (R.mul (R.mul f1 g1) (R.mul f2 g2)) (R.mul K (R.mul ma' mb')) := by
                        have hfg : R.mul (R.mul f1 f2) (R.mul g1 g2) = R.mul (R.mul f1 g1) (R.mul f2 g2) := by
                          rw [R.mul_assoc f1 f2, ← R.mul_assoc f2 g1, R.mul_comm f2 g1,
                              R.mul_assoc g1 f2, ← R.mul_assoc f1 g1]
                        rw [hfg, ← R.mul_assoc K, R.mul_comm K (R.mul (R.mul f1 g1) (R.mul f2 g2)),
                            R.mul_assoc] }

private def tensorIso {R : RingHalf} {A A' B B' : SuperAlg R}
    (φ : SuperAlgIso A A') (ψ : SuperAlgIso B B') :
    SuperAlgIso (gradedTensor A B) (gradedTensor A' B') where
  toHom := tensorHom φ.toHom ψ.toHom
  invHom := tensorHom φ.invHom ψ.invHom
  left_inv p q := by
    cases Decidable.em (B.dim = 0) with
    | inl hB =>
      have h1 : (gradedTensor A B).dim = 0 := by change A.dim * B.dim = 0; rw [hB, Nat.mul_zero]
      exact Fin.elim0 (h1 ▸ p)
    | inr hB =>
      cases Decidable.em (B'.dim = 0) with
      | inl hB' =>
        have h01 : R.zero = R.one := by
          have hb0 : Fin B.dim := ⟨0, Nat.pos_of_ne_zero hB⟩
          have hl := ψ.left_inv hb0 hb0
          rw [if_pos rfl] at hl
          unfold compMat at hl
          rw [rSum_cast R hB'] at hl
          exact hl
        have h2 : (gradedTensor A' B').dim = 0 := by change A'.dim * B'.dim = 0; rw [hB', Nat.mul_zero]
        unfold compMat
        rw [rSum_cast R h2]
        change R.zero = if p = q then R.one else R.zero
        cases Decidable.em (p = q) with
        | inl h => rw [if_pos h, h01]
        | inr h => rw [if_neg h]
      | inr hB' =>
        have hBpos : 0 < B.dim := Nat.pos_of_ne_zero hB
        have hB'pos : 0 < B'.dim := Nat.pos_of_ne_zero hB'
        unfold compMat
        change rSum R (fun k : Fin (A'.dim * B'.dim) =>
          R.mul ((tensorHom φ.toHom ψ.toHom).mat p k) ((tensorHom φ.invHom ψ.invHom).mat k q)) =
          if p = q then R.one else R.zero
        rw [rSum_pair R]
        have hterm : ∀ i j,
            R.mul ((tensorHom φ.toHom ψ.toHom).mat p (pairFin i j))
                  ((tensorHom φ.invHom ψ.invHom).mat (pairFin i j) q) =
            R.mul (R.mul (φ.toHom.mat (fstFin hBpos p) i) (φ.invHom.mat i (fstFin hBpos q)))
                  (R.mul (ψ.toHom.mat (sndFin hBpos p) j) (ψ.invHom.mat j (sndFin hBpos q))) := by
          intro i j
          unfold tensorHom
          simp only [hB, hB', ↓reduceDIte, fstFin_pair hB'pos, sndFin_pair hB'pos]
          rw [R.mul_assoc (φ.toHom.mat _ i) (ψ.toHom.mat _ j),
              ← R.mul_assoc (ψ.toHom.mat _ j) (φ.invHom.mat i _),
              R.mul_comm (ψ.toHom.mat _ j) (φ.invHom.mat i _),
              R.mul_assoc (φ.invHom.mat i _) (ψ.toHom.mat _ j),
              ← R.mul_assoc (φ.toHom.mat _ i) (φ.invHom.mat i _)]
        rw [rSum_congr R (fun i => rSum_congr R (fun j => hterm i j)),
            rSum_congr R (fun i => (rSum_mul_left R _ _).symm),
            ← rSum_mul_right R,
            show rSum R (fun i => R.mul (φ.toHom.mat (fstFin hBpos p) i) (φ.invHom.mat i (fstFin hBpos q))) =
              compMat φ.toHom.mat φ.invHom.mat (fstFin hBpos p) (fstFin hBpos q) from rfl,
            show rSum R (fun j => R.mul (ψ.toHom.mat (sndFin hBpos p) j) (ψ.invHom.mat j (sndFin hBpos q))) =
              compMat ψ.toHom.mat ψ.invHom.mat (sndFin hBpos p) (sndFin hBpos q) from rfl,
            φ.left_inv, ψ.left_inv]
        cases Decidable.em (p = q) with
        | inl h => rw [if_pos h, h, if_pos rfl, if_pos rfl, R.one_mul]
        | inr h =>
          rw [if_neg h]
          cases Decidable.em (fstFin hBpos p = fstFin hBpos q) with
          | inl hf =>
            have hs : sndFin hBpos p ≠ sndFin hBpos q := fun hsn => h (by
              rw [← pairFin_fst_snd hBpos p, ← pairFin_fst_snd hBpos q, hf, hsn])
            rw [if_pos hf, if_neg hs, r_mul_zero]
          | inr hf => rw [if_neg hf, r_zero_mul]
  right_inv p q := by
    cases Decidable.em (B'.dim = 0) with
    | inl hB' =>
      have h2 : (gradedTensor A' B').dim = 0 := by change A'.dim * B'.dim = 0; rw [hB', Nat.mul_zero]
      exact Fin.elim0 (h2 ▸ p)
    | inr hB' =>
      cases Decidable.em (B.dim = 0) with
      | inl hB =>
        have h01 : R.zero = R.one := by
          have hb0 : Fin B'.dim := ⟨0, Nat.pos_of_ne_zero hB'⟩
          have hr := ψ.right_inv hb0 hb0
          rw [if_pos rfl] at hr
          unfold compMat at hr
          rw [rSum_cast R hB] at hr
          exact hr
        have h1 : (gradedTensor A B).dim = 0 := by change A.dim * B.dim = 0; rw [hB, Nat.mul_zero]
        unfold compMat
        rw [rSum_cast R h1]
        change R.zero = if p = q then R.one else R.zero
        cases Decidable.em (p = q) with
        | inl h => rw [if_pos h, h01]
        | inr h => rw [if_neg h]
      | inr hB =>
        have hBpos : 0 < B.dim := Nat.pos_of_ne_zero hB
        have hB'pos : 0 < B'.dim := Nat.pos_of_ne_zero hB'
        unfold compMat
        change rSum R (fun k : Fin (A.dim * B.dim) =>
          R.mul ((tensorHom φ.invHom ψ.invHom).mat p k) ((tensorHom φ.toHom ψ.toHom).mat k q)) =
          if p = q then R.one else R.zero
        rw [rSum_pair R]
        have hterm : ∀ i j,
            R.mul ((tensorHom φ.invHom ψ.invHom).mat p (pairFin i j))
                  ((tensorHom φ.toHom ψ.toHom).mat (pairFin i j) q) =
            R.mul (R.mul (φ.invHom.mat (fstFin hB'pos p) i) (φ.toHom.mat i (fstFin hB'pos q)))
                  (R.mul (ψ.invHom.mat (sndFin hB'pos p) j) (ψ.toHom.mat j (sndFin hB'pos q))) := by
          intro i j
          unfold tensorHom
          simp only [hB, hB', ↓reduceDIte, fstFin_pair hBpos, sndFin_pair hBpos]
          rw [R.mul_assoc (φ.invHom.mat _ i) (ψ.invHom.mat _ j),
              ← R.mul_assoc (ψ.invHom.mat _ j) (φ.toHom.mat i _),
              R.mul_comm (ψ.invHom.mat _ j) (φ.toHom.mat i _),
              R.mul_assoc (φ.toHom.mat i _) (ψ.invHom.mat _ j),
              ← R.mul_assoc (φ.invHom.mat _ i) (φ.toHom.mat i _)]
        rw [rSum_congr R (fun i => rSum_congr R (fun j => hterm i j)),
            rSum_congr R (fun i => (rSum_mul_left R _ _).symm),
            ← rSum_mul_right R,
            show rSum R (fun i => R.mul (φ.invHom.mat (fstFin hB'pos p) i) (φ.toHom.mat i (fstFin hB'pos q))) =
              compMat φ.invHom.mat φ.toHom.mat (fstFin hB'pos p) (fstFin hB'pos q) from rfl,
            show rSum R (fun j => R.mul (ψ.invHom.mat (sndFin hB'pos p) j) (ψ.toHom.mat j (sndFin hB'pos q))) =
              compMat ψ.invHom.mat ψ.toHom.mat (sndFin hB'pos p) (sndFin hB'pos q) from rfl,
            φ.right_inv, ψ.right_inv]
        cases Decidable.em (p = q) with
        | inl h => rw [if_pos h, h, if_pos rfl, if_pos rfl, R.one_mul]
        | inr h =>
          rw [if_neg h]
          cases Decidable.em (fstFin hB'pos p = fstFin hB'pos q) with
          | inl hf =>
            have hs : sndFin hB'pos p ≠ sndFin hB'pos q := fun hsn => h (by
              rw [← pairFin_fst_snd hB'pos p, ← pairFin_fst_snd hB'pos q, hf, hsn])
            rw [if_pos hf, if_neg hs, r_mul_zero]
          | inr hf => rw [if_neg hf, r_zero_mul]

/-! ### 4. Matrix Superalgebras `M_{p|q}` and Closure under `gradedTensor` -/

private def matSuper (R : RingHalf) (p q : Nat) : SuperAlg R where
  dim := (p + q) * (p + q)
  deg := matSuperDeg p q
  unit := matSuperUnit R p q
  mul := matSuperMul R p q
  unit_even i hi := by
    cases Decidable.em (p + q = 0) with
    | inl hn =>
      have h0 : (p + q) * (p + q) = 0 := by rw [hn]
      exact Fin.elim0 (h0 ▸ i)
    | inr hn =>
      have hpos : 0 < p + q := Nat.pos_of_ne_zero hn
      rw [matSuperUnit_pos R p q hpos] at hi
      rw [matSuperDeg_pos p q hpos]
      have heq : fstFin hpos i = sndFin hpos i := by
        cases Decidable.em (fstFin hpos i = sndFin hpos i) with
        | inl hc => exact hc
        | inr hc => exfalso; exact hi (if_neg hc)
      rw [heq]
      cases decide (p ≤ (sndFin hpos i).1) <;> rfl
  mul_graded a b c h := by
    cases Decidable.em (p + q = 0) with
    | inl hn =>
      have h0 : (p + q) * (p + q) = 0 := by rw [hn]
      exact Fin.elim0 (h0 ▸ a)
    | inr hn =>
      have hpos : 0 < p + q := Nat.pos_of_ne_zero hn
      rw [matSuperMul_pos R p q hpos] at h
      rw [matSuperDeg_pos p q hpos, matSuperDeg_pos p q hpos, matSuperDeg_pos p q hpos]
      have hc : sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c := by
        cases Decidable.em (sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c) with
        | inl he => exact he
        | inr he => exfalso; exact h (if_neg he)
      rcases hc with ⟨h1, h2, h3⟩
      rw [← h2, ← h3, h1]
      cases decide (p ≤ (fstFin hpos a).1) <;>
      cases decide (p ≤ (fstFin hpos b).1) <;>
      cases decide (p ≤ (sndFin hpos b).1) <;> rfl
  mul_assoc a b c m := by
    cases Decidable.em (p + q = 0) with
    | inl hn =>
      have h0 : (p + q) * (p + q) = 0 := by rw [hn]
      exact Fin.elim0 (h0 ▸ a)
    | inr hn =>
      have hpos : 0 < p + q := Nat.pos_of_ne_zero hn
      rw [rSum_pair R, rSum_pair R]
      have hL : rSum R (fun r1 => rSum R (fun r2 =>
          R.mul (matSuperMul R p q a b (pairFin r1 r2)) (matSuperMul R p q (pairFin r1 r2) c m))) =
          if sndFin hpos a = fstFin hpos b ∧ sndFin hpos b = fstFin hpos c ∧
             fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m
          then R.one else R.zero := by
        rw [rSum_congr R (fun r1 => rSum_congr R (fun r2 => by
          rw [matSuperMul_pos R p q hpos, matSuperMul_pos R p q hpos, fstFin_pair hpos, sndFin_pair hpos]))]
        rw [rSum_congr R (g := fun r1 => if r1 = fstFin hpos a then
          R.mul (if sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = r1 ∧ sndFin hpos b = sndFin hpos b then R.one else R.zero)
                (if sndFin hpos b = fstFin hpos c ∧ r1 = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m then R.one else R.zero)
          else R.zero) (fun r1 => by
          cases Decidable.em (r1 = fstFin hpos a) with
          | inl hr1 =>
            rw [if_pos hr1]
            rw [rSum_congr R (g := fun r2 => if r2 = sndFin hpos b then
              R.mul (if sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = r1 ∧ sndFin hpos b = r2 then R.one else R.zero)
                    (if r2 = fstFin hpos c ∧ r1 = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m then R.one else R.zero)
              else R.zero) (fun r2 => by
              cases Decidable.em (r2 = sndFin hpos b) with
              | inl hr2 => rw [if_pos hr2]
              | inr hr2 =>
                have hne : ¬ (sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = r1 ∧ sndFin hpos b = r2) := fun hc => hr2 hc.2.2.symm
                rw [if_neg hne, r_zero_mul, if_neg hr2])]
            exact rSum_ite_eq R (sndFin hpos b) _
          | inr hr1 =>
            rw [if_neg hr1]
            rw [rSum_congr R (g := fun _ => R.zero) (fun r2 => by
              have hne : ¬ (sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = r1 ∧ sndFin hpos b = r2) := fun hc => hr1 hc.2.1.symm
              rw [if_neg hne, r_zero_mul]), rSum_zero])]
        rw [rSum_ite_eq R (fstFin hpos a) _]
        cases Decidable.em (sndFin hpos a = fstFin hpos b ∧ sndFin hpos b = fstFin hpos c ∧
            fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m) with
        | inl hc =>
          rcases hc with ⟨h1, h2, h3, h4⟩
          rw [if_pos ⟨h1, rfl, rfl⟩, if_pos ⟨h2, h3, h4⟩, if_pos ⟨h1, h2, h3, h4⟩, R.one_mul]
        | inr hc =>
          rw [if_neg hc]
          cases Decidable.em (sndFin hpos a = fstFin hpos b) with
          | inl h1 =>
            rw [if_pos ⟨h1, rfl, rfl⟩, R.one_mul]
            have h2 : ¬ (sndFin hpos b = fstFin hpos c ∧ fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m) :=
              fun ⟨ha, hb, hc'⟩ => hc ⟨h1, ha, hb, hc'⟩
            rw [if_neg h2]
          | inr h1 =>
            have hne : ¬ (sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = fstFin hpos a ∧ sndFin hpos b = sndFin hpos b) :=
              fun hx => h1 hx.1
            rw [if_neg hne, r_zero_mul]
      have hR : rSum R (fun s1 => rSum R (fun s2 =>
          R.mul (matSuperMul R p q b c (pairFin s1 s2)) (matSuperMul R p q a (pairFin s1 s2) m))) =
          if sndFin hpos a = fstFin hpos b ∧ sndFin hpos b = fstFin hpos c ∧
             fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m
          then R.one else R.zero := by
        rw [rSum_congr R (fun s1 => rSum_congr R (fun s2 => by
          rw [matSuperMul_pos R p q hpos, matSuperMul_pos R p q hpos, fstFin_pair hpos, sndFin_pair hpos]))]
        rw [rSum_congr R (g := fun s1 => if s1 = fstFin hpos b then
          R.mul (if sndFin hpos b = fstFin hpos c ∧ fstFin hpos b = s1 ∧ sndFin hpos c = sndFin hpos c then R.one else R.zero)
                (if sndFin hpos a = s1 ∧ fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m then R.one else R.zero)
          else R.zero) (fun s1 => by
          cases Decidable.em (s1 = fstFin hpos b) with
          | inl hs1 =>
            rw [if_pos hs1]
            rw [rSum_congr R (g := fun s2 => if s2 = sndFin hpos c then
              R.mul (if sndFin hpos b = fstFin hpos c ∧ fstFin hpos b = s1 ∧ sndFin hpos c = s2 then R.one else R.zero)
                    (if sndFin hpos a = s1 ∧ fstFin hpos a = fstFin hpos m ∧ s2 = sndFin hpos m then R.one else R.zero)
              else R.zero) (fun s2 => by
              cases Decidable.em (s2 = sndFin hpos c) with
              | inl hs2 => rw [if_pos hs2]
              | inr hs2 =>
                have hne : ¬ (sndFin hpos b = fstFin hpos c ∧ fstFin hpos b = s1 ∧ sndFin hpos c = s2) := fun hc => hs2 hc.2.2.symm
                rw [if_neg hne, r_zero_mul, if_neg hs2])]
            exact rSum_ite_eq R (sndFin hpos c) _
          | inr hs1 =>
            rw [if_neg hs1]
            rw [rSum_congr R (g := fun _ => R.zero) (fun s2 => by
              have hne : ¬ (sndFin hpos b = fstFin hpos c ∧ fstFin hpos b = s1 ∧ sndFin hpos c = s2) := fun hc => hs1 hc.2.1.symm
              rw [if_neg hne, r_zero_mul]), rSum_zero])]
        rw [rSum_ite_eq R (fstFin hpos b) _]
        cases Decidable.em (sndFin hpos a = fstFin hpos b ∧ sndFin hpos b = fstFin hpos c ∧
            fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m) with
        | inl hc =>
          rcases hc with ⟨h1, h2, h3, h4⟩
          rw [if_pos ⟨h2, rfl, rfl⟩, if_pos ⟨h1, h3, h4⟩, if_pos ⟨h1, h2, h3, h4⟩, R.one_mul]
        | inr hc =>
          rw [if_neg hc]
          cases Decidable.em (sndFin hpos b = fstFin hpos c) with
          | inl h2 =>
            rw [if_pos ⟨h2, rfl, rfl⟩, R.one_mul]
            have h1 : ¬ (sndFin hpos a = fstFin hpos b ∧ fstFin hpos a = fstFin hpos m ∧ sndFin hpos c = sndFin hpos m) :=
              fun ⟨ha, hb, hc'⟩ => hc ⟨ha, h2, hb, hc'⟩
            rw [if_neg h1]
          | inr h2 =>
            have hne : ¬ (sndFin hpos b = fstFin hpos c ∧ fstFin hpos b = fstFin hpos b ∧ sndFin hpos c = sndFin hpos c) :=
              fun hx => h2 hx.1
            rw [if_neg hne, r_zero_mul]
      rw [hL, hR]
  one_mul b c := by
    cases Decidable.em (p + q = 0) with
    | inl hn =>
      have h0 : (p + q) * (p + q) = 0 := by rw [hn]
      exact Fin.elim0 (h0 ▸ b)
    | inr hn =>
      have hpos : 0 < p + q := Nat.pos_of_ne_zero hn
      rw [rSum_pair R]
      rw [rSum_congr R (fun r1 => rSum_congr R (fun r2 => by
        rw [matSuperUnit_pos R p q hpos, matSuperMul_pos R p q hpos, fstFin_pair hpos, sndFin_pair hpos]))]
      rw [rSum_congr R (g := fun r1 => if r1 = fstFin hpos b then
        if fstFin hpos b = fstFin hpos b ∧ r1 = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c then R.one else R.zero
        else R.zero) (fun r1 => by
        cases Decidable.em (r1 = fstFin hpos b) with
        | inl hr1 =>
          rw [if_pos hr1]
          rw [rSum_congr R (g := fun r2 => if r2 = fstFin hpos b then
            if r2 = fstFin hpos b ∧ r1 = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c then R.one else R.zero
            else R.zero) (fun r2 => by
            cases Decidable.em (r2 = fstFin hpos b) with
            | inl hr2 => rw [if_pos hr2, hr1, hr2, if_pos rfl, R.one_mul]
            | inr hr2 =>
              have hne : r1 ≠ r2 := fun he => hr2 (he.symm.trans hr1)
              rw [if_neg hne, r_zero_mul, if_neg hr2])]
          exact rSum_ite_eq R (fstFin hpos b) _
        | inr hr1 =>
          rw [if_neg hr1]
          rw [rSum_congr R (g := fun _ => R.zero) (fun r2 => by
            cases Decidable.em (r1 = r2) with
            | inl h12 =>
              have hne : ¬ (r2 = fstFin hpos b ∧ r1 = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c) := fun hc =>
                hr1 (h12.trans hc.1)
              rw [if_neg hne, r_mul_zero]
            | inr h12 => rw [if_neg h12, r_zero_mul]), rSum_zero])]
      rw [rSum_ite_eq R (fstFin hpos b) _]
      cases Decidable.em (b = c) with
      | inl hbc => rw [if_pos hbc, hbc, if_pos ⟨rfl, rfl, rfl⟩]
      | inr hbc =>
        rw [if_neg hbc]
        have hne : ¬ (fstFin hpos b = fstFin hpos b ∧ fstFin hpos b = fstFin hpos c ∧ sndFin hpos b = sndFin hpos c) :=
          fun ⟨_, h1, h2⟩ => hbc (by rw [← pairFin_fst_snd hpos b, ← pairFin_fst_snd hpos c, h1, h2])
        rw [if_neg hne]
  mul_one a c := by
    cases Decidable.em (p + q = 0) with
    | inl hn =>
      have h0 : (p + q) * (p + q) = 0 := by rw [hn]
      exact Fin.elim0 (h0 ▸ a)
    | inr hn =>
      have hpos : 0 < p + q := Nat.pos_of_ne_zero hn
      rw [rSum_pair R]
      rw [rSum_congr R (fun r1 => rSum_congr R (fun r2 => by
        rw [matSuperUnit_pos R p q hpos, matSuperMul_pos R p q hpos, fstFin_pair hpos, sndFin_pair hpos]))]
      rw [rSum_congr R (g := fun r1 => if r1 = sndFin hpos a then
        if sndFin hpos a = r1 ∧ fstFin hpos a = fstFin hpos c ∧ sndFin hpos a = sndFin hpos c then R.one else R.zero
        else R.zero) (fun r1 => by
        cases Decidable.em (r1 = sndFin hpos a) with
        | inl hr1 =>
          rw [if_pos hr1]
          rw [rSum_congr R (g := fun r2 => if r2 = sndFin hpos a then
            if sndFin hpos a = r1 ∧ fstFin hpos a = fstFin hpos c ∧ r2 = sndFin hpos c then R.one else R.zero
            else R.zero) (fun r2 => by
            cases Decidable.em (r2 = sndFin hpos a) with
            | inl hr2 => rw [if_pos hr2, hr1, hr2, if_pos rfl, R.one_mul]
            | inr hr2 =>
              have hne : r1 ≠ r2 := fun he => hr2 (he.symm.trans hr1)
              rw [if_neg hne, r_zero_mul, if_neg hr2])]
          exact rSum_ite_eq R (sndFin hpos a) _
        | inr hr1 =>
          rw [if_neg hr1]
          rw [rSum_congr R (g := fun _ => R.zero) (fun r2 => by
            have hne : ¬ (sndFin hpos a = r1 ∧ fstFin hpos a = fstFin hpos c ∧ r2 = sndFin hpos c) := fun hc =>
              hr1 hc.1.symm
            rw [if_neg hne, r_mul_zero]), rSum_zero])]
      rw [rSum_ite_eq R (sndFin hpos a) _]
      cases Decidable.em (a = c) with
      | inl hac => rw [if_pos hac, hac, if_pos ⟨rfl, rfl, rfl⟩]
      | inr hac =>
        rw [if_neg hac]
        have hne : ¬ (sndFin hpos a = sndFin hpos a ∧ fstFin hpos a = fstFin hpos c ∧ sndFin hpos a = sndFin hpos c) :=
          fun ⟨_, h1, h2⟩ => hac (by rw [← pairFin_fst_snd hpos a, ← pairFin_fst_snd hpos c, h1, h2])
        rw [if_neg hne]

private theorem isMatSuper_self (R : RingHalf) (p q : Nat) :
    IsMatSuper p q (matSuper R p q) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private theorem matSuperSpecIso {R : RingHalf} {p q : Nat} {M : SuperAlg R}
    (h : IsMatSuper p q M) : Nonempty (SuperAlgIso M (matSuper R p q)) := by
  rcases h with ⟨hdim, hdeg, hunit, hmul⟩
  exact ⟨permIso M (matSuper R p q)
    (fun i => ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdim⟩) (fun j => ⟨j.1, Nat.lt_of_lt_of_eq j.2 hdim.symm⟩)
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
    (fun _ => R.one) (fun _ => R.one_mul R.one)
    (fun i => by
      change matSuperDeg p q ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdim⟩ = M.deg i
      rw [fin_cast_eq_rec hdim]; exact (hdeg i).symm)
    (fun i => by
      rw [r_mul_one]
      change M.unit i = matSuperUnit R p q ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdim⟩
      rw [fin_cast_eq_rec hdim]; exact hunit i)
    (fun a b c => by
      rw [r_mul_one, R.one_mul, R.one_mul]
      change M.mul a b c = matSuperMul R p q ⟨a.1, Nat.lt_of_lt_of_eq a.2 hdim⟩
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 hdim⟩ ⟨c.1, Nat.lt_of_lt_of_eq c.2 hdim⟩
      rw [fin_cast_eq_rec hdim, fin_cast_eq_rec hdim, fin_cast_eq_rec hdim]; exact hmul a b c)⟩

private def idxFwd {p q p' q' : Nat} (i : Fin (p + q)) (j : Fin (p' + q')) :
    Fin ((p * p' + q * q') + (p * q' + q * p')) :=
  if hi : i.1 < p then
    if hj : j.1 < p' then
      ⟨i.1 * p' + j.1, by
        have h1 : (i.1 + 1) * p' ≤ p * p' := Nat.mul_le_mul_right p' hi
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩
    else
      ⟨(p * p' + q * q') + i.1 * q' + (j.1 - p'), by
        have h1 : (i.1 + 1) * q' ≤ p * q' := Nat.mul_le_mul_right q' hi
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : j.1 - p' < q' := by omega
        omega⟩
  else
    if hj : j.1 < p' then
      ⟨(p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1, by
        have h1 : (i.1 - p + 1) * p' ≤ q * p' := Nat.mul_le_mul_right p' (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega⟩
    else
      ⟨p * p' + (i.1 - p) * q' + (j.1 - p'), by
        have h1 : (i.1 - p + 1) * q' ≤ q * q' := Nat.mul_le_mul_right q' (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : j.1 - p' < q' := by omega
        omega⟩

private def idxBwd {p q p' q' : Nat}
    (k : Fin ((p * p' + q * q') + (p * q' + q * p'))) :
    Fin (p + q) × Fin (p' + q') :=
  if h1 : k.1 < p * p' then
    have hp' : 0 < p' := by
      cases p' with
      | zero => simp at h1
      | succ _ => exact Nat.succ_pos _
    (⟨k.1 / p', Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm p p'))) (Nat.le_add_right p q)⟩,
     ⟨k.1 % p', Nat.lt_of_lt_of_le (Nat.mod_lt k.1 hp') (Nat.le_add_right p' q')⟩)
  else if h2 : k.1 < p * p' + q * q' then
    let t := k.1 - p * p'
    have ht : t < q * q' := by omega
    have hq' : 0 < q' := by
      cases q' with
      | zero => simp at ht
      | succ _ => exact Nat.succ_pos _
    have hdiv : t / q' < q := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ht (Nat.mul_comm q q'))
    have hmod : t % q' < q' := Nat.mod_lt t hq'
    (⟨p + t / q', by omega⟩, ⟨p' + t % q', by omega⟩)
  else if h3 : k.1 < (p * p' + q * q') + p * q' then
    let t := k.1 - (p * p' + q * q')
    have ht : t < p * q' := by omega
    have hq' : 0 < q' := by
      cases q' with
      | zero => simp at ht
      | succ _ => exact Nat.succ_pos _
    have hdiv : t / q' < p := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ht (Nat.mul_comm p q'))
    have hmod : t % q' < q' := Nat.mod_lt t hq'
    (⟨t / q', by omega⟩, ⟨p' + t % q', by omega⟩)
  else
    let t := k.1 - ((p * p' + q * q') + p * q')
    have ht : t < q * p' := by omega
    have hp' : 0 < p' := by
      cases p' with
      | zero => simp at ht
      | succ _ => exact Nat.succ_pos _
    have hdiv : t / p' < q := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ht (Nat.mul_comm q p'))
    have hmod : t % p' < p' := Nat.mod_lt t hp'
    (⟨p + t / p', by omega⟩, ⟨t % p', by omega⟩)

private theorem idxBwd_idxFwd {p q p' q' : Nat} (i : Fin (p + q)) (j : Fin (p' + q')) :
    idxBwd (p := p) (q := q) (p' := p') (q' := q') (idxFwd i j) = (i, j) := by
  unfold idxFwd
  split
  · next hi =>
    split
    · next hj =>
      unfold idxBwd
      have hp' : 0 < p' := by omega
      have h1 : i.1 * p' + j.1 < p * p' := by
        have h := Nat.mul_le_mul_right p' (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at h; omega
      simp only [h1, ↓reduceDIte]
      apply Prod.ext <;> apply Fin.ext
      · change (i.1 * p' + j.1) / p' = i.1
        rw [Nat.mul_comm, Nat.mul_add_div hp', Nat.div_eq_of_lt hj, Nat.add_zero]
      · change (i.1 * p' + j.1) % p' = j.1
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    · next hj =>
      unfold idxBwd
      have hq' : 0 < q' := by omega
      have hlt : i.1 * q' + (j.1 - p') < p * q' := by
        have h := Nat.mul_le_mul_right q' (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at h; omega
      have hn1 : ¬ ((p * p' + q * q') + i.1 * q' + (j.1 - p') < p * p') := by omega
      have hn2 : ¬ ((p * p' + q * q') + i.1 * q' + (j.1 - p') < p * p' + q * q') := by omega
      have h3 : (p * p' + q * q') + i.1 * q' + (j.1 - p') < (p * p' + q * q') + p * q' := by omega
      simp only [hn1, hn2, h3, ↓reduceDIte]
      have hsub : (p * p' + q * q') + i.1 * q' + (j.1 - p') - (p * p' + q * q') = i.1 * q' + (j.1 - p') := by omega
      apply Prod.ext <;> apply Fin.ext
      · change ((p * p' + q * q') + i.1 * q' + (j.1 - p') - (p * p' + q * q')) / q' = i.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_div hq', Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · change p' + ((p * p' + q * q') + i.1 * q' + (j.1 - p') - (p * p' + q * q')) % q' = j.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
  · next hi =>
    split
    · next hj =>
      unfold idxBwd
      have hp' : 0 < p' := by omega
      have hn1 : ¬ ((p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 < p * p') := by omega
      have hn2 : ¬ ((p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 < p * p' + q * q') := by omega
      have hn3 : ¬ ((p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 < (p * p' + q * q') + p * q') := by omega
      simp only [hn1, hn2, hn3, ↓reduceDIte]
      have hsub : (p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 - ((p * p' + q * q') + p * q') = (i.1 - p) * p' + j.1 := by omega
      apply Prod.ext <;> apply Fin.ext
      · change p + ((p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 - ((p * p' + q * q') + p * q')) / p' = i.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_div hp', Nat.div_eq_of_lt hj, Nat.add_zero]
        omega
      · change ((p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 - ((p * p' + q * q') + p * q')) % p' = j.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    · next hj =>
      unfold idxBwd
      have hq' : 0 < q' := by omega
      have hlt : (i.1 - p) * q' + (j.1 - p') < q * q' := by
        have h := Nat.mul_le_mul_right q' (Nat.succ_le_of_lt (show i.1 - p < q by omega))
        rw [Nat.succ_mul] at h; omega
      have hn1 : ¬ (p * p' + (i.1 - p) * q' + (j.1 - p') < p * p') := by omega
      have h2 : p * p' + (i.1 - p) * q' + (j.1 - p') < p * p' + q * q' := by omega
      simp only [hn1, h2, ↓reduceDIte]
      have hsub : p * p' + (i.1 - p) * q' + (j.1 - p') - p * p' = (i.1 - p) * q' + (j.1 - p') := by omega
      apply Prod.ext <;> apply Fin.ext
      · change p + (p * p' + (i.1 - p) * q' + (j.1 - p') - p * p') / q' = i.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_div hq', Nat.div_eq_of_lt (by omega), Nat.add_zero]
        omega
      · change p' + (p * p' + (i.1 - p) * q' + (j.1 - p') - p * p') % q' = j.1
        rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega

private theorem idxFwd_idxBwd {p q p' q' : Nat}
    (k : Fin ((p * p' + q * q') + (p * q' + q * p'))) :
    idxFwd (idxBwd (p := p) (q := q) (p' := p') (q' := q') k).1
           (idxBwd (p := p) (q := q) (p' := p') (q' := q') k).2 = k := by
  unfold idxBwd
  split
  · next h1 =>
    have hp' : 0 < p' := by cases p' with | zero => simp at h1 | succ _ => exact Nat.succ_pos _
    have hdiv : k.1 / p' < p := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h1 (Nat.mul_comm p p'))
    have hmod : k.1 % p' < p' := Nat.mod_lt k.1 hp'
    unfold idxFwd
    simp only [hdiv, hmod, ↓reduceDIte]
    apply Fin.ext
    change k.1 / p' * p' + k.1 % p' = k.1
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.1 p'
  · next h1 =>
    split
    · next h2 =>
      have ht : k.1 - p * p' < q * q' := by omega
      have hq' : 0 < q' := by cases q' with | zero => simp at ht | succ _ => exact Nat.succ_pos _
      unfold idxFwd
      have hni : ¬ (p + (k.1 - p * p') / q' < p) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have hnj : ¬ (p' + (k.1 - p * p') % q' < p') := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hni, hnj, ↓reduceDIte]
      apply Fin.ext
      change p * p' + (p + (k.1 - p * p') / q' - p) * q' + (p' + (k.1 - p * p') % q' - p') = k.1
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      have hdm : (k.1 - p * p') / q' * q' + (k.1 - p * p') % q' = k.1 - p * p' := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (k.1 - p * p') q'
      omega
    · next h2 =>
      split
      · next h3 =>
        have ht : k.1 - (p * p' + q * q') < p * q' := by omega
        have hq' : 0 < q' := by cases q' with | zero => simp at ht | succ _ => exact Nat.succ_pos _
        have hdiv : (k.1 - (p * p' + q * q')) / q' < p :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ht (Nat.mul_comm p q'))
        unfold idxFwd
        have hnj : ¬ (p' + (k.1 - (p * p' + q * q')) % q' < p') := Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hdiv, hnj, ↓reduceDIte]
        apply Fin.ext
        change (p * p' + q * q') + (k.1 - (p * p' + q * q')) / q' * q' + (p' + (k.1 - (p * p' + q * q')) % q' - p') = k.1
        rw [Nat.add_sub_cancel_left]
        have hdm : (k.1 - (p * p' + q * q')) / q' * q' + (k.1 - (p * p' + q * q')) % q' = k.1 - (p * p' + q * q') := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (k.1 - (p * p' + q * q')) q'
        omega
      · next h3 =>
        have ht : k.1 - ((p * p' + q * q') + p * q') < q * p' := by omega
        have hp' : 0 < p' := by cases p' with | zero => simp at ht | succ _ => exact Nat.succ_pos _
        have hmod : (k.1 - ((p * p' + q * q') + p * q')) % p' < p' := Nat.mod_lt _ hp'
        unfold idxFwd
        have hni : ¬ (p + (k.1 - ((p * p' + q * q') + p * q')) / p' < p) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hni, hmod, ↓reduceDIte]
        apply Fin.ext
        change (p * p' + q * q') + p * q' + (p + (k.1 - ((p * p' + q * q') + p * q')) / p' - p) * p' +
               (k.1 - ((p * p' + q * q') + p * q')) % p' = k.1
        rw [Nat.add_sub_cancel_left]
        have hdm : (k.1 - ((p * p' + q * q') + p * q')) / p' * p' +
                   (k.1 - ((p * p' + q * q') + p * q')) % p' = k.1 - ((p * p' + q * q') + p * q') := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ p'
        omega

private theorem idxFwd_parity {p q p' q' : Nat} (i : Fin (p + q)) (j : Fin (p' + q')) :
    decide (p * p' + q * q' ≤ (idxFwd i j).1) = xor (decide (p ≤ i.1)) (decide (p' ≤ j.1)) := by
  unfold idxFwd
  split
  · next hi =>
    split
    · next hj =>
      have h1 : i.1 * p' + j.1 < p * p' := by
        have h := Nat.mul_le_mul_right p' (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at h; omega
      have hL : ¬ (p * p' + q * q' ≤ i.1 * p' + j.1) := by omega
      have hI : ¬ (p ≤ i.1) := by omega
      have hJ : ¬ (p' ≤ j.1) := by omega
      simp [hL, hI, hJ]
    · next hj =>
      have hL : p * p' + q * q' ≤ (p * p' + q * q') + i.1 * q' + (j.1 - p') := by omega
      have hI : ¬ (p ≤ i.1) := by omega
      have hJ : p' ≤ j.1 := by omega
      simp [hL, hI, hJ]
  · next hi =>
    split
    · next hj =>
      have hL : p * p' + q * q' ≤ (p * p' + q * q') + p * q' + (i.1 - p) * p' + j.1 := by omega
      have hI : p ≤ i.1 := by omega
      have hJ : ¬ (p' ≤ j.1) := by omega
      simp [hL, hI, hJ]
    · next hj =>
      have hlt : (i.1 - p) * q' + (j.1 - p') < q * q' := by
        have h := Nat.mul_le_mul_right q' (Nat.succ_le_of_lt (show i.1 - p < q by omega))
        rw [Nat.succ_mul] at h; omega
      have hL : ¬ (p * p' + q * q' ≤ p * p' + (i.1 - p) * q' + (j.1 - p')) := by omega
      have hI : p ≤ i.1 := by omega
      have hJ : p' ≤ j.1 := by omega
      simp [hL, hI, hJ]

private def matSuperTensorIso (R : RingHalf) (p q p' q' : Nat) :
    SuperAlgIso (gradedTensor (matSuper R p q) (matSuper R p' q'))
                (matSuper R (p * p' + q * q') (p * q' + q * p')) := by
  cases h1 : p + q with
  | zero =>
    have hP : p = 0 := by omega
    have hQ : q = 0 := by omega
    have hd1 : (gradedTensor (matSuper R p q) (matSuper R p' q')).dim = 0 := by
      change (p + q) * (p + q) * ((p' + q') * (p' + q')) = 0; rw [h1]; simp
    have hd2 : (matSuper R (p * p' + q * q') (p * q' + q * p')).dim = 0 := by
      change ((p * p' + q * q') + (p * q' + q * p')) * ((p * p' + q * q') + (p * q' + q * p')) = 0
      rw [hP, hQ]; simp
    exact permIso _ _ (fun x => Fin.elim0 (hd1 ▸ x)) (fun y => Fin.elim0 (hd2 ▸ y))
      (fun y => Fin.elim0 (hd2 ▸ y)) (fun x => Fin.elim0 (hd1 ▸ x))
      (fun _ => R.one) (fun _ => R.one_mul R.one)
      (fun x => Fin.elim0 (hd1 ▸ x)) (fun x => Fin.elim0 (hd1 ▸ x)) (fun x => Fin.elim0 (hd1 ▸ x))
  | succ n1 =>
    cases h2 : p' + q' with
    | zero =>
      have hP' : p' = 0 := by omega
      have hQ' : q' = 0 := by omega
      have hd1 : (gradedTensor (matSuper R p q) (matSuper R p' q')).dim = 0 := by
        change (p + q) * (p + q) * ((p' + q') * (p' + q')) = 0; rw [h2]; simp
      have hd2 : (matSuper R (p * p' + q * q') (p * q' + q * p')).dim = 0 := by
        change ((p * p' + q * q') + (p * q' + q * p')) * ((p * p' + q * q') + (p * q' + q * p')) = 0
        rw [hP', hQ']; simp
      exact permIso _ _ (fun x => Fin.elim0 (hd1 ▸ x)) (fun y => Fin.elim0 (hd2 ▸ y))
        (fun y => Fin.elim0 (hd2 ▸ y)) (fun x => Fin.elim0 (hd1 ▸ x))
        (fun _ => R.one) (fun _ => R.one_mul R.one)
        (fun x => Fin.elim0 (hd1 ▸ x)) (fun x => Fin.elim0 (hd1 ▸ x)) (fun x => Fin.elim0 (hd1 ▸ x))
    | succ n2 =>
      have h1pos : 0 < p + q := by rw [h1]; exact Nat.succ_pos n1
      have h2pos : 0 < p' + q' := by rw [h2]; exact Nat.succ_pos n2
      have h2sq : 0 < (p' + q') * (p' + q') := Nat.mul_pos h2pos h2pos
      have hsum : (p * p' + q * q') + (p * q' + q * p') = (p + q) * (p' + q') := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3pos : 0 < (p * p' + q * q') + (p * q' + q * p') := by
        rw [hsum]; exact Nat.mul_pos h1pos h2pos
      let σ : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q'))) →
              Fin (((p * p' + q * q') + (p * q' + q * p')) * ((p * p' + q * q') + (p * q' + q * p'))) := fun x =>
        let e1 := fstFin h2sq x
        let e2 := sndFin h2sq x
        pairFin (idxFwd (fstFin h1pos e1) (fstFin h2pos e2))
                (idxFwd (sndFin h1pos e1) (sndFin h2pos e2))
      let τ : Fin (((p * p' + q * q') + (p * q' + q * p')) * ((p * p' + q * q') + (p * q' + q * p'))) →
              Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q'))) := fun y =>
        let r := idxBwd (p := p) (q := q) (p' := p') (q' := q') (fstFin h3pos y)
        let c := idxBwd (p := p) (q := q) (p' := p') (q' := q') (sndFin h3pos y)
        pairFin (pairFin r.1 c.1) (pairFin r.2 c.2)
      let sgn : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q'))) → R.carrier := fun x =>
        let e1 := fstFin h2sq x
        let e2 := sndFin h2sq x
        koszulSign R (decide (p ≤ (sndFin h1pos e1).1))
                     (xor (decide (p' ≤ (fstFin h2pos e2).1)) (decide (p' ≤ (sndFin h2pos e2).1)))
      exact permIso (gradedTensor (matSuper R p q) (matSuper R p' q'))
                    (matSuper R (p * p' + q * q') (p * q' + q * p'))
        σ τ
        (fun y => by
          dsimp only [σ, τ]
          rw [fstFin_pair h2sq, sndFin_pair h2sq, fstFin_pair h1pos, sndFin_pair h1pos,
              fstFin_pair h2pos, sndFin_pair h2pos, idxFwd_idxBwd, idxFwd_idxBwd]
          exact pairFin_fst_snd h3pos y)
        (fun (x : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q')))) => by
          dsimp only [σ, τ]
          rw [fstFin_pair h3pos, sndFin_pair h3pos, idxBwd_idxFwd, idxBwd_idxFwd]
          dsimp only
          rw [pairFin_fst_snd h1pos, pairFin_fst_snd h2pos, pairFin_fst_snd h2sq])
        sgn
        (fun x => koszul_sq R _ _)
        (fun (x : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q')))) => by
          have hgt := gradedTensorDeg_pos (matSuper R p q) (matSuper R p' q') h2sq x
          dsimp only [σ]
          change matSuperDeg (p * p' + q * q') (p * q' + q * p') _ =
            gradedTensorDeg (matSuper R p q) (matSuper R p' q') x
          rw [matSuperDeg_pos (p * p' + q * q') (p * q' + q * p') h3pos, hgt]
          change xor (decide (p * p' + q * q' ≤ (fstFin h3pos _).1)) (decide (p * p' + q * q' ≤ (sndFin h3pos _).1)) =
            xor (matSuperDeg p q (fstFin h2sq x)) (matSuperDeg p' q' (sndFin h2sq x))
          rw [matSuperDeg_pos p q h1pos, matSuperDeg_pos p' q' h2pos,
              fstFin_pair h3pos, sndFin_pair h3pos, idxFwd_parity, idxFwd_parity]
          generalize decide (p ≤ (fstFin h1pos (fstFin h2sq x)).1) = a
          generalize decide (p ≤ (sndFin h1pos (fstFin h2sq x)).1) = b
          generalize decide (p' ≤ (fstFin h2pos (sndFin h2sq x)).1) = c
          generalize decide (p' ≤ (sndFin h2pos (sndFin h2sq x)).1) = d
          cases a <;> cases b <;> cases c <;> cases d <;> rfl)
        (fun (x : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q')))) => by
          have hgt := gradedTensorUnit_pos (matSuper R p q) (matSuper R p' q') h2sq x
          dsimp only [σ, sgn]
          change R.mul (gradedTensorUnit (matSuper R p q) (matSuper R p' q') x) _ =
            matSuperUnit R (p * p' + q * q') (p * q' + q * p') _
          rw [hgt, matSuperUnit_pos R (p * p' + q * q') (p * q' + q * p') h3pos,
              fstFin_pair h3pos, sndFin_pair h3pos]
          change R.mul (R.mul (matSuperUnit R p q (fstFin h2sq x)) (matSuperUnit R p' q' (sndFin h2sq x))) _ = _
          rw [matSuperUnit_pos R p q h1pos, matSuperUnit_pos R p' q' h2pos]
          let r1 := fstFin h1pos (fstFin h2sq x)
          let c1 := sndFin h1pos (fstFin h2sq x)
          let r2 := fstFin h2pos (sndFin h2sq x)
          let c2 := sndFin h2pos (sndFin h2sq x)
          change R.mul (R.mul (if r1 = c1 then R.one else R.zero) (if r2 = c2 then R.one else R.zero))
              (koszulSign R (decide (p ≤ c1.1)) (xor (decide (p' ≤ r2.1)) (decide (p' ≤ c2.1)))) =
            if idxFwd r1 r2 = idxFwd c1 c2 then R.one else R.zero
          cases Decidable.em (r1 = c1 ∧ r2 = c2) with
          | inl hc =>
            rcases hc with ⟨ha, hb⟩
            rw [if_pos ha, if_pos hb, R.one_mul, if_pos (by rw [ha, hb]), hb]
            cases decide (p' ≤ c2.1) <;> simp [koszulSign, R.one_mul]
          | inr hc =>
            have hne : idxFwd r1 r2 ≠ idxFwd c1 c2 := fun he => by
              have hpair := congrArg (idxBwd (p := p) (q := q) (p' := p') (q' := q')) he
              rw [idxBwd_idxFwd, idxBwd_idxFwd] at hpair
              exact hc ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
            rw [if_neg hne]
            cases Decidable.em (r1 = c1) with
            | inl ha =>
              have hnb : r2 ≠ c2 := fun hb => hc ⟨ha, hb⟩
              rw [if_pos ha, if_neg hnb, r_mul_zero, r_zero_mul]
            | inr ha =>
              rw [if_neg ha, r_zero_mul, r_zero_mul])
        (fun (x y z : Fin (((p + q) * (p + q)) * ((p' + q') * (p' + q')))) => by
          have hgt := gradedTensorMul_pos (matSuper R p q) (matSuper R p' q') h2sq x y z
          dsimp only [σ, sgn]
          change R.mul (gradedTensorMul (matSuper R p q) (matSuper R p' q') x y z) _ =
            R.mul (R.mul _ _) (matSuperMul R (p * p' + q * q') (p * q' + q * p') _ _ _)
          rw [hgt, matSuperMul_pos R (p * p' + q * q') (p * q' + q * p') h3pos,
              fstFin_pair h3pos, sndFin_pair h3pos, fstFin_pair h3pos, sndFin_pair h3pos,
              fstFin_pair h3pos, sndFin_pair h3pos]
          change R.mul (R.mul (koszulSign R (matSuperDeg p' q' (sndFin h2sq x)) (matSuperDeg p q (fstFin h2sq y)))
            (R.mul (matSuperMul R p q (fstFin h2sq x) (fstFin h2sq y) (fstFin h2sq z))
                   (matSuperMul R p' q' (sndFin h2sq x) (sndFin h2sq y) (sndFin h2sq z)))) _ = _
          rw [matSuperDeg_pos p' q' h2pos, matSuperDeg_pos p q h1pos,
              matSuperMul_pos R p q h1pos, matSuperMul_pos R p' q' h2pos]
          let r1 := fstFin h1pos (fstFin h2sq x)
          let c1 := sndFin h1pos (fstFin h2sq x)
          let r2 := fstFin h2pos (sndFin h2sq x)
          let c2 := sndFin h2pos (sndFin h2sq x)
          let r1' := fstFin h1pos (fstFin h2sq y)
          let c1' := sndFin h1pos (fstFin h2sq y)
          let r2' := fstFin h2pos (sndFin h2sq y)
          let c2' := sndFin h2pos (sndFin h2sq y)
          let r1'' := fstFin h1pos (fstFin h2sq z)
          let c1'' := sndFin h1pos (fstFin h2sq z)
          let r2'' := fstFin h2pos (sndFin h2sq z)
          let c2'' := sndFin h2pos (sndFin h2sq z)
          change R.mul (R.mul (koszulSign R (xor (decide (p' ≤ r2.1)) (decide (p' ≤ c2.1)))
                                            (xor (decide (p ≤ r1'.1)) (decide (p ≤ c1'.1))))
                              (R.mul (if c1 = r1' ∧ r1 = r1'' ∧ c1' = c1'' then R.one else R.zero)
                                     (if c2 = r2' ∧ r2 = r2'' ∧ c2' = c2'' then R.one else R.zero)))
                       (koszulSign R (decide (p ≤ c1''.1)) (xor (decide (p' ≤ r2''.1)) (decide (p' ≤ c2''.1)))) =
            R.mul (R.mul (koszulSign R (decide (p ≤ c1.1)) (xor (decide (p' ≤ r2.1)) (decide (p' ≤ c2.1))))
                         (koszulSign R (decide (p ≤ c1'.1)) (xor (decide (p' ≤ r2'.1)) (decide (p' ≤ c2'.1)))))
                  (if idxFwd c1 c2 = idxFwd r1' r2' ∧ idxFwd r1 r2 = idxFwd r1'' r2'' ∧ idxFwd c1' c2' = idxFwd c1'' c2'' then R.one else R.zero)
          have hinj : ∀ a1 a2 b1 b2, idxFwd (p := p) (q := q) (p' := p') (q' := q') a1 a2 = idxFwd b1 b2 ↔ a1 = b1 ∧ a2 = b2 := by
            intro a1 a2 b1 b2
            constructor
            · intro he
              have hp := congrArg (idxBwd (p := p) (q := q) (p' := p') (q' := q')) he
              rw [idxBwd_idxFwd, idxBwd_idxFwd] at hp
              exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
            · rintro ⟨rfl, rfl⟩; rfl
          cases Decidable.em ((c1 = r1' ∧ r1 = r1'' ∧ c1' = c1'') ∧ (c2 = r2' ∧ r2 = r2'' ∧ c2' = c2'')) with
          | inl hc =>
            rcases hc with ⟨⟨h_c1, h_r1, h_c1'⟩, ⟨h_c2, h_r2, h_c2'⟩⟩
            have hRcond : idxFwd c1 c2 = idxFwd r1' r2' ∧ idxFwd r1 r2 = idxFwd r1'' r2'' ∧ idxFwd c1' c2' = idxFwd c1'' c2'' :=
              ⟨(hinj _ _ _ _).mpr ⟨h_c1, h_c2⟩, (hinj _ _ _ _).mpr ⟨h_r1, h_r2⟩, (hinj _ _ _ _).mpr ⟨h_c1', h_c2'⟩⟩
            rw [if_pos ⟨h_c1, h_r1, h_c1'⟩, if_pos ⟨h_c2, h_r2, h_c2'⟩, if_pos hRcond,
                R.one_mul, r_mul_one, r_mul_one, ← h_c1, ← h_c2, ← h_r2, ← h_c1', ← h_c2']
            cases decide (p ≤ c1.1) <;> cases decide (p ≤ c1'.1) <;>
            cases decide (p' ≤ r2.1) <;> cases decide (p' ≤ c2.1) <;> cases decide (p' ≤ c2'.1) <;>
            simp [koszulSign, R.one_mul, r_mul_one, r_mul_neg, r_neg_neg]
          | inr hc =>
            have hRneg : ¬ (idxFwd c1 c2 = idxFwd r1' r2' ∧ idxFwd r1 r2 = idxFwd r1'' r2'' ∧ idxFwd c1' c2' = idxFwd c1'' c2'') := by
              rintro ⟨h_a, h_b, h_c⟩
              rcases (hinj _ _ _ _).mp h_a with ⟨h1a, h2a⟩
              rcases (hinj _ _ _ _).mp h_b with ⟨h1b, h2b⟩
              rcases (hinj _ _ _ _).mp h_c with ⟨h1c, h2c⟩
              exact hc ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
            rw [if_neg hRneg, r_mul_zero]
            cases Decidable.em (c1 = r1' ∧ r1 = r1'' ∧ c1' = c1'') with
            | inl ha =>
              have hnb : ¬ (c2 = r2' ∧ r2 = r2'' ∧ c2' = c2'') := fun hb => hc ⟨ha, hb⟩
              rw [if_pos ha, if_neg hnb, r_mul_zero, r_mul_zero, r_zero_mul]
            | inr ha =>
              rw [if_neg ha, r_zero_mul, r_mul_zero, r_zero_mul])

private def mat10ClZeroIso (R : RingHalf) : SuperAlgIso (matSuper R 1 0) (clZero R) :=
  permIso (matSuper R 1 0) (clZero R)
    (fun _ => ⟨0, Nat.zero_lt_one⟩) (fun _ => ⟨0, Nat.zero_lt_one⟩)
    (fun (y : Fin 1) => Fin.ext (by change 0 = y.1; omega))
    (fun (x : Fin 1) => Fin.ext (by change 0 = x.1; omega))
    (fun _ => R.one) (fun _ => R.one_mul R.one)
    (fun (x : Fin 1) => by
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by change x.1 = 0; omega)
      rw [hx]; simp [matSuper, matSuperDeg, clZero, fstFin, sndFin])
    (fun (x : Fin 1) => by
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by change x.1 = 0; omega)
      rw [hx, r_mul_one]; simp [matSuper, matSuperUnit, clZero, fstFin, sndFin])
    (fun (a b c : Fin 1) => by
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by change a.1 = 0; omega)
      have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by change b.1 = 0; omega)
      have hc : c = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by change c.1 = 0; omega)
      rw [ha, hb, hc, r_mul_one, R.one_mul, R.one_mul]
      simp [matSuper, matSuperMul, clZero, fstFin, sndFin])

/-! ### 5. Quaternions `H`, Clifford Periodicity, and Real Bott Periodicity (Part 2) -/

private def quatMulInt (a b c : Fin 4) : Int :=
  match a.1, b.1, c.1 with
  | 0, 0, 0 => 1 | 0, 1, 1 => 1 | 0, 2, 2 => 1 | 0, 3, 3 => 1
  | 1, 0, 1 => 1 | 1, 1, 0 => -1 | 1, 2, 3 => 1 | 1, 3, 2 => -1
  | 2, 0, 2 => 1 | 2, 1, 3 => -1 | 2, 2, 0 => -1 | 2, 3, 1 => 1
  | 3, 0, 3 => 1 | 3, 1, 2 => 1 | 3, 2, 1 => -1 | 3, 3, 0 => -1
  | _, _, _ => 0

private theorem intToR_quatMulInt (R : RingHalf) (a b c : Fin 4) :
    intToR R (quatMulInt a b c) = quatMulTable R a b c := by
  have h4 : ∀ n : Nat, n < 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := fun n h => by omega
  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩; rcases c with ⟨cv, hcv⟩
  rcases h4 av hav with rfl | rfl | rfl | rfl <;>
  rcases h4 bv hbv with rfl | rfl | rfl | rfl <;>
  rcases h4 cv hcv with rfl | rfl | rfl | rfl <;>
  simp [quatMulInt, quatMulTable, intToR_zero, intToR_one, intToR_neg_one]

private theorem quatMulInt_assoc :
    ∀ a b c m : Fin 4,
      intSum (fun r : Fin 4 => quatMulInt a b r * quatMulInt r c m) =
      intSum (fun s : Fin 4 => quatMulInt b c s * quatMulInt a s m) := by decide

private theorem quatMulInt_one_mul :
    ∀ j k : Fin 4,
      intSum (fun i : Fin 4 => (if i.1 = 0 then (1 : Int) else 0) * quatMulInt i j k) =
      if j = k then 1 else 0 := by decide

private def quatMulIdx (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, 0 => ⟨0, by omega⟩ | 0, 1 => ⟨1, by omega⟩ | 0, 2 => ⟨2, by omega⟩ | 0, 3 => ⟨3, by omega⟩
  | 1, 0 => ⟨1, by omega⟩ | 1, 1 => ⟨0, by omega⟩ | 1, 2 => ⟨3, by omega⟩ | 1, 3 => ⟨2, by omega⟩
  | 2, 0 => ⟨2, by omega⟩ | 2, 1 => ⟨3, by omega⟩ | 2, 2 => ⟨0, by omega⟩ | 2, 3 => ⟨1, by omega⟩
  | _, 0 => ⟨3, by omega⟩ | _, 1 => ⟨2, by omega⟩ | _, 2 => ⟨1, by omega⟩ | _, _ => ⟨0, by omega⟩

private def quatMulSgn (a b : Fin 4) : Int :=
  match a.1, b.1 with
  | 1, 1 => -1 | 1, 3 => -1 | 2, 1 => -1 | 2, 2 => -1 | 3, 2 => -1 | 3, 3 => -1
  | _, _ => 1

private def quatConjSgn (b : Fin 4) : Int :=
  if b.1 = 0 then 1 else -1

private theorem quatMulInt_eq_idx_sgn :
    ∀ a b c : Fin 4, quatMulInt a b c = if quatMulIdx a b = c then quatMulSgn a b else 0 := by decide

private theorem quatMulInt_mul_one :
    ∀ i k : Fin 4,
      intSum (fun j : Fin 4 => (if j.1 = 0 then (1 : Int) else 0) * quatMulInt i j k) =
      if i = k then 1 else 0 := by decide

private def quatAlg (R : RingHalf) : SuperAlg R where
  dim := 4
  deg _ := false
  unit i := if i.1 = 0 then R.one else R.zero
  mul := quatMulTable R
  unit_even _ _ := rfl
  mul_graded _ _ _ _ := rfl
  mul_assoc a b c m := by
    have hL : rSum R (fun r => R.mul (quatMulTable R a b r) (quatMulTable R r c m)) =
        intToR R (intSum (fun r : Fin 4 => quatMulInt a b r * quatMulInt r c m)) := by
      rw [intToR_sum]
      exact rSum_congr R (fun r => by rw [intToR_mul, intToR_quatMulInt, intToR_quatMulInt])
    have hR : rSum R (fun s => R.mul (quatMulTable R b c s) (quatMulTable R a s m)) =
        intToR R (intSum (fun s : Fin 4 => quatMulInt b c s * quatMulInt a s m)) := by
      rw [intToR_sum]
      exact rSum_congr R (fun s => by rw [intToR_mul, intToR_quatMulInt, intToR_quatMulInt])
    rw [hL, hR, quatMulInt_assoc a b c m]
  one_mul j k := by
    have hL : rSum R (fun i : Fin 4 => R.mul (if i.1 = 0 then R.one else R.zero) (quatMulTable R i j k)) =
        intToR R (intSum (fun i : Fin 4 => (if i.1 = 0 then (1 : Int) else 0) * quatMulInt i j k)) := by
      rw [intToR_sum]
      apply rSum_congr R; intro i
      rw [intToR_mul, intToR_quatMulInt]
      cases Decidable.em (i.1 = 0) with
      | inl h => simp [h, intToR, natToR, R.zero_add]
      | inr h => simp [h, intToR, natToR]
    rw [hL, quatMulInt_one_mul j k]
    cases Decidable.em (j = k) with
    | inl h => simp [h, intToR, natToR, R.zero_add]
    | inr h => simp [h, intToR, natToR]
  mul_one i k := by
    have hL : rSum R (fun j : Fin 4 => R.mul (if j.1 = 0 then R.one else R.zero) (quatMulTable R i j k)) =
        intToR R (intSum (fun j : Fin 4 => (if j.1 = 0 then (1 : Int) else 0) * quatMulInt i j k)) := by
      rw [intToR_sum]
      apply rSum_congr R; intro j
      rw [intToR_mul, intToR_quatMulInt]
      cases Decidable.em (j.1 = 0) with
      | inl h => simp [h, intToR, natToR, R.zero_add]
      | inr h => simp [h, intToR, natToR]
    rw [hL, quatMulInt_mul_one i k]
    cases Decidable.em (i = k) with
    | inl h => simp [h, intToR, natToR, R.zero_add]
    | inr h => simp [h, intToR, natToR]

private theorem isQuatAlg_self (R : RingHalf) : IsQuatAlg (quatAlg R) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private theorem quatSpecIso {R : RingHalf} {Q : SuperAlg R}
    (h : IsQuatAlg Q) : Nonempty (SuperAlgIso Q (quatAlg R)) := by
  rcases h with ⟨hdim, hdeg, hunit, hmul⟩
  exact ⟨permIso Q (quatAlg R)
    (fun i => ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdim⟩) (fun j => ⟨j.1, Nat.lt_of_lt_of_eq j.2 hdim.symm⟩)
    (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
    (fun _ => R.one) (fun _ => R.one_mul R.one)
    (fun i => (hdeg i).symm)
    (fun i => by rw [r_mul_one, hunit i]; rfl)
    (fun a b c => by
      rw [r_mul_one, R.one_mul, R.one_mul]
      change Q.mul a b c = quatMulTable R ⟨a.1, Nat.lt_of_lt_of_eq a.2 hdim⟩
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 hdim⟩ ⟨c.1, Nat.lt_of_lt_of_eq c.2 hdim⟩
      rw [fin_cast_eq_rec hdim, fin_cast_eq_rec hdim, fin_cast_eq_rec hdim]; exact hmul a b c)⟩

-- Integer structure constants for Cl_{1,0}, Cl_{0,1}, M_{1|1}, and Koszul tensor products
private def koszulInt (p q : Bool) : Int := if p && q then -1 else 1

private theorem intToR_koszul (R : RingHalf) (p q : Bool) :
    intToR R (koszulInt p q) = koszulSign R p q := by
  cases p <;> cases q <;> simp [koszulInt, koszulSign, intToR_one, intToR_neg_one]

private def clPlusMulInt (i j k : Fin 2) : Int :=
  if (i.1 + j.1) % 2 = k.1 then 1 else 0

private def clMinusMulInt (i j k : Fin 2) : Int :=
  if (i.1 + j.1) % 2 = k.1 then (if i.1 = 1 ∧ j.1 = 1 then -1 else 1) else 0

private def cl11MulInt (p q s : Fin 4) : Int :=
  let pa : Fin 2 := ⟨p.1 / 2, by omega⟩
  let pb : Fin 2 := ⟨p.1 % 2, by omega⟩
  let qa : Fin 2 := ⟨q.1 / 2, by omega⟩
  let qb : Fin 2 := ⟨q.1 % 2, by omega⟩
  let sa : Fin 2 := ⟨s.1 / 2, by omega⟩
  let sb : Fin 2 := ⟨s.1 % 2, by omega⟩
  koszulInt (pb.1 == 1) (qa.1 == 1) * (clPlusMulInt pa qa sa * clMinusMulInt pb qb sb)

private def mat11MulInt (a b c : Fin 4) : Int :=
  if a.1 % 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ b.1 % 2 = c.1 % 2 then 1 else 0

private theorem intToR_cl11Mul (R : RingHalf) (p q s : Fin 4) :
    intToR R (cl11MulInt p q s) = (gradedTensor (clPlus R) (clMinus R)).mul p q s := by
  change intToR R (cl11MulInt p q s) = gradedTensorMul (clPlus R) (clMinus R) p q s
  unfold cl11MulInt gradedTensorMul
  dsimp only [clPlus, clMinus]
  rw [intToR_mul, intToR_mul, intToR_koszul]
  congr 1
  congr 1
  · unfold clPlusMulInt
    dsimp only [fstFin]
    split <;> simp [*, intToR_zero, intToR_one]
  · unfold clMinusMulInt
    dsimp only [sndFin]
    cases Decidable.em ((p.1 % 2 + q.1 % 2) % 2 = s.1 % 2) with
    | inl h =>
      simp only [h, ↓reduceIte]
      cases Decidable.em (p.1 % 2 = 1 ∧ q.1 % 2 = 1) with
      | inl h1 => simp only [h1]; exact intToR_neg_one R
      | inr h1 => simp only [h1, ↓reduceIte]; exact intToR_one R
    | inr h =>
      simp only [h, ↓reduceIte]; exact intToR_zero R

private theorem intToR_mat11Mul (R : RingHalf) (a b c : Fin 4) :
    intToR R (mat11MulInt a b c) = (matSuper R 1 1).mul a b c := by
  change intToR R (mat11MulInt a b c) = matSuperMul R 1 1 a b c
  unfold mat11MulInt
  rw [matSuperMul_pos R 1 1 (by omega)]
  have heq : (a.1 % 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ b.1 % 2 = c.1 % 2) ↔
      (sndFin (m := 1 + 1) (n := 1 + 1) (by omega) a = fstFin (m := 1 + 1) (n := 1 + 1) (by omega) b ∧
       fstFin (m := 1 + 1) (n := 1 + 1) (by omega) a = fstFin (m := 1 + 1) (n := 1 + 1) (by omega) c ∧
       sndFin (m := 1 + 1) (n := 1 + 1) (by omega) b = sndFin (m := 1 + 1) (n := 1 + 1) (by omega) c) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2, congrArg Fin.val h3⟩
  cases Decidable.em (a.1 % 2 = b.1 / 2 ∧ a.1 / 2 = c.1 / 2 ∧ b.1 % 2 = c.1 % 2) with
  | inl hc =>
    rw [if_pos hc, if_pos (heq.mp hc)]
    exact intToR_one R
  | inr hc =>
    rw [if_neg hc, if_neg (fun h => hc (heq.mpr h))]
    exact intToR_zero R

private def cl11ToMatInt (i j : Fin 4) : Int :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 3 => 1
  | 1, 1 => 1 | 1, 2 => -1
  | 2, 1 => 1 | 2, 2 => 1
  | 3, 0 => -1 | 3, 3 => 1
  | _, _ => 0

private def cl11InvMatInt (i j : Fin 4) : Int :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, 3 => -1
  | 1, 1 => 1 | 1, 2 => 1
  | 2, 1 => -1 | 2, 2 => 1
  | 3, 0 => 1 | 3, 3 => 1
  | _, _ => 0

private theorem cl11ToMat_graded_int :
    ∀ i k : Fin 4, cl11ToMatInt i k ≠ 0 →
      matSuperDeg 1 1 k = xor (decide (i.1 / 2 = 1)) (decide (i.1 % 2 = 1)) := by decide

private theorem cl11InvMat_graded_int :
    ∀ i k : Fin 4, cl11InvMatInt i k ≠ 0 →
      xor (decide (k.1 / 2 = 1)) (decide (k.1 % 2 = 1)) = matSuperDeg 1 1 i := by decide

private theorem cl11ToMat_unit_int :
    ∀ k : Fin 4,
      intSum (fun i : Fin 4 => (if i.1 = 0 then (1 : Int) else 0) * cl11ToMatInt i k) =
      if k.1 / 2 = k.1 % 2 then 1 else 0 := by decide

private theorem cl11ToMat_mul_int :
    ∀ i j m : Fin 4,
      intSum (fun k : Fin 4 => cl11MulInt i j k * cl11ToMatInt k m) =
      intSum (fun p : Fin 4 => intSum (fun q : Fin 4 => (cl11ToMatInt i p * cl11ToMatInt j q) * mat11MulInt p q m)) := by
  decide

private theorem cl11ToMat_left_inv_int :
    ∀ i j : Fin 4,
      intSum (fun k : Fin 4 => cl11ToMatInt i k * cl11InvMatInt k j) =
      if i = j then 2 else 0 := by decide

private theorem cl11ToMat_right_inv_int :
    ∀ i j : Fin 4,
      intSum (fun k : Fin 4 => cl11InvMatInt i k * cl11ToMatInt k j) =
      if i = j then 2 else 0 := by decide

private theorem cl11Deg_eq (R : RingHalf) (i : Fin 4) :
    (gradedTensor (clPlus R) (clMinus R)).deg i = xor (decide (i.1 / 2 = 1)) (decide (i.1 % 2 = 1)) := by
  have h4 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
  rcases i with ⟨iv, hiv⟩
  rcases h4 with rfl | rfl | rfl | rfl <;> rfl

private def cl11Mat11Iso (R : RingHalf) :
    SuperAlgIso (gradedTensor (clPlus R) (clMinus R)) (matSuper R 1 1) :=
  isoOfMatInv
    { mat := fun i k => intToR R (cl11ToMatInt i k)
      graded := fun i k h => by
        have hnz : cl11ToMatInt i k ≠ 0 := fun hz => h (by rw [hz]; rfl)
        rw [cl11Deg_eq R i]
        exact cl11ToMat_graded_int i k hnz
      map_unit := fun (k : Fin 4) => by
        have hL : rSum R (fun i : Fin 4 => R.mul ((gradedTensor (clPlus R) (clMinus R)).unit i) (intToR R (cl11ToMatInt i k))) =
            intToR R (intSum (fun i : Fin 4 => (if i.1 = 0 then (1 : Int) else 0) * cl11ToMatInt i k)) := by
          rw [intToR_sum]
          apply rSum_congr R; intro i
          rw [intToR_mul]
          congr 1
          change gradedTensorUnit (clPlus R) (clMinus R) i = _
          unfold gradedTensorUnit
          dsimp only [clPlus, clMinus, fstFin, sndFin]
          have h4 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
          rcases i with ⟨iv, hiv⟩
          rcases h4 with rfl | rfl | rfl | rfl <;>
            simp [intToR_zero, intToR_one, R.one_mul, r_mul_zero, r_zero_mul]
        change rSum R (fun i : Fin 4 => R.mul ((gradedTensor (clPlus R) (clMinus R)).unit i) (intToR R (cl11ToMatInt i k))) =
          matSuperUnit R 1 1 k
        rw [hL, cl11ToMat_unit_int k]
        have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
        rcases k with ⟨kv, hkv⟩
        rcases h4 with rfl | rfl | rfl | rfl <;>
          simp [matSuperUnit, fstFin, sndFin, intToR_zero, intToR_one]
      map_mul := fun (i j m : Fin 4) => by
        have hL : rSum R (fun k : Fin 4 => R.mul ((gradedTensor (clPlus R) (clMinus R)).mul i j k) (intToR R (cl11ToMatInt k m))) =
            intToR R (intSum (fun k : Fin 4 => cl11MulInt i j k * cl11ToMatInt k m)) := by
          rw [intToR_sum]
          exact rSum_congr R (fun k => by rw [intToR_mul, intToR_cl11Mul])
        have hR : rSum R (fun p : Fin 4 => rSum R (fun q : Fin 4 =>
              R.mul (R.mul (intToR R (cl11ToMatInt i p)) (intToR R (cl11ToMatInt j q))) ((matSuper R 1 1).mul p q m))) =
            intToR R (intSum (fun p : Fin 4 => intSum (fun q : Fin 4 => (cl11ToMatInt i p * cl11ToMatInt j q) * mat11MulInt p q m))) := by
          rw [intToR_sum]
          apply rSum_congr R; intro p
          rw [intToR_sum]
          exact rSum_congr R (fun q => by rw [intToR_mul, intToR_mul, intToR_mat11Mul])
        change rSum R (fun k : Fin 4 => R.mul ((gradedTensor (clPlus R) (clMinus R)).mul i j k) (intToR R (cl11ToMatInt k m))) =
          rSum R (fun p : Fin 4 => rSum R (fun q : Fin 4 =>
            R.mul (R.mul (intToR R (cl11ToMatInt i p)) (intToR R (cl11ToMatInt j q))) ((matSuper R 1 1).mul p q m)))
        rw [hL, hR, cl11ToMat_mul_int i j m] }
    (fun i k => R.mul R.half (intToR R (cl11InvMatInt i k)))
    (fun i k h => by
      have hnz : cl11InvMatInt i k ≠ 0 := fun hz => h (by rw [hz]; exact r_mul_zero R R.half)
      rw [cl11Deg_eq R k]
      exact cl11InvMat_graded_int i k hnz)
    (fun (i j : Fin 4) => by
      unfold compMat
      have hL : rSum R (fun k : Fin 4 => R.mul (intToR R (cl11ToMatInt i k)) (R.mul R.half (intToR R (cl11InvMatInt k j)))) =
          R.mul (intToR R (intSum (fun k : Fin 4 => cl11ToMatInt i k * cl11InvMatInt k j))) R.half := by
        rw [intToR_sum, rSum_mul_right R R.half]
        apply rSum_congr R; intro k
        rw [intToR_mul, R.mul_comm R.half, ← R.mul_assoc]
      change rSum R (fun k : Fin 4 => R.mul (intToR R (cl11ToMatInt i k)) (R.mul R.half (intToR R (cl11InvMatInt k j)))) =
        if i = j then R.one else R.zero
      rw [hL, cl11ToMat_left_inv_int i j]
      cases Decidable.em (i = j) with
      | inl h =>
        rw [if_pos h, if_pos h]
        change R.mul (R.add (R.add R.zero R.one) R.one) R.half = R.one
        rw [R.zero_add, r_mul_two_half]
      | inr h =>
        rw [if_neg h, if_neg h]
        exact r_zero_mul R R.half)
    (fun (i j : Fin 4) => by
      unfold compMat
      have hL : rSum R (fun k : Fin 4 => R.mul (R.mul R.half (intToR R (cl11InvMatInt i k))) (intToR R (cl11ToMatInt k j))) =
          R.mul (intToR R (intSum (fun k : Fin 4 => cl11InvMatInt i k * cl11ToMatInt k j))) R.half := by
        rw [intToR_sum, rSum_mul_right R R.half]
        apply rSum_congr R; intro k
        rw [intToR_mul, R.mul_comm R.half, R.mul_assoc, R.mul_comm R.half, ← R.mul_assoc]
      change rSum R (fun k : Fin 4 => R.mul (R.mul R.half (intToR R (cl11InvMatInt i k))) (intToR R (cl11ToMatInt k j))) =
        if i = j then R.one else R.zero
      rw [hL, cl11ToMat_right_inv_int i j]
      cases Decidable.em (i = j) with
      | inl h =>
        rw [if_pos h, if_pos h]
        change R.mul (R.add (R.add R.zero R.one) R.one) R.half = R.one
        rw [R.zero_add, r_mul_two_half]
      | inr h =>
        rw [if_neg h, if_neg h]
        exact r_zero_mul R R.half)

-- Period-4 isomorphism: Cl_{0,1}^{⊠ 4} ≃ H ⊠ (Cl_{1,0} ⊠ Cl_{0,1}) ≃ H ⊠ M_{1|1}
private def cl2MulInt (p q s : Fin 4) : Int :=
  let pa : Fin 2 := ⟨p.1 / 2, by omega⟩
  let pb : Fin 2 := ⟨p.1 % 2, by omega⟩
  let qa : Fin 2 := ⟨q.1 / 2, by omega⟩
  let qb : Fin 2 := ⟨q.1 % 2, by omega⟩
  let sa : Fin 2 := ⟨s.1 / 2, by omega⟩
  let sb : Fin 2 := ⟨s.1 % 2, by omega⟩
  koszulInt (pb.1 == 1) (qa.1 == 1) * (clMinusMulInt pa qa sa * clMinusMulInt pb qb sb)

private def cl2Deg (p : Fin 4) : Bool :=
  xor (p.1 / 2 == 1) (p.1 % 2 == 1)

private def cl4MulInt (p q s : Fin 16) : Int :=
  let pa : Fin 4 := ⟨p.1 / 4, by omega⟩
  let pb : Fin 4 := ⟨p.1 % 4, by omega⟩
  let qa : Fin 4 := ⟨q.1 / 4, by omega⟩
  let qb : Fin 4 := ⟨q.1 % 4, by omega⟩
  let sa : Fin 4 := ⟨s.1 / 4, by omega⟩
  let sb : Fin 4 := ⟨s.1 % 4, by omega⟩
  koszulInt (cl2Deg pb) (cl2Deg qa) * (cl2MulInt pa qa sa * cl2MulInt pb qb sb)

private def hC11MulInt (p q s : Fin 16) : Int :=
  let pa : Fin 4 := ⟨p.1 / 4, by omega⟩
  let pb : Fin 4 := ⟨p.1 % 4, by omega⟩
  let qa : Fin 4 := ⟨q.1 / 4, by omega⟩
  let qb : Fin 4 := ⟨q.1 % 4, by omega⟩
  let sa : Fin 4 := ⟨s.1 / 4, by omega⟩
  let sb : Fin 4 := ⟨s.1 % 4, by omega⟩
  quatMulInt pa qa sa * cl11MulInt pb qb sb

private def cl4Perm (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨14, by omega⟩ | 3 => ⟨15, by omega⟩
  | 4 => ⟨10, by omega⟩ | 5 => ⟨11, by omega⟩ | 6 => ⟨4, by omega⟩ | 7 => ⟨5, by omega⟩
  | 8 => ⟨6, by omega⟩ | 9 => ⟨7, by omega⟩ | 10 => ⟨8, by omega⟩ | 11 => ⟨9, by omega⟩
  | 12 => ⟨12, by omega⟩ | 13 => ⟨13, by omega⟩ | 14 => ⟨2, by omega⟩ | _ => ⟨3, by omega⟩

private def cl4Inv (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨14, by omega⟩ | 3 => ⟨15, by omega⟩
  | 4 => ⟨6, by omega⟩ | 5 => ⟨7, by omega⟩ | 6 => ⟨8, by omega⟩ | 7 => ⟨9, by omega⟩
  | 8 => ⟨10, by omega⟩ | 9 => ⟨11, by omega⟩ | 10 => ⟨4, by omega⟩ | 11 => ⟨5, by omega⟩
  | 12 => ⟨12, by omega⟩ | 13 => ⟨13, by omega⟩ | 14 => ⟨2, by omega⟩ | _ => ⟨3, by omega⟩

private def cl4SgnInt (i : Fin 16) : Int :=
  match i.1 with
  | 10 => -1 | 11 => -1 | 14 => -1 | 15 => -1
  | _ => 1

private theorem cl4Perm_inv : ∀ y : Fin 16, cl4Perm (cl4Inv y) = y := by decide
private theorem cl4Inv_perm : ∀ x : Fin 16, cl4Inv (cl4Perm x) = x := by decide
private theorem cl4Sgn_sq : ∀ x : Fin 16, cl4SgnInt x * cl4SgnInt x = 1 := by decide
private theorem cl4Perm_deg : ∀ x : Fin 16,
    xor ((cl4Perm x).1 % 4 / 2 == 1) ((cl4Perm x).1 % 4 % 2 == 1) =
    xor (cl2Deg ⟨x.1 / 4, by omega⟩) (cl2Deg ⟨x.1 % 4, by omega⟩) := by decide
private theorem cl4Perm_unit : ∀ x : Fin 16,
    (if x.1 = 0 then (1 : Int) else 0) * cl4SgnInt x =
    if (cl4Perm x).1 = 0 then 1 else 0 := by decide
private def cl2MulIdx (p q : Fin 4) : Fin 4 :=
  ⟨((p.1 / 2 + q.1 / 2) % 2) * 2 + (p.1 % 2 + q.1 % 2) % 2, by omega⟩

private def cl2MulSgn (p q : Fin 4) : Int :=
  koszulInt (p.1 % 2 == 1) (q.1 / 2 == 1) *
    (if p.1 / 2 = 1 ∧ q.1 / 2 = 1 then -1 else 1) *
    (if p.1 % 2 = 1 ∧ q.1 % 2 = 1 then -1 else 1)

private theorem cl2MulInt_eq : ∀ p q s : Fin 4,
    cl2MulInt p q s = if cl2MulIdx p q = s then cl2MulSgn p q else 0 := by decide

private def cl4MulIdx (p q : Fin 16) : Fin 16 :=
  let pa : Fin 4 := ⟨p.1 / 4, by omega⟩
  let pb : Fin 4 := ⟨p.1 % 4, by omega⟩
  let qa : Fin 4 := ⟨q.1 / 4, by omega⟩
  let qb : Fin 4 := ⟨q.1 % 4, by omega⟩
  pairFin (cl2MulIdx pa qa) (cl2MulIdx pb qb)

private def cl4MulSgn (p q : Fin 16) : Int :=
  let pa : Fin 4 := ⟨p.1 / 4, by omega⟩
  let pb : Fin 4 := ⟨p.1 % 4, by omega⟩
  let qa : Fin 4 := ⟨q.1 / 4, by omega⟩
  let qb : Fin 4 := ⟨q.1 % 4, by omega⟩
  koszulInt (cl2Deg pb) (cl2Deg qa) * (cl2MulSgn pa qa * cl2MulSgn pb qb)

private theorem cl4MulInt_eq (p q s : Fin 16) :
    cl4MulInt p q s = if cl4MulIdx p q = s then cl4MulSgn p q else 0 := by
  unfold cl4MulInt cl4MulIdx cl4MulSgn
  dsimp only
  rw [cl2MulInt_eq, cl2MulInt_eq]
  have h4 : (0 : Nat) < 4 := by omega
  cases Decidable.em (pairFin (cl2MulIdx ⟨p.1 / 4, by omega⟩ ⟨q.1 / 4, by omega⟩)
                              (cl2MulIdx ⟨p.1 % 4, by omega⟩ ⟨q.1 % 4, by omega⟩) = s) with
  | inl hs =>
    have ha : cl2MulIdx ⟨p.1 / 4, by omega⟩ ⟨q.1 / 4, by omega⟩ = ⟨s.1 / 4, by omega⟩ := by
      have := congrArg (fstFin h4) hs; rw [fstFin_pair h4] at this; exact this
    have hb : cl2MulIdx ⟨p.1 % 4, by omega⟩ ⟨q.1 % 4, by omega⟩ = ⟨s.1 % 4, by omega⟩ := by
      have := congrArg (sndFin h4) hs; rw [sndFin_pair h4] at this; exact this
    rw [if_pos hs, if_pos ha, if_pos hb]
  | inr hs =>
    rw [if_neg hs]
    cases Decidable.em (cl2MulIdx ⟨p.1 / 4, by omega⟩ ⟨q.1 / 4, by omega⟩ = ⟨s.1 / 4, by omega⟩) with
    | inl ha =>
      have hnb : cl2MulIdx ⟨p.1 % 4, by omega⟩ ⟨q.1 % 4, by omega⟩ ≠ ⟨s.1 % 4, by omega⟩ := fun hb => hs (by
        have hsp : pairFin (⟨s.1 / 4, by omega⟩ : Fin 4) (⟨s.1 % 4, by omega⟩ : Fin 4) = s := pairFin_fst_snd (m := 4) (n := 4) h4 s
        rw [ha, hb, hsp])
      rw [if_pos ha, if_neg hnb]; simp
    | inr ha =>
      rw [if_neg ha]; simp

private def cl11MulIdx (p q : Fin 4) : Fin 4 :=
  ⟨((p.1 / 2 + q.1 / 2) % 2) * 2 + (p.1 % 2 + q.1 % 2) % 2, by omega⟩

private def cl11MulSgn (p q : Fin 4) : Int :=
  koszulInt (p.1 % 2 == 1) (q.1 / 2 == 1) * (if p.1 % 2 = 1 ∧ q.1 % 2 = 1 then -1 else 1)

private theorem cl11MulInt_eq : ∀ p q s : Fin 4,
    cl11MulInt p q s = if cl11MulIdx p q = s then cl11MulSgn p q else 0 := by decide

private def hC11MulIdx (p q : Fin 16) : Fin 16 :=
  pairFin (quatMulIdx ⟨p.1 / 4, by omega⟩ ⟨q.1 / 4, by omega⟩)
          (cl11MulIdx ⟨p.1 % 4, by omega⟩ ⟨q.1 % 4, by omega⟩)

private def hC11MulSgn (p q : Fin 16) : Int :=
  quatMulSgn ⟨p.1 / 4, by omega⟩ ⟨q.1 / 4, by omega⟩ *
  cl11MulSgn ⟨p.1 % 4, by omega⟩ ⟨q.1 % 4, by omega⟩

private theorem cl4Perm_mulIdx : ∀ i j : Fin 16,
    cl4Perm (cl4MulIdx i j) = hC11MulIdx (cl4Perm i) (cl4Perm j) := by decide

private theorem cl4Perm_mulSgn : ∀ i j : Fin 16,
    cl4MulSgn i j * cl4SgnInt (cl4MulIdx i j) =
    (cl4SgnInt i * cl4SgnInt j) * hC11MulSgn (cl4Perm i) (cl4Perm j) := by decide

private theorem cl4Perm_mul (i j k : Fin 16) :
    cl4MulInt i j k * cl4SgnInt k =
    (cl4SgnInt i * cl4SgnInt j) * hC11MulInt (cl4Perm i) (cl4Perm j) (cl4Perm k) := by
  rw [cl4MulInt_eq]
  have hh : hC11MulInt (cl4Perm i) (cl4Perm j) (cl4Perm k) =
      if hC11MulIdx (cl4Perm i) (cl4Perm j) = cl4Perm k then hC11MulSgn (cl4Perm i) (cl4Perm j) else 0 := by
    unfold hC11MulInt hC11MulIdx hC11MulSgn
    dsimp only
    rw [quatMulInt_eq_idx_sgn, cl11MulInt_eq]
    have h4 : (0 : Nat) < 4 := by omega
    cases Decidable.em (pairFin (quatMulIdx ⟨(cl4Perm i).1 / 4, by omega⟩ ⟨(cl4Perm j).1 / 4, by omega⟩)
                                (cl11MulIdx ⟨(cl4Perm i).1 % 4, by omega⟩ ⟨(cl4Perm j).1 % 4, by omega⟩) = cl4Perm k) with
    | inl hs =>
      have ha : quatMulIdx ⟨(cl4Perm i).1 / 4, by omega⟩ ⟨(cl4Perm j).1 / 4, by omega⟩ = ⟨(cl4Perm k).1 / 4, by omega⟩ := by
        have := congrArg (fstFin h4) hs; rw [fstFin_pair h4] at this; exact this
      have hb : cl11MulIdx ⟨(cl4Perm i).1 % 4, by omega⟩ ⟨(cl4Perm j).1 % 4, by omega⟩ = ⟨(cl4Perm k).1 % 4, by omega⟩ := by
        have := congrArg (sndFin h4) hs; rw [sndFin_pair h4] at this; exact this
      rw [if_pos hs, if_pos ha, if_pos hb]
    | inr hs =>
      rw [if_neg hs]
      cases Decidable.em (quatMulIdx ⟨(cl4Perm i).1 / 4, by omega⟩ ⟨(cl4Perm j).1 / 4, by omega⟩ = ⟨(cl4Perm k).1 / 4, by omega⟩) with
      | inl ha =>
        have hnb : cl11MulIdx ⟨(cl4Perm i).1 % 4, by omega⟩ ⟨(cl4Perm j).1 % 4, by omega⟩ ≠ ⟨(cl4Perm k).1 % 4, by omega⟩ := fun hb => hs (by
          have hsp : pairFin (⟨(cl4Perm k).1 / 4, by omega⟩ : Fin 4) (⟨(cl4Perm k).1 % 4, by omega⟩ : Fin 4) = cl4Perm k := pairFin_fst_snd (m := 4) (n := 4) h4 (cl4Perm k)
          rw [ha, hb, hsp])
        rw [if_pos ha, if_neg hnb]; simp
      | inr ha =>
        rw [if_neg ha]; simp
  rw [hh, ← cl4Perm_mulIdx i j]
  cases Decidable.em (cl4MulIdx i j = k) with
  | inl hk =>
    rw [if_pos hk, hk, if_pos rfl, ← hk]
    exact cl4Perm_mulSgn i j
  | inr hk =>
    have hnp : cl4Perm (cl4MulIdx i j) ≠ cl4Perm k := fun h => hk (by
      have := congrArg cl4Inv h; rw [cl4Inv_perm, cl4Inv_perm] at this; exact this)
    rw [if_neg hk, if_neg hnp]; simp

private theorem intToR_cl2Mul (R : RingHalf) (p q s : Fin 4) :
    intToR R (cl2MulInt p q s) = (gradedTensor (clMinus R) (clMinus R)).mul p q s := by
  change intToR R (cl2MulInt p q s) = gradedTensorMul (clMinus R) (clMinus R) p q s
  unfold cl2MulInt gradedTensorMul
  dsimp only [clMinus]
  rw [intToR_mul, intToR_mul, intToR_koszul]
  congr 1
  congr 1
  · unfold clMinusMulInt
    dsimp only [fstFin]
    cases Decidable.em ((p.1 / 2 + q.1 / 2) % 2 = s.1 / 2) with
    | inl h =>
      simp only [h, ↓reduceIte]
      cases Decidable.em (p.1 / 2 = 1 ∧ q.1 / 2 = 1) with
      | inl h1 => simp only [h1]; exact intToR_neg_one R
      | inr h1 => simp only [h1, ↓reduceIte]; exact intToR_one R
    | inr h => simp only [h, ↓reduceIte]; exact intToR_zero R
  · unfold clMinusMulInt
    dsimp only [sndFin]
    cases Decidable.em ((p.1 % 2 + q.1 % 2) % 2 = s.1 % 2) with
    | inl h =>
      simp only [h, ↓reduceIte]
      cases Decidable.em (p.1 % 2 = 1 ∧ q.1 % 2 = 1) with
      | inl h1 => simp only [h1]; exact intToR_neg_one R
      | inr h1 => simp only [h1, ↓reduceIte]; exact intToR_one R
    | inr h => simp only [h, ↓reduceIte]; exact intToR_zero R

private theorem intToR_cl4Mul (R : RingHalf) (p q s : Fin 16) :
    intToR R (cl4MulInt p q s) =
    (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R))).mul p q s := by
  change intToR R (cl4MulInt p q s) =
    gradedTensorMul (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)) p q s
  unfold cl4MulInt gradedTensorMul
  dsimp only [gradedTensor]
  rw [intToR_mul, intToR_mul, intToR_koszul, intToR_cl2Mul, intToR_cl2Mul]
  rfl

private theorem intToR_hC11Mul (R : RingHalf) (p q s : Fin 16) :
    intToR R (hC11MulInt p q s) =
    (gradedTensor (quatAlg R) (gradedTensor (clPlus R) (clMinus R))).mul p q s := by
  have h4 : (0 : Nat) < 4 := by omega
  have hm := gradedTensorMul_pos (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) h4 p q s
  change intToR R (hC11MulInt p q s) =
    gradedTensorMul (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) p q s
  rw [hm]
  unfold hC11MulInt
  let p1 : Fin 4 := ⟨p.1 / 4, by omega⟩
  let q1 : Fin 4 := ⟨q.1 / 4, by omega⟩
  let s1 : Fin 4 := ⟨s.1 / 4, by omega⟩
  let p2 : Fin 4 := ⟨p.1 % 4, by omega⟩
  let q2 : Fin 4 := ⟨q.1 % 4, by omega⟩
  let s2 : Fin 4 := ⟨s.1 % 4, by omega⟩
  change intToR R (quatMulInt p1 q1 s1 * cl11MulInt p2 q2 s2) =
    R.mul (koszulSign R ((gradedTensor (clPlus R) (clMinus R)).deg p2) false)
      (R.mul (quatMulTable R p1 q1 s1) ((gradedTensor (clPlus R) (clMinus R)).mul p2 q2 s2))
  rw [koszul_false_right, R.one_mul, intToR_mul, intToR_quatMulInt, intToR_cl11Mul]

private def cl4QuatC11Iso (R : RingHalf) :
    SuperAlgIso
      (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
      (gradedTensor (quatAlg R) (gradedTensor (clPlus R) (clMinus R))) :=
  permIso _ _ cl4Perm cl4Inv cl4Perm_inv cl4Inv_perm
    (fun x => intToR R (cl4SgnInt x))
    (fun x => by
      rw [← intToR_mul, cl4Sgn_sq x]
      simp [intToR, natToR, R.zero_add])
    (fun (x : Fin 16) => by
      have h4 : (0 : Nat) < 4 := by omega
      have h2 : (0 : Nat) < 2 := by omega
      let xp : Fin 4 := ⟨(cl4Perm x).1 % 4, by omega⟩
      let x1 : Fin 4 := ⟨x.1 / 4, by omega⟩
      let x2 : Fin 4 := ⟨x.1 % 4, by omega⟩
      have hd1 := gradedTensorDeg_pos (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) h4 (cl4Perm x)
      have hd2 := gradedTensorDeg_pos (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)) h4 x
      change gradedTensorDeg (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) (cl4Perm x) =
        gradedTensorDeg (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)) x
      rw [hd1, hd2]
      have hd3 := gradedTensorDeg_pos (clPlus R) (clMinus R) h2 xp
      have hd4 := gradedTensorDeg_pos (clMinus R) (clMinus R) h2 x1
      have hd5 := gradedTensorDeg_pos (clMinus R) (clMinus R) h2 x2
      change xor false (gradedTensorDeg (clPlus R) (clMinus R) xp) =
        xor (gradedTensorDeg (clMinus R) (clMinus R) x1) (gradedTensorDeg (clMinus R) (clMinus R) x2)
      rw [hd3, hd4, hd5, Bool.false_xor]
      exact cl4Perm_deg x)
    (fun (x : Fin 16) => by
      have h4 : (0 : Nat) < 4 := by omega
      have h2 : (0 : Nat) < 2 := by omega
      have hu1 : (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R))).unit x =
          intToR R (if x.1 = 0 then 1 else 0) := by
        let x1 : Fin 4 := ⟨x.1 / 4, by omega⟩
        let x2 : Fin 4 := ⟨x.1 % 4, by omega⟩
        have h1 := gradedTensorUnit_pos (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)) h4 x
        change gradedTensorUnit (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)) x = _
        rw [h1]
        have h2u := gradedTensorUnit_pos (clMinus R) (clMinus R) h2 x1
        have h3u := gradedTensorUnit_pos (clMinus R) (clMinus R) h2 x2
        change R.mul (gradedTensorUnit (clMinus R) (clMinus R) x1) (gradedTensorUnit (clMinus R) (clMinus R) x2) = _
        rw [h2u, h3u]
        dsimp only [clMinus, fstFin, sndFin, x1, x2]
        cases Decidable.em (x.1 = 0) with
        | inl h0 => simp [h0, intToR_one, R.one_mul]
        | inr h0 =>
          rw [if_neg h0, intToR_zero]
          have hnz : x.1 / 4 / 2 ≠ 0 ∨ x.1 / 4 % 2 ≠ 0 ∨ x.1 % 4 / 2 ≠ 0 ∨ x.1 % 4 % 2 ≠ 0 := by omega
          rcases hnz with h | h | h | h
          · rw [if_neg h, r_zero_mul, r_zero_mul]
          · rw [if_neg h, r_mul_zero, r_zero_mul]
          · rw [if_neg h, r_zero_mul, r_mul_zero]
          · rw [if_neg h, r_mul_zero, r_mul_zero]
      have hu2 : (gradedTensor (quatAlg R) (gradedTensor (clPlus R) (clMinus R))).unit (cl4Perm x) =
          intToR R (if (cl4Perm x).1 = 0 then 1 else 0) := by
        let xp : Fin 4 := ⟨(cl4Perm x).1 % 4, by omega⟩
        have h1 := gradedTensorUnit_pos (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) h4 (cl4Perm x)
        change gradedTensorUnit (quatAlg R) (gradedTensor (clPlus R) (clMinus R)) (cl4Perm x) = _
        rw [h1]
        have h2u := gradedTensorUnit_pos (clPlus R) (clMinus R) h2 xp
        change R.mul (if (cl4Perm x).1 / 4 = 0 then R.one else R.zero)
                     (gradedTensorUnit (clPlus R) (clMinus R) xp) = _
        rw [h2u]
        dsimp only [clPlus, clMinus, fstFin, sndFin, xp]
        cases Decidable.em ((cl4Perm x).1 = 0) with
        | inl h0 => simp [h0, intToR_one, R.one_mul]
        | inr h0 =>
          rw [if_neg h0, intToR_zero]
          have hnz : (cl4Perm x).1 / 4 ≠ 0 ∨ (cl4Perm x).1 % 4 / 2 ≠ 0 ∨ (cl4Perm x).1 % 4 % 2 ≠ 0 := by omega
          rcases hnz with h | h | h
          · rw [if_neg h, r_zero_mul]
          · rw [if_neg h, r_zero_mul, r_mul_zero]
          · rw [if_neg h, r_mul_zero, r_mul_zero]
      rw [hu1, hu2, ← intToR_mul, cl4Perm_unit x])
    (fun (i j k : Fin 16) => by
      rw [← intToR_cl4Mul, ← intToR_hC11Mul, ← intToR_mul, ← intToR_mul, ← intToR_mul, cl4Perm_mul i j k])

private def cl4QuatMat11Iso (R : RingHalf) :
    SuperAlgIso
      (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
      (gradedTensor (quatAlg R) (matSuper R 1 1)) :=
  isoTrans (cl4QuatC11Iso R) (tensorIso (isoRefl (quatAlg R)) (cl11Mat11Iso R))

-- Quaternion order-2 isomorphism: H ⊠ H ≃ M_{4|0}


private def quatActInt (p q : Fin 16) : Int :=
  let a : Fin 4 := ⟨p.1 / 4, by omega⟩
  let b : Fin 4 := ⟨p.1 % 4, by omega⟩
  let r : Fin 4 := ⟨q.1 / 4, by omega⟩
  let c : Fin 4 := ⟨q.1 % 4, by omega⟩
  let t := quatMulIdx c b
  if quatMulIdx a t = r then quatConjSgn b * quatMulSgn c b * quatMulSgn a t else 0

private theorem quatAct_unit_int :
    ∀ q : Fin 16, quatActInt ⟨0, by omega⟩ q = if q.1 / 4 = q.1 % 4 then 1 else 0 := by decide

private theorem quatMulIdx_assoc :
    ∀ a b c : Fin 4, quatMulIdx (quatMulIdx a b) c = quatMulIdx a (quatMulIdx b c) := by decide

private theorem quatMulIdx_comm :
    ∀ a b : Fin 4, quatMulIdx a b = quatMulIdx b a := by decide

private theorem quatMulSgn_assoc :
    ∀ a b c : Fin 4, quatMulSgn a b * quatMulSgn (quatMulIdx a b) c =
      quatMulSgn b c * quatMulSgn a (quatMulIdx b c) := by decide

private theorem quatConj_anti :
    ∀ b1 b2 : Fin 4, quatConjSgn (quatMulIdx b1 b2) * quatMulSgn b1 b2 =
      quatConjSgn b1 * quatConjSgn b2 * quatMulSgn b2 b1 := by decide

private theorem intSum_ite_eq :
    ∀ {n : Nat} (j : Fin n) (g : Fin n → Int),
      intSum (fun i : Fin n => if i = j then g i else 0) = g j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, g => by
    change intSum (fun i : Fin n => if i.castSucc = j then g i.castSucc else 0) +
      (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then g ⟨n, Nat.lt_succ_self n⟩ else 0) = g j
    cases Decidable.em (j.1 = n) with
    | inl hj =>
      have hjEq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
      have hzero : ∀ {m : Nat} (f : Fin m → Int), (∀ i, f i = 0) → intSum f = 0 := by
        intro m f hf
        induction m with
        | zero => rfl
        | succ m ih => change intSum (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = 0; rw [ih _ (fun i => hf i.castSucc), hf]; rfl
      rw [hzero _ (fun i => if_neg (fun h => by have hv := congrArg Fin.val h; have hi : i.1 < n := i.2; change i.1 = j.1 at hv; omega)), if_pos hjEq, hjEq]
      omega
    | inr hj =>
      let j' : Fin n := ⟨j.1, by omega⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h => hj (congrArg Fin.val h).symm
      have hcongr : ∀ {m : Nat} (f1 f2 : Fin m → Int), (∀ i, f1 i = f2 i) → intSum f1 = intSum f2 := by
        intro m f1 f2 hf
        induction m with
        | zero => rfl
        | succ m ih => change intSum (fun i => f1 i.castSucc) + f1 ⟨m, _⟩ = intSum (fun i => f2 i.castSucc) + f2 ⟨m, _⟩; rw [ih _ _ (fun i => hf i.castSucc), hf]
      rw [hcongr _ (fun i : Fin n => if i = j' then g i.castSucc else 0) (fun i => by
        cases Decidable.em (i = j') with
        | inl hi =>
          have hi' : i.castSucc = j := Fin.ext (show i.1 = j.1 from congrArg Fin.val hi)
          rw [if_pos hi', if_pos hi]
        | inr hi =>
          have hi' : i.castSucc ≠ j := fun h => hi (Fin.ext (show i.1 = j.1 from congrArg Fin.val h))
          rw [if_neg hi', if_neg hi])]
      rw [intSum_ite_eq j' (fun i => g i.castSucc), if_neg hne, Int.add_zero]
      exact congrArg g (Fin.ext rfl)

private theorem quatAct_mul_int (i j m : Fin 16) :
    let ia : Fin 4 := ⟨i.1 / 4, by omega⟩
    let ib : Fin 4 := ⟨i.1 % 4, by omega⟩
    let ja : Fin 4 := ⟨j.1 / 4, by omega⟩
    let jb : Fin 4 := ⟨j.1 % 4, by omega⟩
    let mr : Fin 4 := ⟨m.1 / 4, by omega⟩
    let mc : Fin 4 := ⟨m.1 % 4, by omega⟩
    (quatMulSgn ia ja * quatMulSgn ib jb) *
      quatActInt (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)) m =
    intSum (fun k : Fin 4 => quatActInt i (pairFin mr k) * quatActInt j (pairFin k mc)) := by
  intro ia ib ja jb mr mc
  have h4 : (0 : Nat) < 4 := by omega
  let k0 := quatMulIdx ja (quatMulIdx mc jb)
  have hR : intSum (fun k : Fin 4 => quatActInt i (pairFin mr k) * quatActInt j (pairFin k mc)) =
      quatActInt i (pairFin mr k0) * (quatConjSgn jb * quatMulSgn mc jb * quatMulSgn ja (quatMulIdx mc jb)) := by
    have hcongr : ∀ {n : Nat} (f1 f2 : Fin n → Int), (∀ t, f1 t = f2 t) → intSum f1 = intSum f2 := by
      intro n f1 f2 hf
      induction n with
      | zero => rfl
      | succ n ih => change intSum (fun t => f1 t.castSucc) + f1 ⟨n, _⟩ = intSum (fun t => f2 t.castSucc) + f2 ⟨n, _⟩; rw [ih _ _ (fun t => hf t.castSucc), hf]
    rw [hcongr _ (fun k : Fin 4 => if k = k0 then
      quatActInt i (pairFin mr k) * (quatConjSgn jb * quatMulSgn mc jb * quatMulSgn ja (quatMulIdx mc jb)) else 0) (fun k => by
      have hj : quatActInt j (pairFin k mc) =
          if k = k0 then quatConjSgn jb * quatMulSgn mc jb * quatMulSgn ja (quatMulIdx mc jb) else 0 := by
        unfold quatActInt
        have hfst : (pairFin k mc).1 / 4 = k.1 := congrArg Fin.val (fstFin_pair h4 k mc)
        have hsnd : (pairFin k mc).1 % 4 = mc.1 := congrArg Fin.val (sndFin_pair h4 k mc)
        have hkf : (⟨(pairFin k mc).1 / 4, by omega⟩ : Fin 4) = k := Fin.ext hfst
        have hmc : (⟨(pairFin k mc).1 % 4, by omega⟩ : Fin 4) = mc := Fin.ext hsnd
        simp only [hkf, hmc]
        cases Decidable.em (k = k0) with
        | inl hk => rw [if_pos hk.symm, if_pos hk]
        | inr hk => rw [if_neg (fun h => hk h.symm), if_neg hk]
      rw [hj]
      cases Decidable.em (k = k0) with
      | inl hk => rw [if_pos hk, if_pos hk]
      | inr hk => rw [if_neg hk, if_neg hk, Int.mul_zero])]
    exact intSum_ite_eq k0 _
  rw [hR]
  unfold quatActInt
  have hf1 : (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)).1 / 4 = (quatMulIdx ia ja).1 := congrArg Fin.val (fstFin_pair h4 _ _)
  have hs1 : (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)).1 % 4 = (quatMulIdx ib jb).1 := congrArg Fin.val (sndFin_pair h4 _ _)
  have hf2 : (pairFin mr k0).1 / 4 = mr.1 := congrArg Fin.val (fstFin_pair h4 mr k0)
  have hs2 : (pairFin mr k0).1 % 4 = k0.1 := congrArg Fin.val (sndFin_pair h4 mr k0)
  have hp1 : (⟨(pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)).1 / 4, by omega⟩ : Fin 4) = quatMulIdx ia ja := Fin.ext hf1
  have hp2 : (⟨(pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)).1 % 4, by omega⟩ : Fin 4) = quatMulIdx ib jb := Fin.ext hs1
  have hp3 : (⟨(pairFin mr k0).1 / 4, by omega⟩ : Fin 4) = mr := Fin.ext hf2
  have hp4 : (⟨(pairFin mr k0).1 % 4, by omega⟩ : Fin 4) = k0 := Fin.ext hs2
  simp only [hp1, hp2, hp3, hp4]
  have hidx : quatMulIdx (quatMulIdx ia ja) (quatMulIdx mc (quatMulIdx ib jb)) = quatMulIdx ia (quatMulIdx k0 ib) := by
    dsimp only [k0]
    rw [quatMulIdx_assoc ia ja, quatMulIdx_assoc ja (quatMulIdx mc jb) ib,
        quatMulIdx_assoc mc jb ib, quatMulIdx_comm jb ib]
  rw [hidx]
  cases Decidable.em (quatMulIdx ia (quatMulIdx k0 ib) = mr) with
  | inl heq =>
    rw [if_pos heq, if_pos heq]
    have hsgn_all : ∀ a1 b1 a2 b2 c : Fin 4,
        (quatMulSgn a1 a2 * quatMulSgn b1 b2) *
          (quatConjSgn (quatMulIdx b1 b2) * quatMulSgn c (quatMulIdx b1 b2) *
            quatMulSgn (quatMulIdx a1 a2) (quatMulIdx c (quatMulIdx b1 b2))) =
        (quatConjSgn b1 * quatMulSgn (quatMulIdx a2 (quatMulIdx c b2)) b1 *
            quatMulSgn a1 (quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1)) *
          (quatConjSgn b2 * quatMulSgn c b2 * quatMulSgn a2 (quatMulIdx c b2)) := by
      intro a1 b1 a2 b2 c
      -- Use the 3 small Fin 4 identities!
      have h1 := quatMulSgn_assoc a1 a2 (quatMulIdx c (quatMulIdx b1 b2))
      have h2 := quatMulSgn_assoc a2 (quatMulIdx c b2) b1
      have h3 := quatMulSgn_assoc c b2 b1
      have h4 := quatConj_anti b1 b2
      -- Both sides are ±1 and equal by associativity + conjugation!
      have hi1 : quatMulIdx c (quatMulIdx b1 b2) = quatMulIdx (quatMulIdx c b2) b1 := by
        rw [quatMulIdx_comm b1 b2, quatMulIdx_assoc]
      have hi2 : quatMulIdx a2 (quatMulIdx c (quatMulIdx b1 b2)) = quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1 := by
        rw [hi1, ← quatMulIdx_assoc]
      calc (quatMulSgn a1 a2 * quatMulSgn b1 b2) *
            (quatConjSgn (quatMulIdx b1 b2) * quatMulSgn c (quatMulIdx b1 b2) *
              quatMulSgn (quatMulIdx a1 a2) (quatMulIdx c (quatMulIdx b1 b2)))
          = (quatConjSgn (quatMulIdx b1 b2) * quatMulSgn b1 b2) *
              (quatMulSgn c (quatMulIdx b1 b2) *
                (quatMulSgn a1 a2 * quatMulSgn (quatMulIdx a1 a2) (quatMulIdx c (quatMulIdx b1 b2)))) := by
              simp [Int.mul_assoc, Int.mul_left_comm]
        _ = (quatConjSgn b1 * quatConjSgn b2 * quatMulSgn b2 b1) *
              (quatMulSgn c (quatMulIdx b1 b2) *
                (quatMulSgn a2 (quatMulIdx c (quatMulIdx b1 b2)) * quatMulSgn a1 (quatMulIdx a2 (quatMulIdx c (quatMulIdx b1 b2))))) := by
              rw [h4, h1]
        _ = (quatConjSgn b1 * quatConjSgn b2) *
              ((quatMulSgn b2 b1 * quatMulSgn c (quatMulIdx b2 b1)) *
                (quatMulSgn a2 (quatMulIdx (quatMulIdx c b2) b1) * quatMulSgn a1 (quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1))) := by
              rw [hi2, hi1, quatMulIdx_comm b1 b2]
              simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (quatConjSgn b1 * quatConjSgn b2) *
              ((quatMulSgn c b2 * quatMulSgn (quatMulIdx c b2) b1) *
                (quatMulSgn a2 (quatMulIdx (quatMulIdx c b2) b1) * quatMulSgn a1 (quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1))) := by
              rw [← h3]
        _ = (quatConjSgn b1 * quatConjSgn b2) *
              (quatMulSgn c b2 *
                ((quatMulSgn (quatMulIdx c b2) b1 * quatMulSgn a2 (quatMulIdx (quatMulIdx c b2) b1)) *
                  quatMulSgn a1 (quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1))) := by
              simp [Int.mul_assoc]
        _ = (quatConjSgn b1 * quatConjSgn b2) *
              (quatMulSgn c b2 *
                ((quatMulSgn a2 (quatMulIdx c b2) * quatMulSgn (quatMulIdx a2 (quatMulIdx c b2)) b1) *
                  quatMulSgn a1 (quatMulIdx (quatMulIdx a2 (quatMulIdx c b2)) b1))) := by
              rw [← h2]
        _ = _ := by
              simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact hsgn_all ia ib ja jb mc
  | inr hne =>
    rw [if_neg hne, if_neg hne, Int.mul_zero, Int.zero_mul]

private theorem intSum_congr :
    ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → intSum f = intSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change intSum (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ =
      intSum (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩
    rw [intSum_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem intSum_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Int),
      intSum (fun i => intSum (fun j => f i j)) = intSum (fun j => intSum (fun i => f i j))
  | 0, n, _ => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0 = intSum (fun j : Fin n => intSum (fun _ : Fin 0 => (0 : Int))) + 0
      rw [← ih]; rfl
  | m + 1, n, f => by
    have hadd : ∀ {k : Nat} (g1 g2 : Fin k → Int),
        intSum (fun j => g1 j + g2 j) = intSum g1 + intSum g2 := by
      intro k g1 g2
      induction k with
      | zero => rfl
      | succ k ih =>
        change intSum (fun j => g1 j.castSucc + g2 j.castSucc) + (g1 ⟨k, _⟩ + g2 ⟨k, _⟩) =
          (intSum (fun j => g1 j.castSucc) + g1 ⟨k, _⟩) + (intSum (fun j => g2 j.castSucc) + g2 ⟨k, _⟩)
        rw [ih]; omega
    change intSum (fun i : Fin m => intSum (fun j : Fin n => f i.castSucc j)) +
        intSum (fun j : Fin n => f ⟨m, Nat.lt_succ_self m⟩ j) =
      intSum (fun j : Fin n => intSum (fun i : Fin m => f i.castSucc j) + f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [intSum_swap (fun i j => f i.castSucc j), ← hadd]

private theorem intSum_pair4 (f : Fin 16 → Int) :
    intSum f = intSum (fun a : Fin 4 => intSum (fun b : Fin 4 => f (pairFin a b))) := by
  change (((((((((((((((0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩) + f ⟨2, by omega⟩) + f ⟨3, by omega⟩) +
    f ⟨4, by omega⟩) + f ⟨5, by omega⟩) + f ⟨6, by omega⟩) + f ⟨7, by omega⟩) +
    f ⟨8, by omega⟩) + f ⟨9, by omega⟩) + f ⟨10, by omega⟩) + f ⟨11, by omega⟩) +
    f ⟨12, by omega⟩) + f ⟨13, by omega⟩) + f ⟨14, by omega⟩) + f ⟨15, by omega⟩ =
    (((0 + ((((0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩) + f ⟨2, by omega⟩) + f ⟨3, by omega⟩)) +
      ((((0 + f ⟨4, by omega⟩) + f ⟨5, by omega⟩) + f ⟨6, by omega⟩) + f ⟨7, by omega⟩)) +
      ((((0 + f ⟨8, by omega⟩) + f ⟨9, by omega⟩) + f ⟨10, by omega⟩) + f ⟨11, by omega⟩)) +
      ((((0 + f ⟨12, by omega⟩) + f ⟨13, by omega⟩) + f ⟨14, by omega⟩) + f ⟨15, by omega⟩)
  omega

private theorem quatMulIdx_eq_iff :
    ∀ a t r : Fin 4, quatMulIdx a t = r ↔ a = quatMulIdx r t := by decide

private theorem quatAct_left_fin4 :
    ∀ ia ib ja jb : Fin 4,
      intSum (fun c : Fin 4 =>
        (quatConjSgn ib * quatMulSgn c ib * quatMulSgn ia (quatMulIdx c ib)) *
        (if quatMulIdx ja (quatMulIdx c jb) = quatMulIdx ia (quatMulIdx c ib)
         then quatConjSgn jb * quatMulSgn c jb * quatMulSgn ja (quatMulIdx c jb) else 0)) =
      if ia = ja ∧ ib = jb then 4 else 0 := by decide

private theorem quatAct_right_fin4 :
    ∀ ir ic jr jc : Fin 4,
      intSum (fun b : Fin 4 =>
        let a0 := quatMulIdx ir (quatMulIdx ic b)
        (quatConjSgn b * quatMulSgn ic b * quatMulSgn a0 (quatMulIdx ic b)) *
        (if quatMulIdx a0 (quatMulIdx jc b) = jr
         then quatConjSgn b * quatMulSgn jc b * quatMulSgn a0 (quatMulIdx jc b) else 0)) =
      if ir = jr ∧ ic = jc then 4 else 0 := by decide

private theorem quatAct_left_inv_int (i j : Fin 16) :
    intSum (fun k : Fin 16 => quatActInt i k * quatActInt j k) = if i = j then 4 else 0 := by
  have h4 : (0 : Nat) < 4 := by omega
  let ia : Fin 4 := ⟨i.1 / 4, by omega⟩
  let ib : Fin 4 := ⟨i.1 % 4, by omega⟩
  let ja : Fin 4 := ⟨j.1 / 4, by omega⟩
  let jb : Fin 4 := ⟨j.1 % 4, by omega⟩
  rw [intSum_pair4, intSum_swap]
  have hstep : intSum (fun c : Fin 4 => intSum (fun r : Fin 4 => quatActInt i (pairFin r c) * quatActInt j (pairFin r c))) =
      intSum (fun c : Fin 4 =>
        (quatConjSgn ib * quatMulSgn c ib * quatMulSgn ia (quatMulIdx c ib)) *
        (if quatMulIdx ja (quatMulIdx c jb) = quatMulIdx ia (quatMulIdx c ib)
         then quatConjSgn jb * quatMulSgn c jb * quatMulSgn ja (quatMulIdx c jb) else 0)) := by
    apply intSum_congr; intro c
    let r0 := quatMulIdx ia (quatMulIdx c ib)
    rw [intSum_congr (g := fun r : Fin 4 => if r = r0 then
      (quatConjSgn ib * quatMulSgn c ib * quatMulSgn ia (quatMulIdx c ib)) *
      (if quatMulIdx ja (quatMulIdx c jb) = r then quatConjSgn jb * quatMulSgn c jb * quatMulSgn ja (quatMulIdx c jb) else 0)
      else 0) (fun r => by
      unfold quatActInt
      have hrf : (⟨(pairFin r c).1 / 4, by omega⟩ : Fin 4) = r := Fin.ext (congrArg Fin.val (fstFin_pair h4 r c))
      have hcf : (⟨(pairFin r c).1 % 4, by omega⟩ : Fin 4) = c := Fin.ext (congrArg Fin.val (sndFin_pair h4 r c))
      simp only [hrf, hcf]
      cases Decidable.em (r = r0) with
      | inl hr => rw [if_pos hr, if_pos hr.symm]
      | inr hr => rw [if_neg hr, if_neg (fun h => hr h.symm), Int.zero_mul])]
    exact intSum_ite_eq r0 _
  rw [hstep, quatAct_left_fin4 ia ib ja jb]
  have hij : (ia = ja ∧ ib = jb) ↔ i = j := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
      apply Fin.ext; dsimp only [ia, ib, ja, jb] at h1v h2v; omega
    · intro h; subst h; exact ⟨rfl, rfl⟩
  cases Decidable.em (i = j) with
  | inl h => rw [if_pos h, if_pos (hij.mpr h)]
  | inr h => rw [if_neg h, if_neg (fun hc => h (hij.mp hc))]

private theorem quatAct_right_inv_int (i j : Fin 16) :
    intSum (fun k : Fin 16 => quatActInt k i * quatActInt k j) = if i = j then 4 else 0 := by
  have h4 : (0 : Nat) < 4 := by omega
  let ir : Fin 4 := ⟨i.1 / 4, by omega⟩
  let ic : Fin 4 := ⟨i.1 % 4, by omega⟩
  let jr : Fin 4 := ⟨j.1 / 4, by omega⟩
  let jc : Fin 4 := ⟨j.1 % 4, by omega⟩
  rw [intSum_pair4, intSum_swap]
  have hstep : intSum (fun b : Fin 4 => intSum (fun a : Fin 4 => quatActInt (pairFin a b) i * quatActInt (pairFin a b) j)) =
      intSum (fun b : Fin 4 =>
        let a0 := quatMulIdx ir (quatMulIdx ic b)
        (quatConjSgn b * quatMulSgn ic b * quatMulSgn a0 (quatMulIdx ic b)) *
        (if quatMulIdx a0 (quatMulIdx jc b) = jr
         then quatConjSgn b * quatMulSgn jc b * quatMulSgn a0 (quatMulIdx jc b) else 0)) := by
    apply intSum_congr; intro b
    let a0 := quatMulIdx ir (quatMulIdx ic b)
    rw [intSum_congr (g := fun a : Fin 4 => if a = a0 then
      (quatConjSgn b * quatMulSgn ic b * quatMulSgn a (quatMulIdx ic b)) *
      (if quatMulIdx a (quatMulIdx jc b) = jr
       then quatConjSgn b * quatMulSgn jc b * quatMulSgn a (quatMulIdx jc b) else 0)
      else 0) (fun a => by
      unfold quatActInt
      have haf : (⟨(pairFin a b).1 / 4, by omega⟩ : Fin 4) = a := Fin.ext (congrArg Fin.val (fstFin_pair h4 a b))
      have hbf : (⟨(pairFin a b).1 % 4, by omega⟩ : Fin 4) = b := Fin.ext (congrArg Fin.val (sndFin_pair h4 a b))
      simp only [haf, hbf]
      cases Decidable.em (a = a0) with
      | inl ha => rw [if_pos ha, if_pos ((quatMulIdx_eq_iff a (quatMulIdx ic b) ir).mpr ha)]
      | inr ha => rw [if_neg ha, if_neg (fun h => ha ((quatMulIdx_eq_iff a (quatMulIdx ic b) ir).mp h)), Int.zero_mul])]
    exact intSum_ite_eq a0 _
  rw [hstep, quatAct_right_fin4 ir ic jr jc]
  have hij : (ir = jr ∧ ic = jc) ↔ i = j := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
      apply Fin.ext; dsimp only [ir, ic, jr, jc] at h1v h2v; omega
    · intro h; subst h; exact ⟨rfl, rfl⟩
  cases Decidable.em (i = j) with
  | inl h => rw [if_pos h, if_pos (hij.mpr h)]
  | inr h => rw [if_neg h, if_neg (fun hc => h (hij.mp hc))]

private def quatSqMat40Iso (R : RingHalf) :
    SuperAlgIso (gradedTensor (quatAlg R) (quatAlg R)) (matSuper R 4 0) :=
  isoOfMatInv
    { mat := fun p q => intToR R (quatActInt p q)
      graded := fun (p q : Fin 16) _ => by
        have h4 : (0 : Nat) < 4 := by omega
        have h1 := matSuperDeg_pos 4 0 h4 q
        have h2 := gradedTensorDeg_pos (quatAlg R) (quatAlg R) h4 p
        change matSuperDeg 4 0 q = gradedTensorDeg (quatAlg R) (quatAlg R) p
        rw [h1, h2]
        dsimp only [quatAlg, fstFin, sndFin]
        have hn1 : ¬ (4 ≤ q.1 / 4) := by omega
        have hn2 : ¬ (4 ≤ q.1 % 4) := by omega
        simp [hn1, hn2]
      map_unit := fun (q : Fin 16) => by
        have h4 : (0 : Nat) < 4 := by omega
        let z0 : Fin 16 := ⟨0, by omega⟩
        have hL : rSum R (fun p : Fin 16 => R.mul ((gradedTensor (quatAlg R) (quatAlg R)).unit p) (intToR R (quatActInt p q))) =
            intToR R (quatActInt z0 q) := by
          rw [rSum_congr R (g := fun p : Fin 16 => if p = z0 then intToR R (quatActInt p q) else R.zero) (fun p => by
            have hu := gradedTensorUnit_pos (quatAlg R) (quatAlg R) h4 p
            cases Decidable.em (p = z0) with
            | inl hp =>
              rw [if_pos hp, hp]
              have hu0 := gradedTensorUnit_pos (quatAlg R) (quatAlg R) h4 z0
              change R.mul (gradedTensorUnit (quatAlg R) (quatAlg R) z0) _ = _
              rw [hu0]; dsimp only [quatAlg, fstFin, sndFin, z0]; simp [R.one_mul]
            | inr hp =>
              rw [if_neg hp]
              change R.mul (gradedTensorUnit (quatAlg R) (quatAlg R) p) _ = R.zero
              rw [hu]; dsimp only [quatAlg, fstFin, sndFin]
              have hnz : p.1 / 4 ≠ 0 ∨ p.1 % 4 ≠ 0 := by
                have hne : p.1 ≠ 0 := fun h => hp (Fin.ext h)
                omega
              rcases hnz with h | h <;> simp [h, r_zero_mul, r_mul_zero])]
          exact rSum_ite_eq R z0 (fun p => intToR R (quatActInt p q))
        have hmu := matSuperUnit_pos R 4 0 (by omega) q
        change rSum R (fun p : Fin 16 => R.mul ((gradedTensor (quatAlg R) (quatAlg R)).unit p) (intToR R (quatActInt p q))) =
          matSuperUnit R 4 0 q
        rw [hL, quatAct_unit_int q, hmu]
        cases Decidable.em (q.1 / 4 = q.1 % 4) with
        | inl h =>
          have hf : fstFin (m := 4 + 0) (n := 4 + 0) (by omega) q = sndFin (m := 4 + 0) (n := 4 + 0) (by omega) q := Fin.ext h
          rw [if_pos h, if_pos hf]; exact intToR_one R
        | inr h =>
          have hf : fstFin (m := 4 + 0) (n := 4 + 0) (by omega) q ≠ sndFin (m := 4 + 0) (n := 4 + 0) (by omega) q := fun he => h (congrArg Fin.val he)
          rw [if_neg h, if_neg hf]; exact intToR_zero R
      map_mul := fun (i j m : Fin 16) => by
        have h4pos : (0 : Nat) < 4 := by omega
        let ia : Fin 4 := fstFin (m := 4) (n := 4) h4pos i
        let ib : Fin 4 := sndFin (m := 4) (n := 4) h4pos i
        let ja : Fin 4 := fstFin (m := 4) (n := 4) h4pos j
        let jb : Fin 4 := sndFin (m := 4) (n := 4) h4pos j
        let mr : Fin 4 := fstFin (m := 4) (n := 4) h4pos m
        let mc : Fin 4 := sndFin (m := 4) (n := 4) h4pos m
        have hL : rSum R (fun k : Fin 16 => R.mul ((gradedTensor (quatAlg R) (quatAlg R)).mul i j k) (intToR R (quatActInt k m))) =
            intToR R ((quatMulSgn ia ja * quatMulSgn ib jb) *
              quatActInt (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)) m) := by
          change rSum R (fun k : Fin (4 * 4) => R.mul ((gradedTensor (quatAlg R) (quatAlg R)).mul i j k) (intToR R (quatActInt k m))) = _
          rw [rSum_pair R]
          have hterm : ∀ ka kb : Fin 4,
              R.mul ((gradedTensor (quatAlg R) (quatAlg R)).mul i j (pairFin ka kb)) (intToR R (quatActInt (pairFin ka kb) m)) =
              R.mul (R.mul (intToR R (if quatMulIdx ia ja = ka then quatMulSgn ia ja else 0))
                           (intToR R (if quatMulIdx ib jb = kb then quatMulSgn ib jb else 0)))
                    (intToR R (quatActInt (pairFin ka kb) m)) := by
            intro ka kb
            have hm := gradedTensorMul_pos (quatAlg R) (quatAlg R) h4pos i j (pairFin ka kb)
            change R.mul (gradedTensorMul (quatAlg R) (quatAlg R) i j (pairFin ka kb)) _ = _
            rw [hm]
            change R.mul (R.mul (koszulSign R false false)
              (R.mul (quatMulTable R ia ja (fstFin (m := 4) (n := 4) h4pos (pairFin ka kb)))
                     (quatMulTable R ib jb (sndFin (m := 4) (n := 4) h4pos (pairFin ka kb))))) _ = _
            rw [fstFin_pair h4pos, sndFin_pair h4pos, koszul_false_left, R.one_mul,
                ← intToR_quatMulInt, ← intToR_quatMulInt,
                quatMulInt_eq_idx_sgn ia ja ka, quatMulInt_eq_idx_sgn ib jb kb]
          refine Eq.trans (rSum_congr R (fun ka => rSum_congr R (fun kb => hterm ka kb))) ?_
          rw [rSum_congr R (g := fun ka => if ka = quatMulIdx ia ja then
            R.mul (R.mul (intToR R (quatMulSgn ia ja)) (intToR R (quatMulSgn ib jb)))
                  (intToR R (quatActInt (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)) m)) else R.zero) (fun ka => by
            cases Decidable.em (ka = quatMulIdx ia ja) with
            | inl hka =>
              rw [if_pos hka, hka, if_pos rfl]
              rw [rSum_congr R (g := fun kb => if kb = quatMulIdx ib jb then
                R.mul (R.mul (intToR R (quatMulSgn ia ja)) (intToR R (quatMulSgn ib jb)))
                      (intToR R (quatActInt (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)) m)) else R.zero) (fun kb => by
                cases Decidable.em (kb = quatMulIdx ib jb) with
                | inl hkb => rw [if_pos hkb, hkb, if_pos rfl]
                | inr hkb => rw [if_neg (fun h => hkb h.symm), if_neg hkb, intToR_zero, r_mul_zero, r_zero_mul])]
              exact rSum_ite_eq R (quatMulIdx ib jb) (fun _ =>
                R.mul (R.mul (intToR R (quatMulSgn ia ja)) (intToR R (quatMulSgn ib jb)))
                      (intToR R (quatActInt (pairFin (quatMulIdx ia ja) (quatMulIdx ib jb)) m)))
            | inr hka =>
              rw [if_neg hka]
              rw [rSum_congr R (g := fun _ => R.zero) (fun kb => by
                rw [if_neg (fun h => hka h.symm), intToR_zero, r_zero_mul, r_zero_mul]), rSum_zero])]
          rw [rSum_ite_eq R (quatMulIdx ia ja) (fun _ => _), ← intToR_mul, ← intToR_mul]
        have hR : rSum R (fun p : Fin 16 => rSum R (fun q : Fin 16 =>
              R.mul (R.mul (intToR R (quatActInt i p)) (intToR R (quatActInt j q))) ((matSuper R 4 0).mul p q m))) =
            intToR R (intSum (fun k : Fin 4 => quatActInt i (pairFin mr k) * quatActInt j (pairFin k mc))) := by
          change rSum R (fun p : Fin (4 * 4) => rSum R (fun q : Fin (4 * 4) =>
              R.mul (R.mul (intToR R (quatActInt i p)) (intToR R (quatActInt j q))) ((matSuper R 4 0).mul p q m))) = _
          rw [rSum_pair R]
          rw [rSum_congr R (fun r1 => rSum_congr R (fun c1 => rSum_pair R _))]
          have hmat : ∀ r1 c1 r2 c2 : Fin 4,
              (matSuper R 4 0).mul (pairFin r1 c1) (pairFin r2 c2) m =
              if c1 = r2 ∧ r1 = mr ∧ c2 = mc then R.one else R.zero := by
            intro r1 c1 r2 c2
            have hm := matSuperMul_pos R 4 0 h4pos (pairFin r1 c1) (pairFin r2 c2) m
            change matSuperMul R 4 0 (pairFin r1 c1) (pairFin r2 c2) m = _
            rw [hm]
            change (if sndFin (m := 4) (n := 4) h4pos (pairFin r1 c1) = fstFin (m := 4) (n := 4) h4pos (pairFin r2 c2) ∧
                       fstFin (m := 4) (n := 4) h4pos (pairFin r1 c1) = mr ∧
                       sndFin (m := 4) (n := 4) h4pos (pairFin r2 c2) = mc then R.one else R.zero) = _
            rw [fstFin_pair h4pos, sndFin_pair h4pos, fstFin_pair h4pos, sndFin_pair h4pos]
          rw [rSum_congr R (g := fun r1 => if r1 = mr then
            rSum R (fun c1 : Fin 4 => R.mul (intToR R (quatActInt i (pairFin mr c1))) (intToR R (quatActInt j (pairFin c1 mc))))
            else R.zero) (fun r1 => by
            cases Decidable.em (r1 = mr) with
            | inl hr1 =>
              rw [if_pos hr1, hr1]
              apply rSum_congr R; intro c1
              rw [rSum_congr R (g := fun r2 => if r2 = c1 then
                R.mul (intToR R (quatActInt i (pairFin mr c1))) (intToR R (quatActInt j (pairFin c1 mc))) else R.zero) (fun r2 => by
                cases Decidable.em (r2 = c1) with
                | inl hr2 =>
                  rw [if_pos hr2, hr2]
                  rw [rSum_congr R (g := fun c2 => if c2 = mc then
                    R.mul (intToR R (quatActInt i (pairFin mr c1))) (intToR R (quatActInt j (pairFin c1 mc))) else R.zero) (fun c2 => by
                    rw [hmat]
                    cases Decidable.em (c2 = mc) with
                    | inl hc2 => rw [if_pos hc2, hc2, if_pos ⟨rfl, rfl, rfl⟩, r_mul_one]
                    | inr hc2 =>
                      have hne : ¬ (c1 = c1 ∧ mr = mr ∧ c2 = mc) := fun hc => hc2 hc.2.2
                      rw [if_neg hc2, if_neg hne, r_mul_zero])]
                  exact rSum_ite_eq R mc (fun _ => R.mul (intToR R (quatActInt i (pairFin mr c1))) (intToR R (quatActInt j (pairFin c1 mc))))
                | inr hr2 =>
                  rw [if_neg hr2]
                  rw [rSum_congr R (g := fun _ => R.zero) (fun c2 => by
                    rw [hmat]
                    have hne : ¬ (c1 = r2 ∧ mr = mr ∧ c2 = mc) := fun hc => hr2 hc.1.symm
                    rw [if_neg hne, r_mul_zero]), rSum_zero])]
              exact rSum_ite_eq R c1 (fun _ => R.mul (intToR R (quatActInt i (pairFin mr c1))) (intToR R (quatActInt j (pairFin c1 mc))))
            | inr hr1 =>
              rw [if_neg hr1]
              rw [rSum_congr R (g := fun _ => R.zero) (fun c1 => by
                rw [rSum_congr R (g := fun _ => R.zero) (fun r2 => by
                  rw [rSum_congr R (g := fun _ => R.zero) (fun c2 => by
                    rw [hmat]
                    have hne : ¬ (c1 = r2 ∧ r1 = mr ∧ c2 = mc) := fun hc => hr1 hc.2.1
                    rw [if_neg hne, r_mul_zero]), rSum_zero]), rSum_zero]), rSum_zero])]
          rw [rSum_ite_eq R mr (fun _ => _), intToR_sum]
          exact rSum_congr R (fun k => (intToR_mul R _ _).symm)
        change rSum R (fun k : Fin 16 => R.mul ((gradedTensor (quatAlg R) (quatAlg R)).mul i j k) (intToR R (quatActInt k m))) =
          rSum R (fun p : Fin 16 => rSum R (fun q : Fin 16 =>
            R.mul (R.mul (intToR R (quatActInt i p)) (intToR R (quatActInt j q))) ((matSuper R 4 0).mul p q m)))
        rw [hL, hR]
        exact congrArg (intToR R) (quatAct_mul_int i j m) }
    (fun p q => R.mul (R.mul R.half R.half) (intToR R (quatActInt q p)))
    (fun (p q : Fin 16) _ => by
      have h4 : (0 : Nat) < 4 := by omega
      have h1 := gradedTensorDeg_pos (quatAlg R) (quatAlg R) h4 q
      have h2 := matSuperDeg_pos 4 0 h4 p
      change gradedTensorDeg (quatAlg R) (quatAlg R) q = matSuperDeg 4 0 p
      rw [h1, h2]
      dsimp only [quatAlg, fstFin, sndFin]
      have hn1 : ¬ (4 ≤ p.1 / 4) := by omega
      have hn2 : ¬ (4 ≤ p.1 % 4) := by omega
      simp [hn1, hn2])
    (fun (i j : Fin 16) => by
      unfold compMat
      have hL : rSum R (fun k : Fin 16 => R.mul (intToR R (quatActInt i k)) (R.mul (R.mul R.half R.half) (intToR R (quatActInt j k)))) =
          R.mul (intToR R (intSum (fun k : Fin 16 => quatActInt i k * quatActInt j k))) (R.mul R.half R.half) := by
        rw [intToR_sum, rSum_mul_right R (R.mul R.half R.half)]
        apply rSum_congr R; intro k
        rw [intToR_mul, R.mul_comm (R.mul R.half R.half), ← R.mul_assoc]
      change rSum R (fun k : Fin 16 => R.mul (intToR R (quatActInt i k)) (R.mul (R.mul R.half R.half) (intToR R (quatActInt j k)))) =
        if i = j then R.one else R.zero
      rw [hL, quatAct_left_inv_int i j]
      cases Decidable.em (i = j) with
      | inl h =>
        rw [if_pos h, if_pos h]
        change R.mul (R.add (R.add (R.add (R.add R.zero R.one) R.one) R.one) R.one) (R.mul R.half R.half) = R.one
        rw [R.zero_add, r_four_quarter]
      | inr h =>
        rw [if_neg h, if_neg h]
        exact r_zero_mul R _ )
    (fun (i j : Fin 16) => by
      unfold compMat
      have hL : rSum R (fun k : Fin 16 => R.mul (R.mul (R.mul R.half R.half) (intToR R (quatActInt k i))) (intToR R (quatActInt k j))) =
          R.mul (intToR R (intSum (fun k : Fin 16 => quatActInt k i * quatActInt k j))) (R.mul R.half R.half) := by
        rw [intToR_sum, rSum_mul_right R (R.mul R.half R.half)]
        apply rSum_congr R; intro k
        rw [intToR_mul, R.mul_comm (R.mul R.half R.half), R.mul_assoc, R.mul_comm (R.mul R.half R.half), ← R.mul_assoc]
      change rSum R (fun k : Fin 16 => R.mul (R.mul (R.mul R.half R.half) (intToR R (quatActInt k i))) (intToR R (quatActInt k j))) =
        if i = j then R.one else R.zero
      rw [hL, quatAct_right_inv_int i j]
      cases Decidable.em (i = j) with
      | inl h =>
        rw [if_pos h, if_pos h]
        change R.mul (R.add (R.add (R.add (R.add R.zero R.one) R.one) R.one) R.one) (R.mul R.half R.half) = R.one
        rw [R.zero_add, r_four_quarter]
      | inr h =>
        rw [if_neg h, if_neg h]
        exact r_zero_mul R _ )

-- Period-8 Bott periodicity: Cl_{0,1}^{⊠ 8} ≃ M_{8|8}
private def middleSwapIso {R : RingHalf} (A B C D : SuperAlg R) :
    SuperAlgIso (gradedTensor (gradedTensor A B) (gradedTensor C D))
                (gradedTensor (gradedTensor A C) (gradedTensor B D)) :=
  let s1 := assocIso A B (gradedTensor C D)
  let s2 := tensorIso (isoRefl A) (isoSymm (assocIso B C D))
  let s3 := tensorIso (isoRefl A) (tensorIso (braidIso B C) (isoRefl D))
  let s4 := tensorIso (isoRefl A) (assocIso C B D)
  let s5 := isoSymm (assocIso A C (gradedTensor B D))
  isoTrans s1 (isoTrans s2 (isoTrans s3 (isoTrans s4 s5)))

private def cl8Mat88Iso (R : RingHalf) :
    SuperAlgIso
      (gradedTensor
        (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
        (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R))))
      (matSuper R 8 8) :=
  let h4 := cl4QuatMat11Iso R
  let s1 := tensorIso h4 h4
  let s2 := middleSwapIso (quatAlg R) (matSuper R 1 1) (quatAlg R) (matSuper R 1 1)
  let s3 := tensorIso (quatSqMat40Iso R) (matSuperTensorIso R 1 1 1 1)
  let s4 := matSuperTensorIso R 4 0 2 2
  isoTrans s1 (isoTrans s2 (isoTrans s3 s4))

private theorem cl8MoritaTrivial (R : RingHalf) :
    SuperMoritaEquiv
      (gradedTensor
        (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
        (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R))))
      (clZero R) := by
  let C8 := gradedTensor
    (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
    (gradedTensor (gradedTensor (clMinus R) (clMinus R)) (gradedTensor (clMinus R) (clMinus R)))
  refine ⟨1, 0, 8, 8, matSuper R 1 0, matSuper R 8 8,
    gradedTensor C8 (matSuper R 1 0), gradedTensor (clZero R) (matSuper R 8 8),
    by omega, by omega,
    isMatSuper_self R 1 0, isMatSuper_self R 8 8,
    isGradedTensor_self C8 (matSuper R 1 0), isGradedTensor_self (clZero R) (matSuper R 8 8), ?_⟩
  have h1 : SuperAlgIso (gradedTensor C8 (matSuper R 1 0)) (gradedTensor (matSuper R 8 8) (clZero R)) :=
    tensorIso (cl8Mat88Iso R) (mat10ClZeroIso R)
  have h2 : SuperAlgIso (gradedTensor (matSuper R 8 8) (clZero R)) (gradedTensor (clZero R) (matSuper R 8 8)) :=
    braidIso (matSuper R 8 8) (clZero R)
  exact ⟨isoTrans h1 h2⟩

/-! ### 6. Formally Real RingHalf (`Z[1/2]`) (Part 3a) -/

private def pow2Int (k : Nat) : Int := (2 : Int) ^ k

private theorem pow2Int_pos (k : Nat) : 0 < pow2Int k := by
  induction k with
  | zero => exact Int.zero_lt_one
  | succ k ih =>
    change 0 < (2 : Int) ^ (k + 1)
    rw [Int.pow_succ]
    change 0 < pow2Int k * 2
    omega

private theorem pow2Int_add (k l : Nat) : pow2Int (k + l) = pow2Int k * pow2Int l :=
  Int.pow_add 2 k l

private def dyadicRel (x y : Int × Nat) : Prop :=
  x.1 * pow2Int y.2 = y.1 * pow2Int x.2

private theorem dyadicRel_refl (x : Int × Nat) : dyadicRel x x := rfl

private theorem dyadicRel_symm {x y : Int × Nat} (h : dyadicRel x y) : dyadicRel y x := h.symm

private theorem dyadicRel_trans {x y z : Int × Nat}
    (h1 : dyadicRel x y) (h2 : dyadicRel y z) : dyadicRel x z := by
  unfold dyadicRel at h1 h2 ⊢
  have hp : pow2Int y.2 ≠ 0 := by have := pow2Int_pos y.2; omega
  have hm : x.1 * pow2Int z.2 * pow2Int y.2 = z.1 * pow2Int x.2 * pow2Int y.2 := by
    calc x.1 * pow2Int z.2 * pow2Int y.2
        = (x.1 * pow2Int y.2) * pow2Int z.2 := by
            rw [Int.mul_assoc, Int.mul_comm (pow2Int z.2), ← Int.mul_assoc]
      _ = (y.1 * pow2Int x.2) * pow2Int z.2 := by rw [h1]
      _ = (y.1 * pow2Int z.2) * pow2Int x.2 := by
            rw [Int.mul_assoc, Int.mul_comm (pow2Int x.2), ← Int.mul_assoc]
      _ = (z.1 * pow2Int y.2) * pow2Int x.2 := by rw [h2]
      _ = z.1 * pow2Int x.2 * pow2Int y.2 := by
            rw [Int.mul_assoc, Int.mul_comm (pow2Int y.2), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hp hm

private def dyadicSetoid : Setoid (Int × Nat) where
  r := dyadicRel
  iseqv := ⟨dyadicRel_refl, dyadicRel_symm, dyadicRel_trans⟩

private def Dyadic : Type := Quotient dyadicSetoid

private def dMk (a : Int) (k : Nat) : Dyadic := Quotient.mk dyadicSetoid (a, k)

private def dAdd : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun x y => dMk (x.1 * pow2Int y.2 + y.1 * pow2Int x.2) (x.2 + y.2))
    (fun x1 y1 x2 y2 hx hy => Quotient.sound (by
      change (x1.1 * pow2Int y1.2 + y1.1 * pow2Int x1.2) * pow2Int (x2.2 + y2.2) =
        (x2.1 * pow2Int y2.2 + y2.1 * pow2Int x2.2) * pow2Int (x1.2 + y1.2)
      rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
      have h1 : x1.1 * pow2Int y1.2 * (pow2Int x2.2 * pow2Int y2.2) =
          x2.1 * pow2Int y2.2 * (pow2Int x1.2 * pow2Int y1.2) := by
        calc x1.1 * pow2Int y1.2 * (pow2Int x2.2 * pow2Int y2.2)
            = (x1.1 * pow2Int x2.2) * (pow2Int y1.2 * pow2Int y2.2) := by
                rw [Int.mul_assoc x1.1, ← Int.mul_assoc (pow2Int y1.2), Int.mul_comm (pow2Int y1.2) (pow2Int x2.2),
                    Int.mul_assoc (pow2Int x2.2), ← Int.mul_assoc x1.1]
          _ = (x2.1 * pow2Int x1.2) * (pow2Int y1.2 * pow2Int y2.2) := by rw [hx]
          _ = x2.1 * pow2Int y2.2 * (pow2Int x1.2 * pow2Int y1.2) := by
                simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have h2 : y1.1 * pow2Int x1.2 * (pow2Int x2.2 * pow2Int y2.2) =
          y2.1 * pow2Int x2.2 * (pow2Int x1.2 * pow2Int y1.2) := by
        calc y1.1 * pow2Int x1.2 * (pow2Int x2.2 * pow2Int y2.2)
            = (y1.1 * pow2Int y2.2) * (pow2Int x1.2 * pow2Int x2.2) := by
                simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
          _ = (y2.1 * pow2Int y1.2) * (pow2Int x1.2 * pow2Int x2.2) := by rw [hy]
          _ = y2.1 * pow2Int x2.2 * (pow2Int x1.2 * pow2Int y1.2) := by
                rw [Int.mul_assoc y2.1, Int.mul_comm (pow2Int x1.2) (pow2Int x2.2),
                    ← Int.mul_assoc (pow2Int y1.2), Int.mul_comm (pow2Int y1.2) (pow2Int x2.2),
                    Int.mul_assoc (pow2Int x2.2), ← Int.mul_assoc y2.1,
                    Int.mul_comm (pow2Int y1.2) (pow2Int x1.2)]
      rw [h1, h2]))

private def dNeg : Dyadic → Dyadic :=
  Quotient.lift (fun x => dMk (-x.1) x.2)
    (fun x1 x2 hx => Quotient.sound (by
      change (-x1.1) * pow2Int x2.2 = (-x2.1) * pow2Int x1.2
      rw [Int.neg_mul, Int.neg_mul, hx]))

private def dMul : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun x y => dMk (x.1 * y.1) (x.2 + y.2))
    (fun x1 y1 x2 y2 hx hy => Quotient.sound (by
      change (x1.1 * y1.1) * pow2Int (x2.2 + y2.2) = (x2.1 * y2.1) * pow2Int (x1.2 + y1.2)
      rw [pow2Int_add, pow2Int_add]
      calc (x1.1 * y1.1) * (pow2Int x2.2 * pow2Int y2.2)
          = (x1.1 * pow2Int x2.2) * (y1.1 * pow2Int y2.2) := by
              rw [Int.mul_assoc x1.1, ← Int.mul_assoc y1.1, Int.mul_comm y1.1 (pow2Int x2.2),
                  Int.mul_assoc (pow2Int x2.2), ← Int.mul_assoc x1.1]
        _ = (x2.1 * pow2Int x1.2) * (y2.1 * pow2Int y1.2) := by rw [hx, hy]
        _ = (x2.1 * y2.1) * (pow2Int x1.2 * pow2Int y1.2) := by
              rw [Int.mul_assoc x2.1, ← Int.mul_assoc (pow2Int x1.2), Int.mul_comm (pow2Int x1.2) y2.1,
                  Int.mul_assoc y2.1, ← Int.mul_assoc x2.1]))

private def dyadicRingHalf : RingHalf where
  carrier := Dyadic
  zero := dMk 0 0
  one := dMk 1 0
  half := dMk 1 1
  add := dAdd
  neg := dNeg
  mul := dMul
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
      change ((x.1 * pow2Int y.2 + y.1 * pow2Int x.2) * pow2Int z.2 + z.1 * pow2Int (x.2 + y.2)) * pow2Int (x.2 + (y.2 + z.2)) =
        (x.1 * pow2Int (y.2 + z.2) + (y.1 * pow2Int z.2 + z.1 * pow2Int y.2) * pow2Int x.2) * pow2Int ((x.2 + y.2) + z.2)
      rw [Nat.add_assoc]
      apply congrArg (fun t => t * pow2Int (x.2 + (y.2 + z.2)))
      rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul, Int.add_assoc]
      congr 1
      · exact Int.mul_assoc x.1 (pow2Int y.2) (pow2Int z.2)
      · congr 1
        · rw [Int.mul_assoc, Int.mul_comm (pow2Int x.2), ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_comm (pow2Int x.2), ← Int.mul_assoc]))
  zero_add a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound (by
      change (0 * pow2Int x.2 + x.1 * pow2Int 0) * pow2Int x.2 = x.1 * pow2Int (0 + x.2)
      simp [pow2Int]))
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
      change (x.1 * pow2Int y.2 + y.1 * pow2Int x.2) * pow2Int (y.2 + x.2) =
        (y.1 * pow2Int x.2 + x.1 * pow2Int y.2) * pow2Int (x.2 + y.2)
      rw [Int.add_comm, Nat.add_comm]))
  add_left_neg a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound (by
      change ((-x.1) * pow2Int x.2 + x.1 * pow2Int x.2) * pow2Int 0 = 0 * pow2Int (x.2 + x.2)
      rw [← Int.add_mul, Int.add_left_neg]; simp))
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
      change (x.1 * y.1 * z.1) * pow2Int (x.2 + (y.2 + z.2)) =
        (x.1 * (y.1 * z.1)) * pow2Int ((x.2 + y.2) + z.2)
      rw [Int.mul_assoc x.1 y.1 z.1, Nat.add_assoc]))
  one_mul a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound (by
      change (1 * x.1) * pow2Int x.2 = x.1 * pow2Int (0 + x.2)
      simp))
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound (by
      change (x.1 * y.1) * pow2Int (y.2 + x.2) = (y.1 * x.1) * pow2Int (x.2 + y.2)
      rw [Int.mul_comm x.1 y.1, Nat.add_comm x.2 y.2]))
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound (by
      change (x.1 * (y.1 * pow2Int z.2 + z.1 * pow2Int y.2)) * pow2Int (x.2 + y.2 + (x.2 + z.2)) =
        (x.1 * y.1 * pow2Int (x.2 + z.2) + x.1 * z.1 * pow2Int (x.2 + y.2)) * pow2Int (x.2 + (y.2 + z.2))
      simp only [Int.mul_add, pow2Int_add, Int.add_mul]
      have h1 : x.1 * (y.1 * pow2Int z.2) * (pow2Int x.2 * pow2Int y.2 * (pow2Int x.2 * pow2Int z.2)) =
          x.1 * y.1 * (pow2Int x.2 * pow2Int z.2) * (pow2Int x.2 * (pow2Int y.2 * pow2Int z.2)) := by
        let A := x.1 * y.1
        let px := pow2Int x.2
        let py := pow2Int y.2
        let pz := pow2Int z.2
        rw [← Int.mul_assoc x.1 y.1 pz]
        calc A * pz * (px * py * (px * pz))
            = A * (pz * (px * py * (px * pz))) := Int.mul_assoc A pz _
          _ = A * ((px * pz) * (px * (py * pz))) := by
                apply congrArg (fun t => A * t)
                calc pz * (px * py * (px * pz))
                    = (px * pz) * (pz * (px * py)) := by
                        simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
                  _ = (px * pz) * (px * (py * pz)) := by
                        apply congrArg (fun t => (px * pz) * t)
                        rw [Int.mul_comm pz, Int.mul_assoc]
          _ = A * (px * pz) * (px * (py * pz)) := (Int.mul_assoc A _ _).symm
      have h2 : x.1 * (z.1 * pow2Int y.2) * (pow2Int x.2 * pow2Int y.2 * (pow2Int x.2 * pow2Int z.2)) =
          x.1 * z.1 * (pow2Int x.2 * pow2Int y.2) * (pow2Int x.2 * (pow2Int y.2 * pow2Int z.2)) := by
        let A := x.1 * z.1
        let px := pow2Int x.2
        let py := pow2Int y.2
        let pz := pow2Int z.2
        rw [← Int.mul_assoc x.1 z.1 py]
        calc A * py * (px * py * (px * pz))
            = A * (py * (px * py * (px * pz))) := Int.mul_assoc A py _
          _ = A * ((px * py) * (px * (py * pz))) := by
                apply congrArg (fun t => A * t)
                calc py * (px * py * (px * pz))
                    = (px * py) * (py * (px * pz)) := by
                        rw [← Int.mul_assoc py (px * py), Int.mul_comm py (px * py), Int.mul_assoc]
                  _ = (px * py) * (px * (py * pz)) := by
                        apply congrArg (fun t => (px * py) * t)
                        rw [← Int.mul_assoc py px pz, Int.mul_comm py px, Int.mul_assoc]
          _ = A * (px * py) * (px * (py * pz)) := (Int.mul_assoc A _ _).symm
      rw [h1, h2]))
  half_add_half := Quotient.sound (by
    change (1 * pow2Int 1 + 1 * pow2Int 1) * pow2Int 0 = 1 * pow2Int (1 + 1)
    decide)

private def dNonneg : Dyadic → Prop :=
  Quotient.lift (fun x => 0 ≤ x.1) (fun x y h => by
    apply propext
    have hpx := pow2Int_pos x.2
    have hpy := pow2Int_pos y.2
    change x.1 * pow2Int y.2 = y.1 * pow2Int x.2 at h
    constructor
    · intro hx
      have hmul : 0 ≤ x.1 * pow2Int y.2 := Int.mul_nonneg hx (by omega)
      rw [h] at hmul
      cases Decidable.em (0 ≤ y.1) with
      | inl hy => exact hy
      | inr hy =>
        have hlt : y.1 * pow2Int x.2 < 0 := Int.mul_neg_of_neg_of_pos (by omega) hpx
        omega
    · intro hy
      have hmul : 0 ≤ y.1 * pow2Int x.2 := Int.mul_nonneg hy (by omega)
      rw [← h] at hmul
      cases Decidable.em (0 ≤ x.1) with
      | inl hx => exact hx
      | inr hx =>
        have hlt : x.1 * pow2Int y.2 < 0 := Int.mul_neg_of_neg_of_pos (by omega) hpy
        omega)

private theorem isFormallyReal_dyadic : IsFormallyReal dyadicRingHalf := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := Quotient.exact h
    change (1 : Int) * pow2Int 0 = 0 * pow2Int 0 at he
    simp [pow2Int] at he
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y h => ?_) hab
    have he := Quotient.exact h
    change (x.1 * y.1) * pow2Int 0 = 0 * pow2Int (x.2 + y.2) at he
    simp [pow2Int] at he
    rcases Int.mul_eq_zero.mp he with hx | hy
    · left; exact Quotient.sound (by change x.1 * pow2Int 0 = 0 * pow2Int x.2; simp [hx])
    · right; exact Quotient.sound (by change y.1 * pow2Int 0 = 0 * pow2Int y.2; simp [hy])
  · have hsq_nn : ∀ a : Dyadic, dNonneg (dMul a a) := fun a =>
      Quotient.inductionOn a (fun x => by
        change 0 ≤ x.1 * x.1
        cases Decidable.em (0 ≤ x.1) with
        | inl h => exact Int.mul_nonneg h h
        | inr h => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega)))
    have hadd_nn : ∀ a b : Dyadic, dNonneg a → dNonneg b → dNonneg (dAdd a b) := fun a b =>
      Quotient.inductionOn₂ a b (fun x y hx hy => by
        change 0 ≤ x.1 * pow2Int y.2 + y.1 * pow2Int x.2
        have h1 : 0 ≤ x.1 * pow2Int y.2 := Int.mul_nonneg hx (by have := pow2Int_pos y.2; omega)
        have h2 : 0 ≤ y.1 * pow2Int x.2 := Int.mul_nonneg hy (by have := pow2Int_pos x.2; omega)
        omega)
    have hadd_zero : ∀ a b : Dyadic, dNonneg a → dNonneg b → dAdd a b = dMk 0 0 →
        a = dMk 0 0 ∧ b = dMk 0 0 := fun a b =>
      Quotient.inductionOn₂ a b (fun x y hx hy h0 => by
        have he := Quotient.exact h0
        change (x.1 * pow2Int y.2 + y.1 * pow2Int x.2) * pow2Int 0 = 0 * pow2Int (x.2 + y.2) at he
        rw [show pow2Int 0 = 1 from rfl, Int.mul_one, Int.zero_mul] at he
        have h1 : 0 ≤ x.1 * pow2Int y.2 := Int.mul_nonneg hx (by have := pow2Int_pos y.2; omega)
        have h2 : 0 ≤ y.1 * pow2Int x.2 := Int.mul_nonneg hy (by have := pow2Int_pos x.2; omega)
        have hz1 : x.1 * pow2Int y.2 = 0 := by omega
        have hz2 : y.1 * pow2Int x.2 = 0 := by omega
        have hpy : pow2Int y.2 ≠ 0 := by have := pow2Int_pos y.2; omega
        have hpx : pow2Int x.2 ≠ 0 := by have := pow2Int_pos x.2; omega
        have hx0 : x.1 = 0 := (Int.mul_eq_zero.mp hz1).resolve_right hpy
        have hy0 : y.1 = 0 := (Int.mul_eq_zero.mp hz2).resolve_right hpx
        exact ⟨Quotient.sound (by change x.1 * pow2Int 0 = 0 * pow2Int x.2; simp [hx0]),
               Quotient.sound (by change y.1 * pow2Int 0 = 0 * pow2Int y.2; simp [hy0])⟩)
    have hsq_zero : ∀ a : Dyadic, dMul a a = dMk 0 0 → a = dMk 0 0 := fun a =>
      Quotient.inductionOn a (fun x h0 => by
        have he := Quotient.exact h0
        change (x.1 * x.1) * pow2Int 0 = 0 * pow2Int (x.2 + x.2) at he
        simp [pow2Int] at he
        have hx0 : x.1 = 0 := by rcases Int.mul_eq_zero.mp he with h | h <;> exact h
        exact Quotient.sound (by change x.1 * pow2Int 0 = 0 * pow2Int x.2; simp [hx0]))
    have hsum_nn : ∀ (n : Nat) (f : Fin n → Dyadic),
        dNonneg (rSum dyadicRingHalf (fun i => dMul (f i) (f i))) := by
      intro n f
      induction n with
      | zero => exact Int.le_refl 0
      | succ n ih => exact hadd_nn _ _ (ih _) (hsq_nn _)
    intro n
    induction n with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ n ih =>
      intro f hsum i
      change dAdd (rSum dyadicRingHalf (fun j : Fin n => dMul (f j.castSucc) (f j.castSucc)))
        (dMul (f ⟨n, Nat.lt_succ_self n⟩) (f ⟨n, Nat.lt_succ_self n⟩)) = dMk 0 0 at hsum
      have ⟨hpref, hlast⟩ := hadd_zero _ _ (hsum_nn n (fun j => f j.castSucc)) (hsq_nn _) hsum
      cases Decidable.em (i.1 < n) with
      | inl hlt =>
        have hi : i = (⟨i.1, hlt⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hi]
        exact ih (fun j => f j.castSucc) hpref ⟨i.1, hlt⟩
      | inr hge =>
        have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.1 = n by omega)
        rw [hi]
        exact hsq_zero _ hlast

/-! ### 7. Exact Period-8 Sharpness over Formally Real Rings (Part 3b) -/

private def applyVec {R : RingHalf} {A B : SuperAlg R}
    (f : SuperAlgHom A B) (x : Fin A.dim → R.carrier) : Fin B.dim → R.carrier :=
  fun k => rSum R (fun i => R.mul (x i) (f.mat i k))

private theorem applyVec_zero {R : RingHalf} {A B : SuperAlg R} (f : SuperAlgHom A B) :
    applyVec f (fun _ => R.zero) = (fun _ => R.zero) := by
  funext k; unfold applyVec
  rw [rSum_congr R (fun i => r_zero_mul R (f.mat i k)), rSum_zero]

private theorem applyVec_unit {R : RingHalf} {A B : SuperAlg R} (f : SuperAlgHom A B) :
    applyVec f A.unit = B.unit := by
  funext k; exact f.map_unit k

private theorem applyVec_homog {R : RingHalf} {A B : SuperAlg R}
    (f : SuperAlgHom A B) {p : Bool} {x : Fin A.dim → R.carrier}
    (hx : IsHomog A p x) : IsHomog B p (applyVec f x) := by
  intro k hk
  cases Decidable.em (B.deg k = p) with
  | inl he => exact he
  | inr hne =>
    exfalso
    apply hk
    unfold applyVec
    rw [rSum_congr R (fun i => by
      cases Classical.em (x i = R.zero) with
      | inl hxz => rw [hxz, r_zero_mul]
      | inr hxnz =>
        cases Classical.em (f.mat i k = R.zero) with
        | inl hfz => rw [hfz, r_mul_zero]
        | inr hfnz =>
          exfalso; apply hne
          rw [f.graded i k hfnz, hx i hxnz]), rSum_zero]

private theorem applyVec_algMul {R : RingHalf} {A B : SuperAlg R}
    (f : SuperAlgHom A B) (x y : Fin A.dim → R.carrier) :
    applyVec f (algMul A x y) = algMul B (applyVec f x) (applyVec f y) := by
  funext m
  unfold applyVec algMul
  have h1 : rSum R (fun k => R.mul (rSum R (fun i => rSum R (fun j => R.mul (R.mul (x i) (y j)) (A.mul i j k)))) (f.mat k m)) =
      rSum R (fun i => rSum R (fun j => rSum R (fun p => rSum R (fun q =>
        R.mul (R.mul (x i) (y j)) (R.mul (R.mul (f.mat i p) (f.mat j q)) (B.mul p q m)))))) := by
    rw [rSum_congr R (fun k => rSum_mul_right R (f.mat k m) _), rSum_swap R]
    apply rSum_congr R; intro i
    rw [rSum_congr R (fun k => rSum_mul_right R (f.mat k m) _), rSum_swap R]
    apply rSum_congr R; intro j
    rw [rSum_congr R (fun k => R.mul_assoc (R.mul (x i) (y j)) (A.mul i j k) (f.mat k m)),
        ← rSum_mul_left R (R.mul (x i) (y j)), f.map_mul i j m,
        rSum_mul_left R (R.mul (x i) (y j))]
    apply rSum_congr R; intro p
    exact rSum_mul_left R (R.mul (x i) (y j)) _
  have h2 : rSum R (fun p => rSum R (fun q =>
        R.mul (R.mul (rSum R (fun i => R.mul (x i) (f.mat i p)))
                     (rSum R (fun j => R.mul (y j) (f.mat j q)))) (B.mul p q m))) =
      rSum R (fun p => rSum R (fun q => rSum R (fun i => rSum R (fun j =>
        R.mul (R.mul (x i) (y j)) (R.mul (R.mul (f.mat i p) (f.mat j q)) (B.mul p q m)))))) := by
    apply rSum_congr R; intro p
    apply rSum_congr R; intro q
    rw [rSum_mul_right R (rSum R (fun j => R.mul (y j) (f.mat j q))), rSum_mul_right R (B.mul p q m)]
    apply rSum_congr R; intro i
    rw [rSum_mul_left R (R.mul (x i) (f.mat i p)), rSum_mul_right R (B.mul p q m)]
    apply rSum_congr R; intro j
    rw [← R.mul_assoc (R.mul (x i) (y j)) (R.mul (f.mat i p) (f.mat j q)) (B.mul p q m)]
    apply congrArg (fun t => R.mul t (B.mul p q m))
    rw [R.mul_assoc (x i) (f.mat i p), ← R.mul_assoc (f.mat i p) (y j),
        R.mul_comm (f.mat i p) (y j), R.mul_assoc (y j) (f.mat i p),
        ← R.mul_assoc (x i) (y j)]
  rw [h1, h2]
  rw [rSum_congr R (fun i => rSum_swap R (fun j p => _)), rSum_swap R]
  apply rSum_congr R; intro p
  rw [rSum_congr R (fun i => rSum_swap R (fun j q => _)), rSum_swap R]

private theorem applyVec_inv_left {R : RingHalf} {A B : SuperAlg R}
    (φ : SuperAlgIso A B) (x : Fin A.dim → R.carrier) :
    applyVec φ.invHom (applyVec φ.toHom x) = x := by
  funext j
  unfold applyVec
  rw [rSum_congr R (fun k => rSum_mul_right R (φ.invHom.mat k j) _), rSum_swap R]
  rw [rSum_congr R (fun i => by
    rw [rSum_congr R (fun k => R.mul_assoc (x i) (φ.toHom.mat i k) (φ.invHom.mat k j)),
        ← rSum_mul_left R (x i),
        show rSum R (fun k => R.mul (φ.toHom.mat i k) (φ.invHom.mat k j)) = compMat φ.toHom.mat φ.invHom.mat i j from rfl,
        φ.left_inv i j])]
  rw [rSum_congr R (g := fun i => if i = j then x i else R.zero) (fun i => by
    cases Decidable.em (i = j) with
    | inl h => rw [if_pos h, r_mul_one, if_pos h]
    | inr h => rw [if_neg h, r_mul_zero, if_neg h])]
  exact rSum_ite_eq R j x

private theorem clMinus_no_odd_sq_one {R : RingHalf} (hR : IsFormallyReal R)
    (x : Fin 2 → R.carrier) (hx : IsHomog (clMinus R) true x) :
    algMul (clMinus R) x x ≠ (clMinus R).unit := by
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  intro hsq
  have hx0 : x i0 = R.zero := by
    cases Classical.em (x i0 = R.zero) with
    | inl hz => exact hz
    | inr hnz =>
      have hd := hx i0 hnz
      change false = true at hd
      exact Bool.noConfusion hd
  have h0 := congrFun hsq i0
  unfold algMul at h0
  change R.add (R.add R.zero
      (R.add (R.add R.zero (R.mul (R.mul (x i0) (x i0)) ((clMinus R).mul i0 i0 i0)))
             (R.mul (R.mul (x i0) (x i1)) ((clMinus R).mul i0 i1 i0))))
      (R.add (R.add R.zero (R.mul (R.mul (x i1) (x i0)) ((clMinus R).mul i1 i0 i0)))
             (R.mul (R.mul (x i1) (x i1)) ((clMinus R).mul i1 i1 i0))) = R.one at h0
  have hm11 : (clMinus R).mul i1 i1 i0 = R.neg R.one := by dsimp [clMinus, i0, i1]
  rw [hx0, hm11, r_zero_mul, r_mul_zero, r_zero_mul, r_zero_mul, r_zero_mul, r_zero_mul,
      R.zero_add, R.zero_add, R.zero_add, R.zero_add, R.zero_add, r_mul_neg, r_mul_one] at h0
  have hsum : rSum R (fun i : Fin 2 => R.mul ((fun j : Fin 2 => if j.1 = 0 then x i1 else R.one) i)
      ((fun j : Fin 2 => if j.1 = 0 then x i1 else R.one) i)) = R.zero := by
    change R.add (R.add R.zero (R.mul (x i1) (x i1))) (R.mul R.one R.one) = R.zero
    rw [R.zero_add, R.one_mul, ← h0, r_add_right_neg]
  have h10 := hR.2.2 2 (fun j : Fin 2 => if j.1 = 0 then x i1 else R.one) hsum i1
  exact hR.1 h10

private theorem rSum_fin4 (R : RingHalf) (f : Fin 4 → R.carrier) :
    rSum R f = R.add (R.add (R.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) := by
  change R.add (R.add (R.add (R.add R.zero (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) = _
  rw [R.zero_add]

private theorem mat11_has_odd_sq_one {R : RingHalf} (M11 : SuperAlg R) (hM : IsMatSuper 1 1 M11) :
    ∃ u : Fin M11.dim → R.carrier, IsHomog M11 true u ∧ algMul M11 u u = M11.unit := by
  let u0 : Fin 4 → R.carrier := fun i => if i.1 = 1 ∨ i.1 = 2 then R.one else R.zero
  have hu0_homog : IsHomog (matSuper R 1 1) true u0 := by
    intro (i : Fin 4) hi
    have h4 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    rcases i with ⟨iv, hiv⟩
    rcases h4 with rfl | rfl | rfl | rfl
    · exfalso; exact hi rfl
    · change matSuperDeg 1 1 ⟨1, hiv⟩ = true
      exact (by decide : matSuperDeg 1 1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩ = true)
    · change matSuperDeg 1 1 ⟨2, hiv⟩ = true
      exact (by decide : matSuperDeg 1 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩ = true)
    · exfalso; exact hi rfl
  have hu0_sq : algMul (matSuper R 1 1) u0 u0 = (matSuper R 1 1).unit := by
    funext (k : Fin 4)
    unfold algMul
    change rSum R (fun i : Fin 4 => rSum R (fun j : Fin 4 => R.mul (R.mul (u0 i) (u0 j)) (matSuperMul R 1 1 i j k))) = matSuperUnit R 1 1 k
    rw [rSum_fin4, rSum_fin4, rSum_fin4, rSum_fin4, rSum_fin4]
    have h3 : ¬ ((3 : Fin 4).1 = 1 ∨ (3 : Fin 4).1 = 2) := by decide
    have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    rcases k with ⟨kv, hkv⟩
    rcases h4 with rfl | rfl | rfl | rfl <;>
      simp [u0, matSuperMul, matSuperUnit, fstFin, sndFin, h3,
            R.zero_add, r_add_zero, R.one_mul, r_mul_one, r_mul_zero]
  rcases matSuperSpecIso hM with ⟨φ⟩
  refine ⟨applyVec φ.invHom u0, applyVec_homog φ.invHom hu0_homog, ?_⟩
  rw [← applyVec_algMul φ.invHom u0 u0, hu0_sq, applyVec_unit]

private theorem algMul_assoc {R : RingHalf} (A : SuperAlg R)
    (x y z : Fin A.dim → R.carrier) :
    algMul A (algMul A x y) z = algMul A x (algMul A y z) := by
  funext m
  unfold algMul
  have hL : rSum R (fun r => rSum R (fun k =>
        R.mul (R.mul (rSum R (fun i => rSum R (fun j => R.mul (R.mul (x i) (y j)) (A.mul i j r)))) (z k)) (A.mul r k m))) =
      rSum R (fun i => rSum R (fun j => rSum R (fun k =>
        R.mul (R.mul (R.mul (x i) (y j)) (z k)) (rSum R (fun r => R.mul (A.mul i j r) (A.mul r k m)))))) := by
    have hs1 : rSum R (fun r => rSum R (fun k =>
          R.mul (R.mul (rSum R (fun i => rSum R (fun j => R.mul (R.mul (x i) (y j)) (A.mul i j r)))) (z k)) (A.mul r k m))) =
        rSum R (fun r => rSum R (fun k => rSum R (fun i => rSum R (fun j =>
          R.mul (R.mul (R.mul (x i) (y j)) (z k)) (R.mul (A.mul i j r) (A.mul r k m)))))) := by
      apply rSum_congr R; intro r
      apply rSum_congr R; intro k
      rw [rSum_mul_right R (z k), rSum_mul_right R (A.mul r k m)]
      apply rSum_congr R; intro i
      rw [rSum_mul_right R (z k), rSum_mul_right R (A.mul r k m)]
      apply rSum_congr R; intro j
      rw [R.mul_assoc (R.mul (R.mul (x i) (y j)) (A.mul i j r)) (z k) (A.mul r k m),
          R.mul_assoc (R.mul (x i) (y j)) (A.mul i j r),
          ← R.mul_assoc (A.mul i j r) (z k) (A.mul r k m),
          R.mul_comm (A.mul i j r) (z k),
          R.mul_assoc (z k) (A.mul i j r) (A.mul r k m),
          ← R.mul_assoc (R.mul (x i) (y j)) (z k)]
    rw [hs1]
    rw [rSum_congr R (fun r => rSum_swap R (fun k i => _)), rSum_swap R]
    apply rSum_congr R; intro i
    rw [rSum_congr R (fun r => rSum_swap R (fun k j => _)), rSum_swap R]
    apply rSum_congr R; intro j
    rw [rSum_swap R]
    apply rSum_congr R; intro k
    exact (rSum_mul_left R (R.mul (R.mul (x i) (y j)) (z k)) _).symm
  have hR : rSum R (fun i => rSum R (fun s =>
        R.mul (R.mul (x i) (rSum R (fun j => rSum R (fun k => R.mul (R.mul (y j) (z k)) (A.mul j k s))))) (A.mul i s m))) =
      rSum R (fun i => rSum R (fun j => rSum R (fun k =>
        R.mul (R.mul (R.mul (x i) (y j)) (z k)) (rSum R (fun s => R.mul (A.mul j k s) (A.mul i s m)))))) := by
    apply rSum_congr R; intro i
    have hs1 : rSum R (fun s =>
          R.mul (R.mul (x i) (rSum R (fun j => rSum R (fun k => R.mul (R.mul (y j) (z k)) (A.mul j k s))))) (A.mul i s m)) =
        rSum R (fun s => rSum R (fun j => rSum R (fun k =>
          R.mul (R.mul (R.mul (x i) (y j)) (z k)) (R.mul (A.mul j k s) (A.mul i s m))))) := by
      apply rSum_congr R; intro s
      rw [rSum_mul_left R (x i), rSum_mul_right R (A.mul i s m)]
      apply rSum_congr R; intro j
      rw [rSum_mul_left R (x i), rSum_mul_right R (A.mul i s m)]
      apply rSum_congr R; intro k
      rw [R.mul_assoc (R.mul (x i) (y j)) (z k),
          R.mul_assoc (x i) (y j),
          R.mul_assoc (x i) (R.mul (R.mul (y j) (z k)) (A.mul j k s)) (A.mul i s m),
          R.mul_assoc (R.mul (y j) (z k)) (A.mul j k s) (A.mul i s m),
          R.mul_assoc (y j) (z k)]
    rw [hs1, rSum_swap R]
    apply rSum_congr R; intro j
    rw [rSum_swap R]
    apply rSum_congr R; intro k
    exact (rSum_mul_left R (R.mul (R.mul (x i) (y j)) (z k)) _).symm
  rw [hL, hR]
  apply rSum_congr R; intro i
  apply rSum_congr R; intro j
  apply rSum_congr R; intro k
  rw [A.mul_assoc i j k m]

private def qConj (R : RingHalf) (v : Fin 4 → R.carrier) : Fin 4 → R.carrier :=
  fun i => if i.1 = 0 then v i else R.neg (v i)

private def qNorm (R : RingHalf) (v : Fin 4 → R.carrier) : R.carrier :=
  R.add (R.add (R.add (R.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩))
                      (R.mul (v ⟨1, by omega⟩) (v ⟨1, by omega⟩)))
               (R.mul (v ⟨2, by omega⟩) (v ⟨2, by omega⟩)))
        (R.mul (v ⟨3, by omega⟩) (v ⟨3, by omega⟩))

private theorem qMul_fin4 (R : RingHalf) (x y : Fin 4 → R.carrier) (k : Fin 4) :
    algMul (quatAlg R) x y k =
      let x0 := x ⟨0, by omega⟩; let x1 := x ⟨1, by omega⟩; let x2 := x ⟨2, by omega⟩; let x3 := x ⟨3, by omega⟩
      let y0 := y ⟨0, by omega⟩; let y1 := y ⟨1, by omega⟩; let y2 := y ⟨2, by omega⟩; let y3 := y ⟨3, by omega⟩
      match k.1 with
      | 0 => R.add (R.add (R.add (R.mul x0 y0) (R.neg (R.mul x1 y1))) (R.neg (R.mul x2 y2))) (R.neg (R.mul x3 y3))
      | 1 => R.add (R.add (R.add (R.mul x0 y1) (R.mul x1 y0)) (R.mul x2 y3)) (R.neg (R.mul x3 y2))
      | 2 => R.add (R.add (R.add (R.mul x0 y2) (R.neg (R.mul x1 y3))) (R.mul x2 y0)) (R.mul x3 y1)
      | _ => R.add (R.add (R.add (R.mul x0 y3) (R.mul x1 y2)) (R.neg (R.mul x2 y1))) (R.mul x3 y0) := by
  unfold algMul
  change rSum R (fun i : Fin 4 => rSum R (fun j : Fin 4 => R.mul (R.mul (x i) (y j)) (quatMulTable R i j k))) = _
  rw [rSum_fin4, rSum_fin4, rSum_fin4, rSum_fin4, rSum_fin4]
  have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  rcases k with ⟨kv, hkv⟩
  rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [quatMulTable, R.zero_add, r_add_zero, r_mul_zero, r_mul_one, r_mul_neg]

private theorem r_add4_perm1 (R : RingHalf) (a b c d : R.carrier) :
    R.add (R.add (R.add a b) c) d = R.add (R.add (R.add b a) d) c := by
  rw [R.add_comm a b, R.add_assoc (R.add b a), R.add_comm c d, ← R.add_assoc]

private theorem r_add4_perm2 (R : RingHalf) (a b c d : R.carrier) :
    R.add (R.add (R.add a b) c) d = R.add (R.add (R.add c d) a) b := by
  rw [R.add_assoc (R.add a b), R.add_comm (R.add a b) (R.add c d), ← R.add_assoc]

private theorem qConj_algMul (R : RingHalf) (x y : Fin 4 → R.carrier) :
    qConj R (algMul (quatAlg R) x y) = algMul (quatAlg R) (qConj R y) (qConj R x) := by
  funext (k : Fin 4)
  have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  rcases k with ⟨kv, hkv⟩
  rcases h4 with rfl | rfl | rfl | rfl
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_neg_mul_neg]
    rw [R.mul_comm (y ⟨0, _⟩) (x ⟨0, _⟩), R.mul_comm (y ⟨1, _⟩) (x ⟨1, _⟩),
        R.mul_comm (y ⟨2, _⟩) (x ⟨2, _⟩), R.mul_comm (y ⟨3, _⟩) (x ⟨3, _⟩)]
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_mul, r_neg_add, r_neg_neg]
    rw [R.mul_comm (y ⟨0, _⟩) (x ⟨1, _⟩), R.mul_comm (y ⟨1, _⟩) (x ⟨0, _⟩),
        R.mul_comm (y ⟨2, _⟩) (x ⟨3, _⟩), R.mul_comm (y ⟨3, _⟩) (x ⟨2, _⟩)]
    exact r_add4_perm1 R _ _ _ _
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_mul, r_neg_add, r_neg_neg]
    rw [R.mul_comm (y ⟨0, _⟩) (x ⟨2, _⟩), R.mul_comm (y ⟨1, _⟩) (x ⟨3, _⟩),
        R.mul_comm (y ⟨2, _⟩) (x ⟨0, _⟩), R.mul_comm (y ⟨3, _⟩) (x ⟨1, _⟩)]
    exact r_add4_perm2 R _ _ _ _
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_mul, r_neg_add, r_neg_neg]
    rw [R.mul_comm (y ⟨0, _⟩) (x ⟨3, _⟩), R.mul_comm (y ⟨1, _⟩) (x ⟨2, _⟩),
        R.mul_comm (y ⟨2, _⟩) (x ⟨1, _⟩), R.mul_comm (y ⟨3, _⟩) (x ⟨0, _⟩)]
    rw [r_add4_perm2 R, r_add4_perm1 R]

private theorem qMul_qConj (R : RingHalf) (v : Fin 4 → R.carrier) :
    algMul (quatAlg R) v (qConj R v) = fun i => if i.1 = 0 then qNorm R v else R.zero := by
  funext (k : Fin 4)
  have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  rcases k with ⟨kv, hkv⟩
  rcases h4 with rfl | rfl | rfl | rfl
  · simp only [qConj, qNorm, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_neg]
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_neg]
    rw [R.mul_comm (v ⟨1, _⟩) (v ⟨0, _⟩), R.mul_comm (v ⟨3, _⟩) (v ⟨2, _⟩),
        R.add_left_neg, R.zero_add, R.add_left_neg]
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_neg]
    rw [R.mul_comm (v ⟨2, _⟩) (v ⟨0, _⟩), R.mul_comm (v ⟨3, _⟩) (v ⟨1, _⟩),
        R.add_assoc (R.neg (R.mul (v ⟨0, _⟩) (v ⟨2, _⟩))),
        R.add_comm (R.mul (v ⟨1, _⟩) (v ⟨3, _⟩)) (R.mul (v ⟨0, _⟩) (v ⟨2, _⟩)),
        ← R.add_assoc, R.add_left_neg, R.zero_add, r_add_right_neg]
  · simp only [qConj, qMul_fin4, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_mul_neg, r_neg_neg]
    rw [R.mul_comm (v ⟨3, _⟩) (v ⟨0, _⟩), R.mul_comm (v ⟨2, _⟩) (v ⟨1, _⟩),
        R.add_assoc (R.neg (R.mul (v ⟨0, _⟩) (v ⟨3, _⟩))),
        R.add_left_neg, r_add_zero, R.add_left_neg]

private theorem qMul_scalar_left (R : RingHalf) (c : R.carrier) (v : Fin 4 → R.carrier) :
    algMul (quatAlg R) (fun i => if i.1 = 0 then c else R.zero) v = fun i => R.mul c (v i) := by
  funext (k : Fin 4)
  have h4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  rcases k with ⟨kv, hkv⟩
  refine (qMul_fin4 R (fun i => if i.1 = 0 then c else R.zero) v ⟨kv, hkv⟩).trans ?_
  rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega,
      ↓reduceIte, r_zero_mul, r_neg_zero, r_add_zero]

private theorem quatAlg_norm_mul (R : RingHalf) (x y : Fin 4 → R.carrier) :
    qNorm R (algMul (quatAlg R) x y) = R.mul (qNorm R x) (qNorm R y) := by
  have h1 : algMul (quatAlg R) (algMul (quatAlg R) x y) (qConj R (algMul (quatAlg R) x y)) =
      fun i => if i.1 = 0 then qNorm R (algMul (quatAlg R) x y) else R.zero :=
    qMul_qConj R (algMul (quatAlg R) x y)
  have h2 : algMul (quatAlg R) (algMul (quatAlg R) x y) (qConj R (algMul (quatAlg R) x y)) =
      fun i => R.mul (qNorm R y) (if i.1 = 0 then qNorm R x else R.zero) := by
    rw [qConj_algMul, algMul_assoc (quatAlg R) x y (algMul (quatAlg R) (qConj R y) (qConj R x)),
        ← algMul_assoc (quatAlg R) y (qConj R y) (qConj R x),
        qMul_qConj, qMul_scalar_left]
    funext (k : Fin 4)
    have hpull : algMul (quatAlg R) x (fun i => R.mul (qNorm R y) (qConj R x i)) k =
        R.mul (qNorm R y) (algMul (quatAlg R) x (qConj R x) k) := by
      unfold algMul
      rw [rSum_mul_left R (qNorm R y)]
      apply rSum_congr R; intro i
      rw [rSum_mul_left R (qNorm R y)]
      apply rSum_congr R; intro j
      rw [← R.mul_assoc (qNorm R y), ← R.mul_assoc (x i) (qNorm R y) (qConj R x j),
          R.mul_comm (x i) (qNorm R y), R.mul_assoc (qNorm R y) (x i) (qConj R x j)]
    exact hpull.trans (congrArg (R.mul (qNorm R y)) (congrFun (qMul_qConj R x) k))
  have h0 := congrFun (h1.symm.trans h2) (⟨0, by omega⟩ : Fin 4)
  dsimp only at h0
  rw [R.mul_comm] at h0
  exact h0

private theorem quatAlg_no_zero_divisors {R : RingHalf} (hR : IsFormallyReal R)
    (H : SuperAlg R) (hH : IsQuatAlg H) (x y : Fin H.dim → R.carrier)
    (hxy : algMul H x y = (fun _ => R.zero)) :
    (∀ i, x i = R.zero) ∨ (∀ i, y i = R.zero) := by
  rcases quatSpecIso hH with ⟨φ⟩
  let x' := applyVec φ.toHom x
  let y' := applyVec φ.toHom y
  have hxy' : algMul (quatAlg R) x' y' = (fun _ => R.zero) := by
    rw [← applyVec_algMul, hxy, applyVec_zero]
  have hnorm := quatAlg_norm_mul R x' y'
  rw [hxy'] at hnorm
  have h0 : R.mul (qNorm R x') (qNorm R y') = R.zero := by
    rw [← hnorm]; unfold qNorm
    rw [r_mul_zero, R.zero_add, R.zero_add, R.zero_add]
  have hsum4 : ∀ v : Fin 4 → R.carrier,
      R.add (R.add (R.add (R.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩))
                          (R.mul (v ⟨1, by omega⟩) (v ⟨1, by omega⟩)))
                   (R.mul (v ⟨2, by omega⟩) (v ⟨2, by omega⟩)))
            (R.mul (v ⟨3, by omega⟩) (v ⟨3, by omega⟩)) = R.zero →
      ∀ j, v j = R.zero := by
    intro v hv
    apply hR.2.2 4 v
    change R.add (R.add (R.add (R.add R.zero (R.mul (v ⟨0, by omega⟩) (v ⟨0, by omega⟩)))
                               (R.mul (v ⟨1, by omega⟩) (v ⟨1, by omega⟩)))
                        (R.mul (v ⟨2, by omega⟩) (v ⟨2, by omega⟩)))
                 (R.mul (v ⟨3, by omega⟩) (v ⟨3, by omega⟩)) = R.zero
    rw [R.zero_add]
    exact hv
  rcases hR.2.1 _ _ h0 with hx'0 | hy'0
  · left
    have hzero : x' = fun _ => R.zero := funext (hsum4 x' hx'0)
    intro i
    have hback := congrFun (applyVec_inv_left φ x) i
    rw [show applyVec φ.toHom x = x' from rfl, hzero, applyVec_zero] at hback
    exact hback.symm
  · right
    have hzero : y' = fun _ => R.zero := funext (hsum4 y' hy'0)
    intro i
    have hback := congrFun (applyVec_inv_left φ y) i
    rw [show applyVec φ.toHom y = y' from rfl, hzero, applyVec_zero] at hback
    exact hback.symm

private theorem matSuper2_has_zero_divisors {R : RingHalf} (h10 : R.one ≠ R.zero)
    {p q : Nat} (hpq : p + q = 2) (M : SuperAlg R) (hM : IsMatSuper p q M) :
    ∃ x y : Fin M.dim → R.carrier,
      algMul M x y = (fun _ => R.zero) ∧ (∃ i, x i ≠ R.zero) ∧ (∃ j, y j ≠ R.zero) := by
  let x0 : Fin ((p + q) * (p + q)) → R.carrier := fun i => if i.1 = 0 then R.one else R.zero
  let y0 : Fin ((p + q) * (p + q)) → R.carrier := fun i => if i.1 = 3 then R.one else R.zero
  have hmul0 : algMul (matSuper R p q) x0 y0 = (fun _ => R.zero) := by
    funext (k : Fin ((p + q) * (p + q)))
    unfold algMul
    change rSum R (fun i : Fin ((p + q) * (p + q)) =>
      rSum R (fun j : Fin ((p + q) * (p + q)) => R.mul (R.mul (x0 i) (y0 j)) ((matSuper R p q).mul i j k))) = R.zero
    have h2pos : 0 < p + q := by omega
    rw [rSum_congr R (fun (i : Fin ((p + q) * (p + q))) => by
      rw [rSum_congr R (fun (j : Fin ((p + q) * (p + q))) => by
        cases Decidable.em (i.1 = 0) with
        | inl hi =>
          cases Decidable.em (j.1 = 3) with
          | inl hj =>
            have hmat : (matSuper R p q).mul i j k = R.zero := by
              have hm := matSuperMul_pos R p q h2pos i j k
              change matSuperMul R p q i j k = R.zero
              rw [hm]
              have hne : sndFin h2pos i ≠ fstFin h2pos j := fun he => by
                have hv := congrArg Fin.val he
                change i.1 % (p + q) = j.1 / (p + q) at hv
                rw [hi, hj, hpq] at hv
                omega
              have hnc : ¬ (sndFin h2pos i = fstFin h2pos j ∧ fstFin h2pos i = fstFin h2pos k ∧ sndFin h2pos j = sndFin h2pos k) :=
                fun hc => hne hc.1
              rw [if_neg hnc]
            rw [hmat, r_mul_zero]
          | inr hj =>
            have hyz : y0 j = R.zero := if_neg hj
            rw [hyz, r_mul_zero, r_zero_mul]
        | inr hi =>
          have hxz : x0 i = R.zero := if_neg hi
          rw [hxz, r_zero_mul, r_zero_mul]), rSum_zero]), rSum_zero]
  rcases matSuperSpecIso hM with ⟨φ⟩
  refine ⟨applyVec φ.invHom x0, applyVec φ.invHom y0, ?_, ?_, ?_⟩
  · rw [← applyVec_algMul φ.invHom x0 y0, hmul0, applyVec_zero]
  · cases Classical.em (∀ i, applyVec φ.invHom x0 i = R.zero) with
    | inl hall =>
      exfalso
      have hback := congrFun (applyVec_inv_left (isoSymm φ) x0) ⟨0, by show 0 < (p + q) * (p + q); rw [hpq]; omega⟩
      have hze : applyVec φ.invHom x0 = fun _ => R.zero := funext hall
      rw [show (isoSymm φ).toHom = φ.invHom from rfl, hze, applyVec_zero] at hback
      exact h10 hback.symm
    | inr hnot =>
      exact Classical.not_forall.mp hnot
  · cases Classical.em (∀ j, applyVec φ.invHom y0 j = R.zero) with
    | inl hall =>
      exfalso
      have hback := congrFun (applyVec_inv_left (isoSymm φ) y0) ⟨3, by show 3 < (p + q) * (p + q); rw [hpq]; omega⟩
      have hze : applyVec φ.invHom y0 = fun _ => R.zero := funext hall
      rw [show (isoSymm φ).toHom = φ.invHom from rfl, hze, applyVec_zero] at hback
      exact h10 hback.symm
    | inr hnot =>
      exact Classical.not_forall.mp hnot

private theorem quat_not_iso_mat2 {R : RingHalf} (hR : IsFormallyReal R)
    {p q : Nat} (hpq : p + q = 2) (H M : SuperAlg R) (hH : IsQuatAlg H) (hM : IsMatSuper p q M) :
    ¬ Nonempty (SuperAlgIso H M) := by
  rintro ⟨φ⟩
  rcases matSuper2_has_zero_divisors hR.1 hpq M hM with ⟨x, y, hxy, ⟨ix, hix⟩, ⟨iy, hiy⟩⟩
  have hxy' : algMul H (applyVec φ.invHom x) (applyVec φ.invHom y) = (fun _ => R.zero) := by
    rw [← applyVec_algMul, hxy, applyVec_zero]
  rcases quatAlg_no_zero_divisors hR H hH _ _ hxy' with hx0 | hy0
  · apply hix
    have hback := congrFun (applyVec_inv_left (isoSymm φ) x) ix
    rw [show (isoSymm φ).toHom = φ.invHom from rfl, funext hx0, applyVec_zero] at hback
    exact hback.symm
  · apply hiy
    have hback := congrFun (applyVec_inv_left (isoSymm φ) y) iy
    rw [show (isoSymm φ).toHom = φ.invHom from rfl, funext hy0, applyVec_zero] at hback
    exact hback.symm

/-! ### 8. Symmetric Monoidal 2-Groupoid Equivalence `Br_super(R) ≃ τ_{≤2} Pic(KO)` (Part 4) -/

private def boolToFin2 (b : Bool) : Fin 2 :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def superBrauerToPicKO : SymMon2Functor realSuperBrauer2Grp picKO2Grp where
  on0 := id
  on1 := boolToFin2
  on2 := boolToFin2
  map_zero0 := rfl
  map_add0 _ _ := rfl
  map_zero1 := rfl
  map_add1 a b := by cases a <;> cases b <;> rfl
  map_zero2 := rfl
  map_add2 a b := by cases a <;> cases b <;> rfl
  map_braid a b := by cases a <;> cases b <;> rfl

private theorem boolToFin2_bijective : IsBijective boolToFin2 := by
  constructor
  · intro x y h
    cases x <;> cases y <;> first | rfl | (exfalso; exact absurd (congrArg Fin.val h) (by decide))
  · intro y
    rcases y with ⟨yv, hyv⟩
    have h2 : yv = 0 ∨ yv = 1 := by omega
    rcases h2 with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-! ### 9. Main Theorem Assembly -/

end OMA.P_mo_186148

theorem OMA.solution : type_of% @OMA.S_mo_186148.main := by
  open OMA.S_mo_186148 OMA.P_mo_186148 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R A B
    exact ⟨gradedTensor A B, isGradedTensor_self A B⟩
  · intro R A B AB BA hAB hBA
    rcases tensorSpecIso hAB with ⟨eAB⟩
    rcases tensorSpecIso hBA with ⟨eBA⟩
    let φ := isoTrans eAB (isoTrans (braidIso A B) (isoSymm eBA))
    let ψ := isoSymm φ
    exact ⟨φ, ψ, φ.left_inv⟩
  · intro R A B C AB BC ABC1 ABC2 hAB hABC1 hBC hABC2
    rcases tensorSpecIso hAB with ⟨eAB⟩
    rcases tensorSpecIso hABC1 with ⟨eABC1⟩
    rcases tensorSpecIso hBC with ⟨eBC⟩
    rcases tensorSpecIso hABC2 with ⟨eABC2⟩
    let e1 := isoTrans eABC1 (tensorIso eAB (isoRefl C))
    let e2 := assocIso A B C
    let e3 := isoTrans (tensorIso (isoRefl A) (isoSymm eBC)) (isoSymm eABC2)
    exact ⟨isoTrans e1 (isoTrans e2 e3)⟩
  · intro R A UA hUA
    rcases tensorSpecIso hUA with ⟨eUA⟩
    exact ⟨isoTrans eUA (leftUnitorIso A)⟩
  · rintro R A A' B B' AB AB' hAB hAB' ⟨φ⟩ ⟨ψ⟩
    rcases tensorSpecIso hAB with ⟨eAB⟩
    rcases tensorSpecIso hAB' with ⟨eAB'⟩
    exact ⟨isoTrans eAB (isoTrans (tensorIso φ ψ) (isoSymm eAB'))⟩
  · intro R p q p' q'
    exact ⟨matSuper R p q, matSuper R p' q',
      gradedTensor (matSuper R p q) (matSuper R p' q'),
      matSuper R (p * p' + q * q') (p * q' + q * p'),
      isMatSuper_self R p q, isMatSuper_self R p' q',
      isGradedTensor_self _ _, isMatSuper_self R _ _,
      ⟨matSuperTensorIso R p q p' q'⟩⟩
  · intro R
    let C11 := gradedTensor (clPlus R) (clMinus R)
    let M11 := matSuper R 1 1
    let H := quatAlg R
    let C2 := gradedTensor (clMinus R) (clMinus R)
    let C4 := gradedTensor C2 C2
    let HM11 := gradedTensor H M11
    let HH := gradedTensor H H
    let M40 := matSuper R 4 0
    let C8 := gradedTensor C4 C4
    let M88 := matSuper R 8 8
    exact ⟨C11, M11, H, C2, C4, HM11, HH, M40, C8, M88,
      isGradedTensor_self _ _, isMatSuper_self R 1 1, isQuatAlg_self R,
      isGradedTensor_self _ _, isGradedTensor_self _ _,
      isGradedTensor_self _ _, isGradedTensor_self _ _,
      isMatSuper_self R 4 0, isGradedTensor_self _ _, isMatSuper_self R 8 8,
      ⟨cl11Mat11Iso R⟩, ⟨cl4QuatMat11Iso R⟩, ⟨quatSqMat40Iso R⟩, ⟨cl8Mat88Iso R⟩,
      cl8MoritaTrivial R⟩
  · exact ⟨dyadicRingHalf, isFormallyReal_dyadic⟩
  · intro R hR
    refine ⟨fun x hx => clMinus_no_odd_sq_one hR x hx, ?_, ?_⟩
    · intro M11 hM11
      refine ⟨mat11_has_odd_sq_one M11 hM11, ?_⟩
      rintro ⟨φ⟩
      rcases mat11_has_odd_sq_one M11 hM11 with ⟨u, hu, hsq⟩
      apply clMinus_no_odd_sq_one hR (applyVec φ.invHom u) (applyVec_homog φ.invHom hu)
      rw [← applyVec_algMul, hsq, applyVec_unit]
    · intro H hH
      exact ⟨fun x y hxy => quatAlg_no_zero_divisors hR H hH x y hxy,
             fun M20 hM20 => quat_not_iso_mat2 hR rfl H M20 hH hM20,
             fun M11 hM11 => quat_not_iso_mat2 hR rfl H M11 hH hM11⟩
  · exact ⟨superBrauerToPicKO, ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
           boolToFin2_bijective, boolToFin2_bijective⟩
