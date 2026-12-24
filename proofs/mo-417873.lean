import OMAStatements.S_mo_417873
import Mathlib

namespace W41R
open OMA.S_mo_417873

section core
variable (R : GradedCommRing)

lemma cast_heq' {a b : Int} (h : a = b) (x : R.G a) : HEq (h ▸ x : R.G b) x := by
  subst h; rfl

lemma assoc_heq {l m n : Int} (x : R.G l) (y : R.G m) (z : R.G n) :
    HEq (R.mul (R.mul x y) z) (R.mul x (R.mul y z)) :=
  (cast_heq' R (Int.add_assoc l m n) _).symm.trans (heq_of_eq (R.mul_assoc x y z))

lemma one_mul_heq {n : Int} (x : R.G n) : HEq (R.mul R.one x) x :=
  (cast_heq' R (Int.zero_add n) _).symm.trans (heq_of_eq (R.one_mul x))

lemma mul_one_heq {n : Int} (x : R.G n) : HEq (R.mul x R.one) x :=
  (cast_heq' R (Int.add_zero n) _).symm.trans (heq_of_eq (R.mul_one x))

lemma mul_congr_heq {a a' b b' : Int} {x : R.G a} {x' : R.G a'} {y : R.G b} {y' : R.G b'}
    (ha : a = a') (hb : b = b') (hx : HEq x x') (hy : HEq y y') :
    HEq (R.mul x y) (R.mul x' y') := by
  subst ha; subst hb
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

lemma add_congr_heq {a b : Int} (h : a = b) {x y : R.G a} {x' y' : R.G b}
    (hx : HEq x x') (hy : HEq y y') : HEq (R.add x y) (R.add x' y') := by
  subst h
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

lemma neg_congr_heq {a b : Int} (h : a = b) {x : R.G a} {x' : R.G b}
    (hx : HEq x x') : HEq (R.neg x) (R.neg x') := by
  subst h
  obtain rfl := eq_of_heq hx
  rfl

lemma zero_heq {a b : Int} (h : a = b) : HEq (R.zero a) (R.zero b) := by
  subst h; rfl

lemma add_self_eq_zero' {n : Int} (z : R.G n) (h : R.add z z = z) : z = R.zero n :=
  calc z = R.add (R.zero n) z := (R.zero_add z).symm
    _ = R.add (R.add (R.neg z) z) z := by rw [R.add_left_neg]
    _ = R.add (R.neg z) (R.add z z) := R.add_assoc _ _ _
    _ = R.add (R.neg z) z := by rw [h]
    _ = R.zero n := R.add_left_neg z

lemma mul_zero_left {m n : Int} (x : R.G n) : R.mul (R.zero m) x = R.zero (m + n) := by
  apply add_self_eq_zero'
  rw [← R.right_distrib, R.zero_add]

lemma mul_zero_right {m n : Int} (x : R.G m) : R.mul x (R.zero n) = R.zero (m + n) := by
  apply add_self_eq_zero'
  rw [← R.left_distrib, R.zero_add]

lemma mul_inv_heq {d : Int} (u : GradedUnit R d) : HEq (R.mul u.val u.inv) R.one :=
  (cast_heq' R (Int.add_right_neg d) _).symm.trans (heq_of_eq u.mul_inv)

lemma inv_mul_heq {d : Int} (u : GradedUnit R d) : HEq (R.mul u.inv u.val) R.one :=
  (cast_heq' R (Int.add_left_neg d) _).symm.trans (heq_of_eq u.inv_mul)

lemma odd_cond {d : Int} (hd : IsOdd d) : ((d * -d) % 2 == 0) = false := by
  have h1 : d % 2 = 1 := by unfold IsOdd at hd; omega
  have h2 : d * -d = 2 * (-(2 * (d / 2) * (d / 2) + 2 * (d / 2) + 1)) + 1 := by
    have : d = 2 * (d / 2) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have h3 : (d * -d) % 2 = 1 := by rw [h2]; omega
  rw [h3]; rfl

lemma one_eq_neg_one {d : Int} (hd : IsOdd d) (u : GradedUnit R d) : R.one = R.neg R.one := by
  have H := R.mul_comm_graded u.val u.inv
  rw [odd_cond hd] at H
  simp only [Bool.false_eq_true, if_false] at H
  apply eq_of_heq
  refine (mul_inv_heq R u).symm.trans ((heq_of_eq H).trans ?_)
  refine (cast_heq' R _ _).trans ?_
  exact neg_congr_heq R (Int.add_left_neg d) (inv_mul_heq R u)

lemma char_two {d : Int} (hd : IsOdd d) (u : GradedUnit R d) : IsCharTwo R := by
  have h11 : R.add R.one R.one = R.zero 0 := by
    have := R.add_left_neg R.one
    rw [← one_eq_neg_one R hd u] at this
    exact this
  intro n x
  apply eq_of_heq
  have hx : HEq x (R.mul R.one x) := (one_mul_heq R x).symm
  refine (add_congr_heq R (Int.zero_add n).symm hx hx).trans ?_
  rw [← R.right_distrib, h11, mul_zero_left]
  exact zero_heq R (Int.zero_add n)

lemma neg_eq_self' (h2 : IsCharTwo R) {n : Int} (z : R.G n) : R.neg z = z :=
  calc R.neg z = R.add (R.neg z) (R.zero n) := (R.add_zero _).symm
    _ = R.add (R.neg z) (R.add z z) := by rw [h2 n z]
    _ = R.add (R.add (R.neg z) z) z := (R.add_assoc _ _ _).symm
    _ = R.add (R.zero n) z := by rw [R.add_left_neg]
    _ = z := R.zero_add z

lemma strict_comm (h2 : IsCharTwo R) : IsStrictlyComm R := by
  intro m n x y
  rw [R.mul_comm_graded x y]
  split
  · rfl
  · rw [neg_eq_self' R h2]


lemma comm_heq (h2 : IsCharTwo R) {m n : Int} (x : R.G m) (y : R.G n) :
    HEq (R.mul x y) (R.mul y x) :=
  (heq_of_eq (strict_comm R h2 x y)).trans (cast_heq' R _ _)

lemma triv_of_two_unit {d : Int} (hd : IsOdd d) (u : GradedUnit R d) (h2u : TwoIsUnit R) :
    IsTrivial R := by
  obtain ⟨w, hw⟩ := h2u
  have h11 : R.add R.one R.one = R.zero 0 := char_two R hd u 0 R.one
  have hone : R.one = R.zero 0 := by
    rw [h11, mul_zero_left] at hw
    exact hw.symm
  intro n x
  apply eq_of_heq
  refine (one_mul_heq R x).symm.trans ?_
  rw [hone, mul_zero_left]
  exact zero_heq R (by omega)

lemma descend (N : Int) (hN : ∀ m : Int, m < N → ∀ y : R.G m, y = R.zero m)
    {e f : Int} (hef : e + f = 0) (a : R.G e) (b : R.G f) (hab : HEq (R.mul a b) R.one) :
    ∀ k : Nat, ∀ n : Int, ∀ x : R.G n, n + k * e < N → x = R.zero n := by
  intro k
  induction k with
  | zero => intro n x h; exact hN n (by simpa using h) x
  | succ k ih =>
    intro n x h
    have hk : ((k + 1 : Nat) : Int) * e = (k : Int) * e + e := by push_cast; ring
    have hy := ih (n + e) (R.mul x a) (by rw [hk] at h; linarith)
    apply eq_of_heq
    have h1 : HEq x (R.mul (R.mul x a) b) :=
      ((assoc_heq R x a b).trans ((mul_congr_heq R rfl hef (HEq.refl x) hab).trans
        (mul_one_heq R x))).symm
    rw [hy, mul_zero_left] at h1
    exact h1.trans (zero_heq R (by omega))

lemma ascend (M : Int) (hM : ∀ m : Int, M < m → ∀ y : R.G m, y = R.zero m)
    {e f : Int} (hef : e + f = 0) (a : R.G e) (b : R.G f) (hab : HEq (R.mul a b) R.one) :
    ∀ k : Nat, ∀ n : Int, ∀ x : R.G n, M < n + k * e → x = R.zero n := by
  intro k
  induction k with
  | zero => intro n x h; exact hM n (by simpa using h) x
  | succ k ih =>
    intro n x h
    have hk : ((k + 1 : Nat) : Int) * e = (k : Int) * e + e := by push_cast; ring
    have hy := ih (n + e) (R.mul x a) (by rw [hk] at h; linarith)
    apply eq_of_heq
    have h1 : HEq x (R.mul (R.mul x a) b) :=
      ((assoc_heq R x a b).trans ((mul_congr_heq R rfl hef (HEq.refl x) hab).trans
        (mul_one_heq R x))).symm
    rw [hy, mul_zero_left] at h1
    exact h1.trans (zero_heq R (by omega))

lemma triv_below {d : Int} (hd : d ≠ 0) (u : GradedUnit R d) (hb : IsBoundedBelow R) :
    IsTrivial R := by
  obtain ⟨N, hN⟩ := hb
  intro n x
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · apply descend R N hN (Int.add_right_neg d) u.val u.inv (mul_inv_heq R u)
      (n - N + 1).toNat n x
    have h1 : (n - N + 1 : Int) ≤ ((n - N + 1).toNat : Int) := Int.self_le_toNat _
    have h2 : (0 : Int) ≤ ((n - N + 1).toNat : Int) := by positivity
    nlinarith
  · apply descend R N hN (Int.add_left_neg d) u.inv u.val (inv_mul_heq R u)
      (n - N + 1).toNat n x
    have h1 : (n - N + 1 : Int) ≤ ((n - N + 1).toNat : Int) := Int.self_le_toNat _
    have h2 : (0 : Int) ≤ ((n - N + 1).toNat : Int) := by positivity
    nlinarith

lemma triv_above {d : Int} (hd : d ≠ 0) (u : GradedUnit R d) (hb : IsBoundedAbove R) :
    IsTrivial R := by
  obtain ⟨M, hM⟩ := hb
  intro n x
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · apply ascend R M hM (Int.add_left_neg d) u.inv u.val (inv_mul_heq R u)
      (M - n + 1).toNat n x
    have h1 : (M - n + 1 : Int) ≤ ((M - n + 1).toNat : Int) := Int.self_le_toNat _
    have h2 : (0 : Int) ≤ ((M - n + 1).toNat : Int) := by positivity
    nlinarith
  · apply ascend R M hM (Int.add_right_neg d) u.val u.inv (mul_inv_heq R u)
      (M - n + 1).toNat n x
    have h1 : (M - n + 1 : Int) ≤ ((M - n + 1).toNat : Int) := Int.self_le_toNat _
    have h2 : (0 : Int) ≤ ((M - n + 1).toNat : Int) := by positivity
    nlinarith


lemma powA (h2 : IsCharTwo R) (u : GradedUnit R 1) : ∀ k : Nat,
    HEq (R.mul (natPowUnit R u (k + 1)) (negSuccPowUnit R u k)) R.one := by
  intro k
  induction k with
  | zero =>
    show HEq (R.mul (R.mul R.one u.val) u.inv) R.one
    exact (mul_congr_heq R (by omega) rfl (one_mul_heq R u.val) HEq.rfl).trans (mul_inv_heq R u)
  | succ k ih =>
    show HEq (R.mul (R.mul (natPowUnit R u (k + 1)) u.val)
      (R.mul (negSuccPowUnit R u k) u.inv)) R.one
    have hQ : HEq (R.mul u.val (R.mul (negSuccPowUnit R u k) u.inv)) (negSuccPowUnit R u k) :=
      (assoc_heq R u.val (negSuccPowUnit R u k) u.inv).symm.trans
        ((mul_congr_heq R (Int.add_comm _ _) rfl (comm_heq R h2 u.val _) HEq.rfl).trans
          ((assoc_heq R _ u.val u.inv).trans
            ((mul_congr_heq R rfl (by omega) HEq.rfl (mul_inv_heq R u)).trans
              (mul_one_heq R _))))
    exact (assoc_heq R _ _ _).trans
      ((mul_congr_heq R rfl (by simp [Int.negSucc_eq]) HEq.rfl hQ).trans ih)

lemma powKey (h2 : IsCharTwo R) (u : GradedUnit R 1) (n : Int) :
    HEq (R.mul (intPowUnit R u n) (intPowUnit R u (-n))) R.one := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      show HEq (R.mul R.one R.one) R.one
      exact one_mul_heq R _
    | succ k =>
      show HEq (R.mul (natPowUnit R u (k + 1)) (negSuccPowUnit R u k)) R.one
      exact powA R h2 u k
  | negSucc k =>
    show HEq (R.mul (negSuccPowUnit R u k) (natPowUnit R u (k + 1))) R.one
    exact (comm_heq R h2 _ _).trans (powA R h2 u k)

lemma powKey' (h2 : IsCharTwo R) (u : GradedUnit R 1) (n : Int) :
    HEq (R.mul (intPowUnit R u (-n)) (intPowUnit R u n)) R.one :=
  (comm_heq R h2 _ _).trans (powKey R h2 u n)

lemma shift_part (u : GradedUnit R 1) (n : Int) :
    (∀ x : R.G 0, shiftToZero R u n (shiftFromZero R u n x) = x) ∧
    (∀ y : R.G n, shiftFromZero R u n (shiftToZero R u n y) = y) ∧
    (∀ x y : R.G 0, shiftFromZero R u n (R.add x y) =
      R.add (shiftFromZero R u n x) (shiftFromZero R u n y)) := by
  have h2 : IsCharTwo R := char_two R (by unfold IsOdd; decide) u
  refine ⟨fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · apply eq_of_heq
    unfold shiftToZero shiftFromZero
    refine (cast_heq' R _ _).trans ?_
    refine (mul_congr_heq R (Int.zero_add n).symm rfl (cast_heq' R _ _) HEq.rfl).trans ?_
    refine (assoc_heq R _ _ _).trans ?_
    refine (mul_congr_heq R rfl (Int.add_right_neg n) HEq.rfl (powKey R h2 u n)).trans ?_
    exact mul_one_heq R x
  · apply eq_of_heq
    unfold shiftToZero shiftFromZero
    refine (cast_heq' R _ _).trans ?_
    refine (mul_congr_heq R (Int.add_right_neg n).symm rfl (cast_heq' R _ _) HEq.rfl).trans ?_
    refine (assoc_heq R _ _ _).trans ?_
    refine (mul_congr_heq R rfl (Int.add_left_neg n) HEq.rfl (powKey' R h2 u n)).trans ?_
    exact mul_one_heq R y
  · apply eq_of_heq
    unfold shiftFromZero
    rw [R.right_distrib]
    refine (cast_heq' R _ _).trans ?_
    exact add_congr_heq R (Int.zero_add n) (cast_heq' R _ _).symm (cast_heq' R _ _).symm

end core


lemma bin_eq_bodd : ∀ n k : Nat, binomNatMod2 n k = Nat.bodd (n.choose k)
  | _, 0 => by simp [binomNatMod2]
  | 0, k + 1 => by simp [binomNatMod2]
  | n + 1, k + 1 => by
    rw [binomNatMod2, bin_eq_bodd n k, bin_eq_bodd n (k + 1), Nat.choose_succ_succ,
      Nat.bodd_add]

lemma bin_self (n : Nat) : binomNatMod2 n n = true := by
  rw [bin_eq_bodd, Nat.choose_self]; rfl

lemma binInt_eq (a : Int) (k : Nat) : binomIntMod2 a k = Int.bodd (Ring.choose a k) := by
  cases a with
  | ofNat m =>
    show binomNatMod2 m k = _
    rw [bin_eq_bodd, Int.ofNat_eq_coe, Ring.choose_natCast, Int.bodd_coe]
  | negSucc m =>
    show binomNatMod2 (m + k) k = _
    rw [bin_eq_bodd, Int.negSucc_eq, Ring.choose_neg]
    have h1 : ((m : Int) + 1 + (k : Int) - 1) = ((m + k : Nat) : Int) := by push_cast; ring
    rw [h1, Ring.choose_natCast]
    rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;>
      simp [h, Units.smul_def, Int.bodd_coe]

lemma foldXor_bodd (g : Nat → Int) : ∀ n : Nat,
    foldXor n (fun i => Int.bodd (g i)) = Int.bodd (∑ i ∈ Finset.range n, g i)
  | 0 => by simp [foldXor]
  | n + 1 => by
    rw [foldXor, foldXor_bodd g n, Finset.sum_range_succ, Int.bodd_add]

lemma foldXor_congr (f g : Nat → Bool) : ∀ n : Nat, (∀ i < n, f i = g i) →
    foldXor n f = foldXor n g
  | 0, _ => rfl
  | n + 1, h => by
    rw [foldXor, foldXor, foldXor_congr f g n (fun i hi => h i (by omega)), h n (by omega)]

lemma foldXor_and (c : Bool) (g : Nat → Bool) : ∀ n : Nat,
    foldXor n (fun i => c && g i) = (c && foldXor n g)
  | 0 => by simp [foldXor]
  | n + 1 => by
    rw [foldXor, foldXor, foldXor_and c g n]
    cases c <;> simp

lemma vandermonde2 (a b : Int) (k : Nat) :
    binomIntMod2 (a + b) k =
      foldXor (k + 1) (fun i => binomIntMod2 a i && binomIntMod2 b (k - i)) := by
  rw [binInt_eq, Ring.add_choose_eq k (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← foldXor_bodd]
  apply foldXor_congr
  intro i _
  rw [Int.bodd_mul, binInt_eq, binInt_eq]

lemma cartan (a b : Int) (k : Nat) (x : laurentF2.G a) (y : laurentF2.G b) :
    tateSq k (laurentF2.mul x y) =
      foldXor (k + 1) (fun i => tateSq i x && tateSq (k - i) y) := by
  have h1 : (fun i => tateSq i x && tateSq (k - i) y) =
      (fun i => (x && y) && (binomIntMod2 a i && binomIntMod2 b (k - i))) := by
    funext i
    show ((x && binomIntMod2 a i) && (y && binomIntMod2 b (k - i))) = _
    cases x <;> cases y <;> simp
  rw [h1, foldXor_and, ← vandermonde2]
  rfl


section vec
variable (M : F2Vec)

lemma fold_congr (F G : Nat → M.V) : ∀ n : Nat, (∀ i < n, F i = G i) →
    foldAddF2 M n F = foldAddF2 M n G
  | 0, _ => rfl
  | n + 1, h => by
    rw [foldAddF2, foldAddF2, fold_congr F G n (fun i hi => h i (by omega)), h n (by omega)]

lemma fold_single (F : Nat → M.V) (s0 : Nat) : ∀ n : Nat, (∀ i < n, i ≠ s0 → F i = M.zero) →
    foldAddF2 M n F = if s0 < n then F s0 else M.zero
  | 0, _ => by simp [foldAddF2]
  | n + 1, h => by
    rw [foldAddF2, fold_single F s0 n (fun i hi hne => h i (by omega) hne)]
    by_cases h1 : s0 < n
    · have h2 : F n = M.zero := h n (by omega) (by omega)
      rw [if_pos h1, if_pos (by omega), h2, M.add_zero]
    · rw [if_neg h1, M.zero_add]
      by_cases h3 : s0 = n
      · subst h3; rw [if_pos (by omega)]
      · rw [if_neg (by omega)]; exact h n (by omega) (Ne.symm h3)

lemma add_cancel3 (p q r : M.V) : M.add (M.add p q) (M.add p (M.add q r)) = r := by
  rw [← M.add_assoc p q r, ← M.add_assoc, M.add_self, M.zero_add]

lemma L1 (f : A1Coalg M) (a b c : Nat) :
    (if binomNatMod2 (a + b) a then coact1 M f (a + b) c else M.zero) =
    (if binomNatMod2 (b + c) b then coact1 M f a (b + c) else M.zero) := by
  unfold coact1
  have key : (binomNatMod2 (a + b) a && binomNatMod2 (a + b + c) (a + b)) =
      (binomNatMod2 (b + c) b && binomNatMod2 (a + (b + c)) a) := by
    rw [bin_eq_bodd, bin_eq_bodd, bin_eq_bodd, bin_eq_bodd, ← Nat.bodd_mul, ← Nat.bodd_mul]
    congr 1
    rw [mul_comm, Nat.choose_mul (n := a + b + c) (k := a + b) (s := a) (by omega)]
    rw [show a + b + c - a = b + c by omega, show a + b - a = b by omega,
      show a + (b + c) = a + b + c by omega, mul_comm]
  rw [show a + (b + c) = a + b + c by omega] at key ⊢
  revert key
  cases binomNatMod2 (a + b) a <;> cases binomNatMod2 (a + b + c) (a + b) <;>
    cases binomNatMod2 (b + c) b <;> cases binomNatMod2 (a + b + c) a <;> simp

lemma L2 (f : A1Coalg M) (a : Nat) : coact1 M f 0 a = f a ∧ coact1 M f a 0 = f a := by
  constructor
  · unfold coact1
    rw [show binomNatMod2 (0 + a) 0 = true by simp [binomNatMod2], if_pos rfl, Nat.zero_add]
  · unfold coact1
    rw [Nat.add_zero, bin_self, if_pos rfl]

lemma L3 (m : M.V) : IsPrimitive1 M (incl1 M m) ∧ counit1 M (incl1 M m) = m := by
  refine ⟨fun a b => ?_, by simp [counit1, incl1]⟩
  unfold coact1 incl1
  cases a with
  | zero => simp [binomNatMod2]
  | succ a =>
    have : (a + 1 + b == 0) = false := by simp
    simp [this]

lemma L4 (f : A1Coalg M) (hf : IsPrimitive1 M f) : incl1 M (counit1 M f) = f := by
  funext j
  unfold incl1 counit1
  cases j with
  | zero => simp
  | succ j =>
    have h1 := hf (j + 1) 0
    rw [(L2 M f (j + 1)).2] at h1
    simp at h1
    simp [h1]


lemma snoc_lt' (s : Nat) (x : Fin (s + 2) → Nat) (j : Nat) (h1 : j < s + 2 + 1)
    (h2 : j < s + 2) : snocZero x ⟨j, h1⟩ = x ⟨j, h2⟩ := by
  simp only [snocZero]; rw [dif_pos h2]

lemma snoc_ge' (s : Nat) (x : Fin (s + 2) → Nat) (j : Nat) (h1 : j < s + 2 + 1)
    (h2 : ¬ j < s + 2) : snocZero x ⟨j, h1⟩ = 0 := by
  simp only [snocZero]; rw [dif_neg h2]

lemma snoc_shift (s : Nat) (x : Fin (s + 2) → Nat) :
    (fun j : Fin (s + 2) => snocZero x ⟨j.val + 1, by omega⟩) =
      snocZero (fun j : Fin (s + 1) => x ⟨j.val + 1, by omega⟩) := by
  funext j
  by_cases h : j.val < s + 1
  · rw [snoc_lt' s x _ _ (by omega)]
    simp only [snocZero]; rw [dif_pos h]
  · rw [snoc_ge' s x _ _ (by omega)]
    simp only [snocZero]; rw [dif_neg h]

lemma merge_snoc (s : Nat) (x : Fin (s + 2) → Nat) (i : Nat) (hi : i < s + 1) :
    mergeIdx (s := s + 1) ⟨i, by omega⟩ (snocZero x) =
      snocZero (mergeIdx (s := s) ⟨i, hi⟩ x) := by
  funext j
  simp only [mergeIdx, snocZero]
  split_ifs <;> first | rfl | omega

lemma merge_last (s : Nat) (x : Fin (s + 2) → Nat) :
    mergeIdx (s := s + 1) ⟨s + 1, by omega⟩ (snocZero x) = x := by
  funext j
  simp only [mergeIdx, snocZero]
  split_ifs <;> first | rfl | omega |
    (simp only [Nat.add_zero]; exact congrArg x (Fin.ext (by simp; omega)))

lemma L5 (s : Nat) (c : Cobar M (s + 1)) (x : Fin (s + 2) → Nat) :
    M.add (cobarDiff M s (cobarHomotopy M s c) x)
      (cobarHomotopy M (s + 1) (cobarDiff M (s + 1) c) x) = c x := by
  have key : cobarHomotopy M (s + 1) (cobarDiff M (s + 1) c) x =
      M.add (cobarDiff M s (cobarHomotopy M s c) x) (c x) := by
    show M.add _ _ = M.add (M.add _ _) (c x)
    rw [M.add_assoc]
    congr 1
    · have e0 : snocZero x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := snoc_lt' s x 0 _ (by omega)
      rw [e0, snoc_shift]
      rfl
    · rw [foldAddF2]
      congr 1
      · apply fold_congr
        intro i hi
        rw [dif_pos (by omega), dif_pos hi]
        have e1 : snocZero x ⟨i, by omega⟩ = x ⟨i, by omega⟩ := snoc_lt' s x i _ (by omega)
        have e2 : snocZero x ⟨i + 1, by omega⟩ = x ⟨i + 1, by omega⟩ :=
          snoc_lt' s x (i + 1) _ (by omega)
        simp only [e1, e2, merge_snoc s x i hi]
        rfl
      · rw [dif_pos (by omega)]
        have e1 : snocZero x ⟨s + 1, by omega⟩ = x ⟨s + 1, by omega⟩ :=
          snoc_lt' s x (s + 1) _ (by omega)
        have e2 : snocZero x ⟨s + 1 + 1, by omega⟩ = 0 := snoc_ge' s x (s + 1 + 1) _ (by omega)
        simp only [e1, e2, Nat.add_zero, bin_self, if_true, merge_last]
  rw [key, ← M.add_assoc, M.add_self, M.zero_add]

lemma L6 (s : Nat) (c : Cobar M (s + 1)) (hc : ∀ x, cobarDiff M (s + 1) c x = M.zero)
    (x : Fin (s + 2) → Nat) : cobarDiff M s (cobarHomotopy M s c) x = c x := by
  have h := L5 M s c x
  have h0 : cobarHomotopy M (s + 1) (cobarDiff M (s + 1) c) x = M.zero := hc _
  rw [h0, M.add_zero] at h
  exact h


lemma L7 (f : A2Coalg M) (a b : Nat) : coact2 M f 0 0 a b = f a b ∧ coact2 M f a b 0 0 = f a b := by
  constructor
  · unfold coact2
    rw [show min (0 / 2) a + 1 = 0 + 1 by simp, foldAddF2, foldAddF2, M.zero_add]
    simp [binomNatMod2, trinomMod2]
  · unfold coact2
    rw [show min (a / 2) 0 + 1 = 0 + 1 by simp, foldAddF2, foldAddF2, M.zero_add]
    simp [trinomMod2, bin_self, binomNatMod2]

lemma prim2_incl (m : M.V) : IsPrimitive2 M (incl2 M m) := by
  intro a1 b1 a2 b2
  unfold coact2
  rw [fold_single M _ 0 _ (fun i _ hne => by
      have : (b1 + b2 + i == 0) = false := by simp; omega
      simp [incl2, this])]
  rw [if_pos (by omega)]
  by_cases h : a1 = 0 ∧ b1 = 0 ∧ a2 = 0 ∧ b2 = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [incl2, trinomMod2, binomNatMod2]
  · have h1 : (a1 + a2 - 3 * 0 == 0 && b1 + b2 + 0 == 0) = false := by simp; omega
    have h2 : (if (a1 == 0 && b1 == 0) then incl2 M m a2 b2 else M.zero) = M.zero := by
      unfold incl2
      by_cases h3 : a1 = 0 ∧ b1 = 0
      · have h4 : (a2 == 0 && b2 == 0) = false := by simp; omega
        simp [h3.1, h3.2, h4]
      · have h4 : (a1 == 0 && b1 == 0) = false := by simp; omega
        simp [h4]
    rw [h2]
    unfold incl2
    rw [h1]
    simp

lemma L9 (f : A2Coalg M) : IsPrimitive2 M f ↔ f = incl2 M (f 0 0) := by
  constructor
  · intro hf
    funext a b
    have h := hf a b 0 0
    rw [(L7 M f a b).2] at h
    rw [h]
    rfl
  · intro h
    rw [h]
    exact prim2_incl M _


lemma xi_eval (m : M.V) (p q : Nat) : xi2Basis M m p q = if p = 0 ∧ q = 1 then m else M.zero := by
  simp [xi2Basis]

lemma term_zero (m : M.V) (C : Bool) (X Y : Nat) (h : ¬ (X = 0 ∧ Y = 1)) :
    (if C then xi2Basis M m X Y else M.zero) = M.zero := by
  rw [xi_eval, if_neg h, ite_self]

lemma rhs_zero (m : M.V) (c : Bool) (h : c = false) : M.zero = (if c then m else M.zero) := by
  simp [h]

lemma L8 (m : M.V) (a1 b1 a2 b2 : Nat) :
    coact2 M (xi2Basis M m) a1 b1 a2 b2 =
      if (a1 == 0 && b1 == 1 && a2 == 0 && b2 == 0) ||
         (a1 == 2 && b1 == 0 && a2 == 1 && b2 == 0) ||
         (a1 == 0 && b1 == 0 && a2 == 0 && b2 == 1)
      then m else M.zero := by
  unfold coact2
  by_cases hb : b1 + b2 ≤ 1
  · rw [fold_single M _ (1 - (b1 + b2)) _ (fun i _ hne => term_zero M m _ _ _ (by omega))]
    rcases (by omega : b1 + b2 = 0 ∨ b1 + b2 = 1) with h0 | h1
    · obtain ⟨rfl, rfl⟩ : b1 = 0 ∧ b2 = 0 := by omega
      by_cases hr : 1 - (0 + 0) < min (a1 / 2) a2 + 1
      · rw [if_pos hr]
        by_cases h21 : a1 = 2 ∧ a2 = 1
        · obtain ⟨rfl, rfl⟩ := h21
          simp [xi2Basis, trinomMod2, binomNatMod2]
        · refine (term_zero M m _ _ _ ?_).trans ?_
          · omega
          · exact rhs_zero M m _ (by simp; omega)
      · rw [if_neg hr]
        exact rhs_zero M m _ (by simp; omega)
    · rw [show 1 - (b1 + b2) = 0 by omega, if_pos (by omega)]
      by_cases ha : a1 = 0 ∧ a2 = 0
      · obtain ⟨rfl, rfl⟩ := ha
        rcases (by omega : (b1 = 1 ∧ b2 = 0) ∨ (b1 = 0 ∧ b2 = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [xi2Basis, trinomMod2, binomNatMod2]
      · refine (term_zero M m _ _ _ ?_).trans ?_
        · omega
        · exact rhs_zero M m _ (by simp; omega)
  · rw [fold_single M _ (min (a1 / 2) a2 + 1) _ (fun i _ _ => term_zero M m _ _ _ (by omega))]
    rw [if_neg (by omega)]
    exact rhs_zero M m _ (by simp; omega)

end vec

end W41R

open OMA.S_mo_417873 W41R in
theorem OMA.solution : type_of% @OMA.S_mo_417873.main := by
  refine ⟨fun R d hd u => ⟨char_two R hd u, strict_comm R (char_two R hd u)⟩,
    fun R u n => shift_part R u n, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    fun R h2 deg => ?_, fun R d hd u h2u => triv_of_two_unit R hd u h2u,
    fun R d hd u hb => triv_below R hd u hb, fun R d hd u hb => triv_above R hd u hb⟩
  · intro h
    have h' : true = false := h 0 true
    exact absurd h' (by decide)
  · unfold IsOdd; decide
  · intro n x
    have hcast : ∀ {a b : Int} (e : a = b) (v : laurentF2.G a),
        (e ▸ v : laurentF2.G b) = v := fun e v => by cases e; rfl
    rw [hcast]
    show (x && binomIntMod2 n 0) = x
    have hb : binomIntMod2 n 0 = true := by
      cases n <;> simp [binomIntMod2, binomNatMod2]
    rw [hb]
    exact Bool.and_true x
  · intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  · exact fun a b k x y => cartan a b k x y
  · rfl
  · intro k; rfl
  · intro k
    show (true && binomNatMod2 (0 + k) k) = true
    rw [Nat.zero_add, bin_self]; rfl
  · exact fun h => absurd (congrArg Subtype.val (h 0 ⟨true, fun _ => rfl⟩)) (by decide)
  · unfold IsOdd; decide
  · exact fun h => absurd (congrArg Subtype.val h) (by decide)
  · intro x
    obtain ⟨b, hb⟩ := x
    cases b with
    | false => rfl
    | true => exact absurd (hb rfl) (by decide)
  · intro M
    exact ⟨L1 M, L2 M, L3 M, L4 M, L5 M, L6 M, L7 M, L8 M, L9 M⟩
