import OMAStatements.S_mo_348667

namespace OMA.P_mo_348667

open OMA.S_mo_348667

/-! ### Part 1: Basic BaseField Algebra -/

section FieldOps

variable (F : BaseField)

private theorem f_add_zero (a : F.carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add (a : F.carrier) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem f_add_left_cancel {a b c : F.carrier} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_add_right_cancel {a b c : F.carrier} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact f_add_left_cancel F h

private theorem f_neg_unique {a b : F.carrier} (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_add_left_cancel F (a := a)
  rw [h, F.add_neg]

private theorem f_neg_zero : F.neg F.zero = F.zero :=
  (f_neg_unique F (F.zero_add F.zero)).symm

private theorem f_neg_neg (a : F.carrier) : F.neg (F.neg a) = a :=
  (f_neg_unique F (f_neg_add F a)).symm

private theorem f_neg_add_distrib (a b : F.carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply f_neg_unique F
  rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.neg a), F.add_assoc (F.neg a),
      F.add_neg, f_add_zero, F.add_neg]

private theorem f_mul_one (a : F.carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_zero (a : F.carrier) : F.mul a F.zero = F.zero := by
  apply f_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private theorem f_zero_mul (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg (a b : F.carrier) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.left_distrib, F.add_neg, f_mul_zero]

private theorem f_neg_mul (a b : F.carrier) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_mul_neg (a b : F.carrier) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_two_mul_eq_zero {a : F.carrier} (h : F.mul (F.add F.one F.one) a = F.zero) :
    a = F.zero := by
  have h1 := congrArg (F.mul (F.inv (F.add F.one F.one))) h
  rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv _ F.two_ne_zero, F.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_add_self_eq_zero {a : F.carrier} (h : F.add a a = F.zero) : a = F.zero := by
  apply f_two_mul_eq_zero F
  rw [f_right_distrib, F.one_mul]
  exact h

private theorem f_neg_eq_self {a : F.carrier} (h : F.neg a = a) : a = F.zero := by
  apply f_add_self_eq_zero F
  calc F.add a a = F.add a (F.neg a) := congrArg (F.add a) h.symm
    _ = F.zero := F.add_neg a

private theorem f_one_ne_neg_one : F.one ≠ F.neg F.one := by
  intro h
  exact F.one_ne_zero (f_neg_eq_self F h.symm)

private theorem f_mul_eq_zero {a b : F.carrier} (h : F.mul a b = F.zero) :
    a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_sq_eq_one {a : F.carrier} (h : F.mul a a = F.one) :
    a = F.one ∨ a = F.neg F.one := by
  have hprod : F.mul (F.add a (F.neg F.one)) (F.add a F.one) = F.zero := by
    rw [f_right_distrib, F.left_distrib, F.left_distrib, f_mul_one, f_neg_mul, F.one_mul,
        f_neg_mul, F.one_mul, h]
    rw [F.add_assoc, ← F.add_assoc a, F.add_neg, F.zero_add, F.add_neg]
  rcases f_mul_eq_zero F hprod with h1 | h2
  · left
    have h3 : F.add (F.add a (F.neg F.one)) F.one = F.add F.zero F.one :=
      congrArg (fun x => F.add x F.one) h1
    rw [F.add_assoc, f_neg_add, f_add_zero, F.zero_add] at h3
    exact h3
  · right
    exact (f_neg_unique F (by rw [F.add_comm]; exact h2))

private theorem applySign_false (a : F.carrier) : applySign F false a = a := rfl
private theorem applySign_true (a : F.carrier) : applySign F true a = F.neg a := rfl

private theorem applySign_zero (b : Bool) : applySign F b F.zero = F.zero := by
  cases b
  · rfl
  · exact f_neg_zero F

private theorem applySign_add (b : Bool) (a c : F.carrier) :
    applySign F b (F.add a c) = F.add (applySign F b a) (applySign F b c) := by
  cases b
  · rfl
  · exact f_neg_add_distrib F a c

private theorem applySign_neg (b : Bool) (a : F.carrier) :
    applySign F b (F.neg a) = F.neg (applySign F b a) := by
  cases b <;> rfl

private theorem applySign_mul_left (b : Bool) (a c : F.carrier) :
    F.mul (applySign F b a) c = applySign F b (F.mul a c) := by
  cases b
  · rfl
  · exact f_neg_mul F a c

private theorem applySign_mul_right (b : Bool) (a c : F.carrier) :
    F.mul a (applySign F b c) = applySign F b (F.mul a c) := by
  cases b
  · rfl
  · exact f_mul_neg F a c

private theorem applySign_xor (b1 b2 : Bool) (a : F.carrier) :
    applySign F (xor b1 b2) a = applySign F b1 (applySign F b2 a) := by
  cases b1 <;> cases b2 <;> simp [applySign, f_neg_neg]

private theorem applySign_not (b : Bool) (a : F.carrier) :
    applySign F (!b) a = F.neg (applySign F b a) := by
  cases b <;> simp [applySign, f_neg_neg]

end FieldOps


private theorem bool_eq_of_xor_false {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_eq_not_of_xor_true {a b : Bool} (h : xor a b = true) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem xor4_true {a1 a2 b1 b2 : Bool} (h1 : xor a1 a2 = true) (h2 : xor b1 b2 = false) :
    xor (xor a1 b1) (xor a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all

private theorem xor6_true {a1 a2 b1 b2 c1 c2 s : Bool}
    (h1 : xor a1 a2 = s) (h2 : xor b1 b2 = s) (h3 : xor c1 c2 = true) :
    xor (xor c2 (xor b2 a1)) (xor c1 (xor a2 b1)) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases s <;> simp_all

/-! ### Part 2: Mask, Parity, Weight, Sign, and Reversion Algebra -/

private theorem maskCons_zero {n : Nat} (b : Bool) (s : Mask n) :
    maskCons b s 0 = b := rfl

private theorem maskTail_maskCons {n : Nat} (b : Bool) (s : Mask n) :
    maskTail (maskCons b s) = s := by
  funext i; rfl

private theorem maskCons_head_tail {n : Nat} (s : Mask (n + 1)) :
    maskCons (s 0) (maskTail s) = s := by
  funext ⟨k, hk⟩
  cases k <;> rfl

private theorem maskEq_true_iff : ∀ (n : Nat) (s t : Mask n), maskEq n s t = true ↔ s = t
  | 0, s, t => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, s, t => by
    simp only [maskEq, Bool.and_eq_true, beq_iff_eq]
    rw [maskEq_true_iff n (maskTail s) (maskTail t)]
    constructor
    · rintro ⟨h0, ht⟩
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h0
      | succ k => exact congrFun ht ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

private theorem maskEq_self (n : Nat) (s : Mask n) : maskEq n s s = true :=
  (maskEq_true_iff n s s).mpr rfl

private theorem maskEq_false_of_ne {n : Nat} {s t : Mask n} (h : s ≠ t) :
    maskEq n s t = false := by
  cases hm : maskEq n s t
  · rfl
  · exact absurd ((maskEq_true_iff n s t).mp hm) h

private theorem maskXor_comm {n : Nat} (s t : Mask n) : maskXor s t = maskXor t s := by
  funext i; exact Bool.xor_comm (s i) (t i)

private theorem maskXor_assoc {n : Nat} (s t u : Mask n) :
    maskXor (maskXor s t) u = maskXor s (maskXor t u) := by
  funext i; exact Bool.xor_assoc (s i) (t i) (u i)

private theorem maskXor_self {n : Nat} (s : Mask n) : maskXor s s = maskEmpty n := by
  funext i; exact Bool.xor_self (s i)

private theorem maskXor_empty_left {n : Nat} (s : Mask n) : maskXor (maskEmpty n) s = s := by
  funext i; exact Bool.false_xor (s i)

private theorem maskXor_empty_right {n : Nat} (s : Mask n) : maskXor s (maskEmpty n) = s := by
  funext i; exact Bool.xor_false (s i)

private theorem maskXor_cancel_left {n : Nat} (s t : Mask n) :
    maskXor s (maskXor s t) = t := by
  rw [← maskXor_assoc, maskXor_self, maskXor_empty_left]

private theorem maskXor_cancel_right {n : Nat} (s t : Mask n) :
    maskXor (maskXor s t) t = s := by
  rw [maskXor_assoc, maskXor_self, maskXor_empty_right]

private theorem maskXor_maskCons {n : Nat} (b1 b2 : Bool) (s t : Mask n) :
    maskXor (maskCons b1 s) (maskCons b2 t) = maskCons (xor b1 b2) (maskXor s t) := by
  funext ⟨k, hk⟩; cases k <;> rfl

private theorem maskTail_xor {n : Nat} (s t : Mask (n + 1)) :
    maskTail (maskXor s t) = maskXor (maskTail s) (maskTail t) := by
  funext i; rfl

private theorem maskTail_empty (n : Nat) : maskTail (maskEmpty (n + 1)) = maskEmpty n := rfl
private theorem maskTail_full (n : Nat) : maskTail (maskFull (n + 1)) = maskFull n := rfl

private theorem maskSingle_zero (n : Nat) :
    maskSingle (0 : Fin (n + 1)) = maskCons true (maskEmpty n) := by
  funext ⟨k, hk⟩; cases k <;> rfl

private theorem maskSingle_succ {n : Nat} (i : Fin n) :
    maskSingle i.succ = maskCons false (maskSingle i) := by
  cases i with | mk iv hiv =>
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k =>
    simp only [maskSingle, maskCons, Fin.succ, Fin.mk.injEq, Nat.succ.injEq]

private theorem maskSingle_inj {n : Nat} {i j : Fin n} (h : maskSingle i = maskSingle j) :
    i = j := by
  have h1 := congrFun h i
  simp only [maskSingle, decide_true] at h1
  exact (of_decide_eq_true h1.symm)

private theorem maskParity_empty : ∀ n, maskParity n (maskEmpty n) = false
  | 0 => rfl
  | n + 1 => by simp [maskParity, maskEmpty, maskTail_empty, maskParity_empty n]

private theorem maskParity_xor : ∀ (n : Nat) (s t : Mask n),
    maskParity n (maskXor s t) = xor (maskParity n s) (maskParity n t)
  | 0, _, _ => rfl
  | n + 1, s, t => by
    simp only [maskParity, maskXor, maskTail_xor, maskParity_xor n (maskTail s) (maskTail t)]
    cases s 0 <;> cases t 0 <;> cases maskParity n (maskTail s) <;>
      cases maskParity n (maskTail t) <;> rfl

private theorem maskParity_single : ∀ (n : Nat) (i : Fin n), maskParity n (maskSingle i) = true
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => by
    change maskParity (n + 1) (maskSingle 0) = true
    rw [maskSingle_zero, maskParity, maskCons_zero, maskTail_maskCons, maskParity_empty]
    rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change maskParity (n + 1) (maskSingle (Fin.succ ⟨k, hk'⟩)) = true
    rw [maskSingle_succ, maskParity, maskCons_zero, maskTail_maskCons, maskParity_single n ⟨k, hk'⟩]
    rfl

private theorem maskParity_full : ∀ n, maskParity n (maskFull n) = decide (n % 2 = 1)
  | 0 => rfl
  | n + 1 => by
    simp only [maskParity, maskFull, maskTail_full, maskParity_full n]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h, Nat.add_mod]

private theorem maskWeight_empty : ∀ n, maskWeight n (maskEmpty n) = 0
  | 0 => rfl
  | n + 1 => by simp [maskWeight, maskEmpty, maskTail_empty, maskWeight_empty n]

private theorem maskWeight_eq_zero_iff : ∀ (n : Nat) (s : Mask n),
    maskWeight n s = 0 ↔ s = maskEmpty n
  | 0, s => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, s => by
    simp only [maskWeight]
    constructor
    · intro h
      have h0 : s 0 = false := by cases hs : s 0 <;> simp [hs] at h; rfl
      have ht : maskWeight n (maskTail s) = 0 := by simp [h0] at h; exact h
      have hteq := (maskWeight_eq_zero_iff n (maskTail s)).mp ht
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h0
      | succ k => exact congrFun hteq ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    · intro h; subst h; exact maskWeight_empty (n + 1)

private theorem maskWeight_single : ∀ (n : Nat) (i : Fin n), maskWeight n (maskSingle i) = 1
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => by
    change maskWeight (n + 1) (maskSingle 0) = 1
    rw [maskSingle_zero, maskWeight, maskCons_zero, maskTail_maskCons, maskWeight_empty]
    rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change maskWeight (n + 1) (maskSingle (Fin.succ ⟨k, hk'⟩)) = 1
    rw [maskSingle_succ, maskWeight, maskCons_zero, maskTail_maskCons, maskWeight_single n ⟨k, hk'⟩]
    rfl

private theorem maskWeight_full : ∀ n, maskWeight n (maskFull n) = n
  | 0 => rfl
  | n + 1 => by
    simp only [maskWeight, maskFull, maskTail_full, maskWeight_full n, ite_true]
    omega

private theorem maskWeight_parity : ∀ (n : Nat) (s : Mask n),
    maskParity n s = decide (maskWeight n s % 2 = 1)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [maskParity, maskWeight, maskWeight_parity n (maskTail s)]
    have hmod : maskWeight n (maskTail s) % 2 = 0 ∨ maskWeight n (maskTail s) % 2 = 1 := by omega
    have hb : s 0 = false ∨ s 0 = true := by cases s 0 <;> simp
    rcases hb with h0 | h0 <;> rcases hmod with h | h <;> simp [h0, h, Nat.add_mod]

private theorem maskWeight_xor_single : ∀ (n : Nat) (s : Mask n) (i : Fin n),
    maskWeight n (maskXor s (maskSingle i)) =
      if s i then maskWeight n s - 1 else maskWeight n s + 1
  | 0, _, i => Fin.elim0 i
  | n + 1, s, ⟨0, _⟩ => by
    change maskWeight (n + 1) (maskXor s (maskSingle 0)) =
      if s 0 then maskWeight (n + 1) s - 1 else maskWeight (n + 1) s + 1
    rw [maskSingle_zero]
    have htail : maskTail (maskXor s (maskCons true (maskEmpty n))) = maskTail s := by
      funext ⟨j, hj⟩; simp [maskTail, maskXor, maskCons, maskEmpty, Fin.succ]
    simp only [maskWeight, htail]
    have h0 : maskXor s (maskCons true (maskEmpty n)) 0 = !s 0 := by
      change xor (s 0) true = !s 0; cases s 0 <;> rfl
    rw [h0]
    cases hs0 : s 0 <;> simp <;> omega
  | n + 1, s, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change maskWeight (n + 1) (maskXor s (maskSingle (Fin.succ ⟨k, hk'⟩))) =
      if s (Fin.succ ⟨k, hk'⟩) then maskWeight (n + 1) s - 1 else maskWeight (n + 1) s + 1
    rw [maskSingle_succ]
    have h0 : maskXor s (maskCons false (maskSingle ⟨k, hk'⟩)) 0 = s 0 := by
      change xor (s 0) false = s 0; cases s 0 <;> rfl
    have htail : maskTail (maskXor s (maskCons false (maskSingle ⟨k, hk'⟩))) =
        maskXor (maskTail s) (maskSingle ⟨k, hk'⟩) := by
      funext ⟨j, hj⟩; simp [maskTail, maskXor, maskCons, Fin.succ]
    simp only [maskWeight, h0, htail, maskWeight_xor_single n (maskTail s) ⟨k, hk'⟩]
    have hge : maskTail s ⟨k, hk'⟩ = true → 1 ≤ maskWeight n (maskTail s) := by
      intro htrue
      cases hwt : maskWeight n (maskTail s) with
      | zero =>
        have hempty := (maskWeight_eq_zero_iff n (maskTail s)).mp hwt
        have := congrFun hempty ⟨k, hk'⟩
        simp [maskEmpty, htrue] at this
      | succ _ => omega
    change (if s 0 then 1 else 0) +
        (if maskTail s ⟨k, hk'⟩ then maskWeight n (maskTail s) - 1 else maskWeight n (maskTail s) + 1) =
      if maskTail s ⟨k, hk'⟩ then (if s 0 then 1 else 0) + maskWeight n (maskTail s) - 1
      else (if s 0 then 1 else 0) + maskWeight n (maskTail s) + 1
    cases ht : maskTail s ⟨k, hk'⟩
    · simp; omega
    · have := hge ht
      cases s 0 <;> simp <;> omega

private theorem signBool_empty_left : ∀ (n : Nat) (t : Mask n),
    signBool n (maskEmpty n) t = false
  | 0, _ => rfl
  | n + 1, t => by
    simp [signBool, maskParity_empty, maskTail_empty, signBool_empty_left n (maskTail t)]

private theorem signBool_empty_right : ∀ (n : Nat) (s : Mask n),
    signBool n s (maskEmpty n) = false
  | 0, _ => rfl
  | n + 1, s => by
    simp [signBool, maskEmpty, maskTail_empty, signBool_empty_right n (maskTail s)]

private theorem signBool_xor_left : ∀ (n : Nat) (s1 s2 t : Mask n),
    signBool n (maskXor s1 s2) t = xor (signBool n s1 t) (signBool n s2 t)
  | 0, _, _, _ => rfl
  | n + 1, s1, s2, t => by
    simp only [signBool, maskParity_xor, maskTail_xor,
      signBool_xor_left n (maskTail s1) (maskTail s2) (maskTail t)]
    cases maskParity (n + 1) s1 <;> cases maskParity (n + 1) s2 <;> cases t 0 <;>
      cases signBool n (maskTail s1) (maskTail t) <;>
      cases signBool n (maskTail s2) (maskTail t) <;> rfl

private theorem signBool_xor_right : ∀ (n : Nat) (s t1 t2 : Mask n),
    signBool n s (maskXor t1 t2) = xor (signBool n s t1) (signBool n s t2)
  | 0, _, _, _ => rfl
  | n + 1, s, t1, t2 => by
    simp only [signBool, maskXor, maskTail_xor,
      signBool_xor_right n (maskTail s) (maskTail t1) (maskTail t2)]
    cases maskParity (n + 1) s <;> cases t1 0 <;> cases t2 0 <;>
      cases signBool n (maskTail s) (maskTail t1) <;>
      cases signBool n (maskTail s) (maskTail t2) <;> rfl

private theorem signBool_assoc (n : Nat) (s t u : Mask n) :
    xor (signBool n s t) (signBool n (maskXor s t) u) =
    xor (signBool n s (maskXor t u)) (signBool n t u) := by
  rw [signBool_xor_left, signBool_xor_right]
  cases signBool n s t <;> cases signBool n s u <;> cases signBool n t u <;> rfl

private theorem revBool_empty : ∀ n, revBool n (maskEmpty n) = false
  | 0 => rfl
  | n + 1 => by simp [revBool, maskEmpty, maskTail_empty, revBool_empty n]

private theorem revBool_single : ∀ (n : Nat) (i : Fin n), revBool n (maskSingle i) = false
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => by
    change revBool (n + 1) (maskSingle 0) = false
    rw [maskSingle_zero, revBool, maskCons_zero, maskTail_maskCons, maskParity_empty, revBool_empty]
    rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change revBool (n + 1) (maskSingle (Fin.succ ⟨k, hk'⟩)) = false
    rw [maskSingle_succ, revBool, maskCons_zero, maskTail_maskCons, revBool_single n ⟨k, hk'⟩]
    simp

private theorem revBool_xor : ∀ (n : Nat) (s t : Mask n),
    xor (revBool n (maskXor s t)) (signBool n s t) =
    xor (xor (revBool n s) (revBool n t)) (signBool n t s)
  | 0, _, _ => rfl
  | n + 1, s, t => by
    simp only [revBool, signBool, maskParity, maskXor, maskTail_xor, maskParity_xor]
    have ih := revBool_xor n (maskTail s) (maskTail t)
    -- Rewrite in terms of the 8 boolean variables
    generalize revBool n (maskTail (maskXor s t)) = rxy at *
    generalize revBool n (maskTail s) = rx at *
    generalize revBool n (maskTail t) = ry at *
    generalize signBool n (maskTail s) (maskTail t) = sxy at *
    generalize signBool n (maskTail t) (maskTail s) = syx at *
    generalize maskParity n (maskTail s) = px at *
    generalize maskParity n (maskTail t) = py at *
    cases s 0 <;> cases t 0 <;> cases px <;> cases py <;>
      cases rx <;> cases ry <;> cases sxy <;> cases syx <;> cases rxy <;> simp_all

private theorem signBool_single_self : ∀ (n : Nat) (i : Fin n),
    signBool n (maskSingle i) (maskSingle i) = true
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => by
    change signBool (n + 1) (maskSingle 0) (maskSingle 0) = true
    rw [maskSingle_zero, signBool, maskParity, maskCons_zero, maskTail_maskCons,
        maskParity_empty, signBool_empty_left]
    rfl
  | n + 1, ⟨k + 1, hk⟩ => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change signBool (n + 1) (maskSingle (Fin.succ ⟨k, hk'⟩)) (maskSingle (Fin.succ ⟨k, hk'⟩)) = true
    rw [maskSingle_succ, signBool, maskCons_zero, maskTail_maskCons,
        signBool_single_self n ⟨k, hk'⟩]
    simp

private theorem signBool_single_comm : ∀ (n : Nat) (i : Fin n) (s : Mask n),
    xor (signBool n (maskSingle i) s) (signBool n s (maskSingle i)) =
    xor (maskParity n s) (s i)
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, s => by
    change xor (signBool (n + 1) (maskSingle 0) s) (signBool (n + 1) s (maskSingle 0)) =
      xor (maskParity (n + 1) s) (s 0)
    rw [maskSingle_zero]
    simp only [signBool, maskParity, maskCons_zero, maskTail_maskCons,
      maskParity_empty, signBool_empty_left, signBool_empty_right]
    cases s 0 <;> cases maskParity n (maskTail s) <;> rfl
  | n + 1, ⟨k + 1, hk⟩, s => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    change xor (signBool (n + 1) (maskSingle (Fin.succ ⟨k, hk'⟩)) s)
               (signBool (n + 1) s (maskSingle (Fin.succ ⟨k, hk'⟩))) =
      xor (maskParity (n + 1) s) (s (Fin.succ ⟨k, hk'⟩))
    rw [maskSingle_succ]
    have ih := signBool_single_comm n ⟨k, hk'⟩ (maskTail s)
    simp only [signBool, maskParity, maskCons_zero, maskTail_maskCons, maskParity_single,
      Bool.false_xor, Bool.true_and, Bool.and_false]
    rw [Bool.xor_assoc, ih, ← Bool.xor_assoc]; rfl

private theorem signBool_single_ne_comm {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    xor (signBool n (maskSingle i) (maskSingle j))
        (signBool n (maskSingle j) (maskSingle i)) = true := by
  rw [signBool_single_comm, maskParity_single]
  have h0 : maskSingle j i = false := by
    simp only [maskSingle, decide_eq_false_iff_not]
    exact hij
  rw [h0]; rfl

private theorem signBool_full_full : ∀ n,
    signBool n (maskFull n) (maskFull n) = decide (n % 4 = 1 ∨ n % 4 = 2)
  | 0 => rfl
  | n + 1 => by
    simp only [signBool, maskFull, maskTail_full, maskParity_full, signBool_full_full n]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) % 4 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) % 4 = 2 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) % 4 = 3 := by omega
      simp [h, h1, h2]
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) % 4 = 0 := by omega
      simp [h, h1, h2]

private theorem revBool_full : ∀ n,
    revBool n (maskFull n) = decide (n % 4 = 2 ∨ n % 4 = 3)
  | 0 => rfl
  | n + 1 => by
    simp only [revBool, maskFull, maskTail_full, maskParity_full, revBool_full n]
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : n % 2 = 0 := by omega
      have h2 : (n + 1) % 4 = 1 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n + 1) % 4 = 2 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 0 := by omega
      have h2 : (n + 1) % 4 = 3 := by omega
      simp [h, h1, h2]
    · have h1 : n % 2 = 1 := by omega
      have h2 : (n + 1) % 4 = 0 := by omega
      simp [h, h1, h2]

private theorem signBool_full_comm : ∀ (n : Nat) (s : Mask n),
    xor (signBool n (maskFull n) s) (signBool n s (maskFull n)) =
    (decide (n % 2 = 0) && maskParity n s)
  | 0, _ => rfl
  | n + 1, s => by
    simp only [signBool, maskFull, maskTail_full, maskParity_full]
    have ih := signBool_full_comm n (maskTail s)
    simp only [maskParity]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h
    · have h1 : (n + 1) % 2 = 1 := by omega
      simp only [h, h1, decide_true, Bool.true_and] at ih ⊢
      cases hs0 : s 0 <;> cases hp : maskParity n (maskTail s) <;>
        cases ha : signBool n (maskFull n) (maskTail s) <;>
        cases hb : signBool n (maskTail s) (maskFull n) <;> simp_all
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, decide_true, Bool.true_and] at ih ⊢
      cases hs0 : s 0 <;> cases hp : maskParity n (maskTail s) <;>
        cases ha : signBool n (maskFull n) (maskTail s) <;>
        cases hb : signBool n (maskTail s) (maskFull n) <;> simp_all

/-! ### Part 3: Summation over Masks and Fin n -/

section Sums

variable (F : BaseField)

private theorem sumMask_congr : ∀ (n : Nat) {f g : Mask n → F.carrier},
    (∀ s, f s = g s) → sumMask F n f = sumMask F n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
    simp only [sumMask]
    rw [sumMask_congr n (fun s => h (maskCons false s)),
        sumMask_congr n (fun s => h (maskCons true s))]

private theorem sumMask_zero : ∀ n, sumMask F n (fun _ => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by simp only [sumMask, sumMask_zero n, F.zero_add]

private theorem sumMask_add : ∀ (n : Nat) (f g : Mask n → F.carrier),
    sumMask F n (fun s => F.add (f s) (g s)) = F.add (sumMask F n f) (sumMask F n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumMask, sumMask_add n]
    rw [F.add_assoc, ← F.add_assoc (sumMask F n (fun s => g (maskCons false s))),
        F.add_comm (sumMask F n (fun s => g (maskCons false s))),
        F.add_assoc, ← F.add_assoc]

private theorem sumMask_neg : ∀ (n : Nat) (f : Mask n → F.carrier),
    sumMask F n (fun s => F.neg (f s)) = F.neg (sumMask F n f)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumMask, sumMask_neg n, f_neg_add_distrib]

private theorem sumMask_applySign (n : Nat) (b : Bool) (f : Mask n → F.carrier) :
    sumMask F n (fun s => applySign F b (f s)) = applySign F b (sumMask F n f) := by
  cases b
  · rfl
  · exact sumMask_neg F n f

private theorem sumMask_mul_left : ∀ (n : Nat) (c : F.carrier) (f : Mask n → F.carrier),
    sumMask F n (fun s => F.mul c (f s)) = F.mul c (sumMask F n f)
  | 0, _, _ => rfl
  | n + 1, c, f => by
    simp only [sumMask, sumMask_mul_left n, F.left_distrib]

private theorem sumMask_mul_right : ∀ (n : Nat) (f : Mask n → F.carrier) (c : F.carrier),
    sumMask F n (fun s => F.mul (f s) c) = F.mul (sumMask F n f) c
  | 0, _, _ => rfl
  | n + 1, f, c => by
    simp only [sumMask, sumMask_mul_right n, f_right_distrib]

private theorem sumMask_swap : ∀ (n : Nat) (h : Mask n → Mask n → F.carrier),
    sumMask F n (fun s => sumMask F n (fun t => h s t)) =
    sumMask F n (fun t => sumMask F n (fun s => h s t))
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumMask]
    rw [sumMask_add, sumMask_add]
    rw [sumMask_swap n (fun s t => h (maskCons false s) (maskCons false t)),
        sumMask_swap n (fun s t => h (maskCons false s) (maskCons true t)),
        sumMask_swap n (fun s t => h (maskCons true s) (maskCons false t)),
        sumMask_swap n (fun s t => h (maskCons true s) (maskCons true t))]
    rw [F.add_assoc, ← F.add_assoc (sumMask F n (fun t => sumMask F n (fun s => h (maskCons false s) (maskCons true t)))),
        F.add_comm (sumMask F n (fun t => sumMask F n (fun s => h (maskCons false s) (maskCons true t)))),
        F.add_assoc, ← F.add_assoc, ← sumMask_add, ← sumMask_add]

private theorem sumMask_xor : ∀ (n : Nat) (a : Mask n) (f : Mask n → F.carrier),
    sumMask F n (fun s => f (maskXor s a)) = sumMask F n f
  | 0, a, f => by
    apply congrArg f; funext i; exact Fin.elim0 i
  | n + 1, a, f => by
    simp only [sumMask]
    have h1 : ∀ b (s : Mask n), maskXor (maskCons b s) a =
        maskCons (xor b (a 0)) (maskXor s (maskTail a)) := by
      intro b s
      rw [← maskXor_maskCons b (a 0) s (maskTail a), maskCons_head_tail]
    rw [sumMask_congr F n (fun s => congrArg f (h1 false s)),
        sumMask_congr F n (fun s => congrArg f (h1 true s))]
    cases ha : a 0
    · simp only [Bool.xor_false]
      rw [sumMask_xor n (maskTail a) (fun s => f (maskCons false s)),
          sumMask_xor n (maskTail a) (fun s => f (maskCons true s))]
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
      rw [sumMask_xor n (maskTail a) (fun s => f (maskCons true s)),
          sumMask_xor n (maskTail a) (fun s => f (maskCons false s)), F.add_comm]

private theorem sumMask_single : ∀ (n : Nat) (a : Mask n) (f : Mask n → F.carrier),
    (∀ s, s ≠ a → f s = F.zero) → sumMask F n f = f a
  | 0, a, f, _ => by
    apply congrArg f; funext i; exact Fin.elim0 i
  | n + 1, a, f, hf => by
    simp only [sumMask]
    cases ha : a 0
    · have htrue : sumMask F n (fun s => f (maskCons true s)) = F.zero := by
        rw [← sumMask_zero F n]
        apply sumMask_congr F n
        intro s
        apply hf
        intro heq
        have h0 := congrFun heq 0
        rw [maskCons_zero, ha] at h0
        exact Bool.noConfusion h0
      rw [htrue, f_add_zero]
      have hfalse : sumMask F n (fun s => f (maskCons false s)) =
          f (maskCons false (maskTail a)) := by
        apply sumMask_single n (maskTail a)
        intro s hs
        apply hf
        intro heq
        apply hs
        rw [← maskTail_maskCons false s, heq]
      rw [hfalse]
      apply congrArg f
      rw [← ha, maskCons_head_tail]
    · have hfalse : sumMask F n (fun s => f (maskCons false s)) = F.zero := by
        rw [← sumMask_zero F n]
        apply sumMask_congr F n
        intro s
        apply hf
        intro heq
        have h0 := congrFun heq 0
        rw [maskCons_zero, ha] at h0
        exact Bool.noConfusion h0
      rw [hfalse, F.zero_add]
      have htrue : sumMask F n (fun s => f (maskCons true s)) =
          f (maskCons true (maskTail a)) := by
        apply sumMask_single n (maskTail a)
        intro s hs
        apply hf
        intro heq
        apply hs
        rw [← maskTail_maskCons true s, heq]
      rw [htrue]
      apply congrArg f
      rw [← ha, maskCons_head_tail]

private theorem sumFin_congr : ∀ (n : Nat) {f g : Fin n → F.carrier},
    (∀ i, f i = g i) → sumFin F n f = sumFin F n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFin, h 0, sumFin_congr n (fun i => h i.succ)]

private theorem sumFin_zero : ∀ n, sumFin F n (fun _ => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by simp only [sumFin, sumFin_zero n, F.zero_add]

private theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → F.carrier),
    sumFin F n (fun i => F.add (f i) (g i)) = F.add (sumFin F n f) (sumFin F n g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n]
    rw [F.add_assoc, ← F.add_assoc (g 0), F.add_comm (g 0), F.add_assoc, ← F.add_assoc]

private theorem sumFin_neg : ∀ (n : Nat) (f : Fin n → F.carrier),
    sumFin F n (fun i => F.neg (f i)) = F.neg (sumFin F n f)
  | 0, _ => (f_neg_zero F).symm
  | n + 1, f => by
    simp only [sumFin, sumFin_neg n, f_neg_add_distrib]

private theorem sumFin_mul_left : ∀ (n : Nat) (c : F.carrier) (f : Fin n → F.carrier),
    sumFin F n (fun i => F.mul c (f i)) = F.mul c (sumFin F n f)
  | 0, c, _ => (f_mul_zero F c).symm
  | n + 1, c, f => by
    simp only [sumFin, sumFin_mul_left n, F.left_distrib]

private theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → F.carrier) (c : F.carrier),
    sumFin F n (fun i => F.mul (f i) c) = F.mul (sumFin F n f) c
  | 0, _, c => (f_zero_mul F c).symm
  | n + 1, f, c => by
    simp only [sumFin, sumFin_mul_right n, f_right_distrib]

private theorem sumFin_swap : ∀ (n : Nat) (h : Fin n → Fin n → F.carrier),
    sumFin F n (fun i => sumFin F n (fun j => h i j)) =
    sumFin F n (fun j => sumFin F n (fun i => h i j))
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumFin]
    rw [sumFin_add, sumFin_swap n (fun i j => h i.succ j.succ)]
    rw [F.add_assoc, ← F.add_assoc (sumFin F n (fun j => h 0 j.succ)),
        F.add_comm (sumFin F n (fun j => h 0 j.succ)), F.add_assoc, ← F.add_assoc]
    congr 1
    rw [← sumFin_add]

private theorem sumFin_skew_zero (n : Nat) (h : Fin n → Fin n → F.carrier)
    (hskew : ∀ i j, h j i = F.neg (h i j)) :
    sumFin F n (fun i => sumFin F n (fun j => h i j)) = F.zero := by
  apply f_add_self_eq_zero F
  have h1 : F.add (sumFin F n (fun i => sumFin F n (fun j => h i j)))
                  (sumFin F n (fun i => sumFin F n (fun j => h i j))) =
            F.add (sumFin F n (fun i => sumFin F n (fun j => h i j)))
                  (sumFin F n (fun j => sumFin F n (fun i => h i j))) :=
    congrArg (F.add _) (sumFin_swap F n h)
  rw [h1, ← sumFin_add, ← sumFin_zero F n]
  apply sumFin_congr F n
  intro i
  rw [← sumFin_add, ← sumFin_zero F n]
  apply sumFin_congr F n
  intro j
  rw [hskew i j, F.add_neg]

private theorem sumFin_single : ∀ (n : Nat) (k : Fin n) (f : Fin n → F.carrier),
    (∀ i, i ≠ k → f i = F.zero) → sumFin F n f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, ⟨0, _⟩, f, hf => by
    simp only [sumFin]
    have hrest : sumFin F n (fun i => f i.succ) = F.zero := by
      rw [← sumFin_zero F n]
      apply sumFin_congr F n
      intro i
      exact hf i.succ (Fin.succ_ne_zero i)
    rw [hrest, f_add_zero]
    rfl
  | n + 1, ⟨k + 1, hk⟩, f, hf => by
    have hk' : k < n := Nat.lt_of_succ_lt_succ hk
    simp only [sumFin]
    have h0 : f 0 = F.zero := hf 0 (Fin.succ_ne_zero ⟨k, hk'⟩).symm
    rw [h0, F.zero_add]
    exact sumFin_single n ⟨k, hk'⟩ (fun i => f i.succ) (fun i hi =>
      hf i.succ (fun heq => hi (Fin.succ_inj.mp heq)))

private theorem sumMask_of_weight_one : ∀ (n : Nat) (g : Mask n → F.carrier),
    (∀ s, maskWeight n s ≠ 1 → g s = F.zero) →
    sumMask F n g = sumFin F n (fun i => g (maskSingle i))
  | 0, g, hg => by
    simp only [sumMask, sumFin]
    exact hg _ (by simp [maskWeight])
  | n + 1, g, hg => by
    simp only [sumMask, sumFin]
    rw [F.add_comm]
    congr 1
    · rw [sumMask_single F n (maskEmpty n)]
      · rw [maskSingle_zero]
      · intro s hs
        apply hg
        simp only [maskWeight, maskCons_zero, maskTail_maskCons, ite_true]
        intro h1
        apply hs
        exact (maskWeight_eq_zero_iff n s).mp (by omega)
    · rw [sumMask_of_weight_one n (fun s => g (maskCons false s))]
      · apply sumFin_congr F n
        intro i
        rw [maskSingle_succ]
      · intro s hs
        apply hg
        simp only [maskWeight, maskCons_zero, maskTail_maskCons, Bool.false_eq_true, ite_false,
          Nat.zero_add]
        exact hs

end Sums

/-! ### Part 4: Clifford Algebra Laws -/

section CliffordOps

variable (F : BaseField)

private theorem clAdd_comm (n : Nat) (x y : Cl n F) : clAdd n F x y = clAdd n F y x := by
  funext s; exact F.add_comm (x s) (y s)

private theorem clAdd_assoc (n : Nat) (x y z : Cl n F) :
    clAdd n F (clAdd n F x y) z = clAdd n F x (clAdd n F y z) := by
  funext s; exact F.add_assoc (x s) (y s) (z s)

private theorem clZero_add (n : Nat) (x : Cl n F) : clAdd n F (clZero n F) x = x := by
  funext s; exact F.zero_add (x s)

private theorem clAdd_zero (n : Nat) (x : Cl n F) : clAdd n F x (clZero n F) = x := by
  funext s; exact f_add_zero F (x s)

private theorem clNeg_neg (n : Nat) (x : Cl n F) : clNeg n F (clNeg n F x) = x := by
  funext s; exact f_neg_neg F (x s)

private theorem clNeg_add (n : Nat) (x y : Cl n F) :
    clNeg n F (clAdd n F x y) = clAdd n F (clNeg n F x) (clNeg n F y) := by
  funext s; exact f_neg_add_distrib F (x s) (y s)

private theorem clMul_add_left (n : Nat) (x y z : Cl n F) :
    clMul n F (clAdd n F x y) z = clAdd n F (clMul n F x z) (clMul n F y z) := by
  funext u
  simp only [clMul, clAdd]
  rw [← sumMask_add]
  apply sumMask_congr F n
  intro s
  rw [f_right_distrib, applySign_add]

private theorem clMul_add_right (n : Nat) (x y z : Cl n F) :
    clMul n F x (clAdd n F y z) = clAdd n F (clMul n F x y) (clMul n F x z) := by
  funext u
  simp only [clMul, clAdd]
  rw [← sumMask_add]
  apply sumMask_congr F n
  intro s
  rw [F.left_distrib, applySign_add]

private theorem clMul_neg_left (n : Nat) (x y : Cl n F) :
    clMul n F (clNeg n F x) y = clNeg n F (clMul n F x y) := by
  funext u
  simp only [clMul, clNeg]
  rw [← sumMask_neg]
  apply sumMask_congr F n
  intro s
  rw [f_neg_mul, applySign_neg]

private theorem clMul_neg_right (n : Nat) (x y : Cl n F) :
    clMul n F x (clNeg n F y) = clNeg n F (clMul n F x y) := by
  funext u
  simp only [clMul, clNeg]
  rw [← sumMask_neg]
  apply sumMask_congr F n
  intro s
  rw [f_mul_neg, applySign_neg]

private theorem clBasis_self (n : Nat) (s : Mask n) : clBasis n F s s = F.one := by
  simp [clBasis, maskEq_self]

private theorem clBasis_ne (n : Nat) {s t : Mask n} (h : t ≠ s) : clBasis n F s t = F.zero := by
  simp [clBasis, maskEq_false_of_ne h]

private theorem clMul_basis_left (n : Nat) (s : Mask n) (y : Cl n F) (u : Mask n) :
    clMul n F (clBasis n F s) y u =
    applySign F (signBool n s (maskXor s u)) (y (maskXor s u)) := by
  simp only [clMul]
  rw [sumMask_single F n s]
  · rw [clBasis_self, F.one_mul]
  · intro a ha
    rw [clBasis_ne F n ha, f_zero_mul, applySign_zero]

private theorem clMul_basis_right (n : Nat) (x : Cl n F) (t : Mask n) (u : Mask n) :
    clMul n F x (clBasis n F t) u =
    applySign F (signBool n (maskXor u t) t) (x (maskXor u t)) := by
  simp only [clMul]
  rw [sumMask_single F n (maskXor u t)]
  · have hxt : maskXor (maskXor u t) u = t := by
      rw [maskXor_comm u t, maskXor_assoc, maskXor_self, maskXor_empty_right]
    rw [hxt, clBasis_self, f_mul_one]
  · intro a ha
    have hne : maskXor a u ≠ t := by
      intro heq
      apply ha
      rw [← heq, maskXor_comm u (maskXor a u), maskXor_assoc, maskXor_self, maskXor_empty_right]
    rw [clBasis_ne F n hne, f_mul_zero, applySign_zero]

private theorem clMul_basis_basis (n : Nat) (s t : Mask n) :
    clMul n F (clBasis n F s) (clBasis n F t) =
    fun u => applySign F (signBool n s t) (clBasis n F (maskXor s t) u) := by
  funext u
  rw [clMul_basis_left]
  by_cases h : u = maskXor s t
  · subst h
    rw [maskXor_cancel_left, clBasis_self, clBasis_self]
  · have hne : maskXor s u ≠ t := by
      intro heq; apply h; rw [← heq, maskXor_cancel_left]
    rw [clBasis_ne F n hne, clBasis_ne F n h, applySign_zero, applySign_zero]

private theorem clOne_mul (n : Nat) (x : Cl n F) : clMul n F (clOne n F) x = x := by
  funext u
  rw [clOne, clMul_basis_left, maskXor_empty_left, signBool_empty_left, applySign_false]

private theorem clMul_one (n : Nat) (x : Cl n F) : clMul n F x (clOne n F) = x := by
  funext u
  rw [clOne, clMul_basis_right, maskXor_empty_right, signBool_empty_right, applySign_false]

private theorem clMul_assoc (n : Nat) (x y z : Cl n F) :
    clMul n F (clMul n F x y) z = clMul n F x (clMul n F y z) := by
  funext u
  simp only [clMul]
  -- Expand LHS: sum_a sum_s sign(a, a^u) * sign(s, s^a) * x(s) * y(s^a) * z(a^u)
  have hL :
      sumMask F n (fun a => applySign F (signBool n a (maskXor a u))
        (F.mul (sumMask F n (fun s => applySign F (signBool n s (maskXor s a))
          (F.mul (x s) (y (maskXor s a))))) (z (maskXor a u)))) =
      sumMask F n (fun s => sumMask F n (fun a =>
        applySign F (xor (signBool n a (maskXor a u)) (signBool n s (maskXor s a)))
          (F.mul (F.mul (x s) (y (maskXor s a))) (z (maskXor a u))))) := by
    rw [sumMask_swap]
    apply sumMask_congr F n
    intro a
    rw [← sumMask_mul_right, ← sumMask_applySign]
    apply sumMask_congr F n
    intro s
    rw [applySign_mul_left, ← applySign_xor]
  rw [hL]
  -- Change inner variable a -> maskXor s t (so s^a = t, a = s^t, a^u = t^(s^u))
  have hR :
      sumMask F n (fun s => applySign F (signBool n s (maskXor s u))
        (F.mul (x s) (sumMask F n (fun t => applySign F (signBool n t (maskXor t (maskXor s u)))
          (F.mul (y t) (z (maskXor t (maskXor s u)))))))) =
      sumMask F n (fun s => sumMask F n (fun t =>
        applySign F (xor (signBool n s (maskXor s u)) (signBool n t (maskXor t (maskXor s u))))
          (F.mul (x s) (F.mul (y t) (z (maskXor t (maskXor s u))))))) := by
    apply sumMask_congr F n
    intro s
    rw [← sumMask_mul_left, ← sumMask_applySign]
    apply sumMask_congr F n
    intro t
    rw [applySign_mul_right, ← applySign_xor]
  rw [hR]
  apply sumMask_congr F n
  intro s
  rw [← sumMask_xor F n s (fun t =>
    applySign F (xor (signBool n s (maskXor s u)) (signBool n t (maskXor t (maskXor s u))))
      (F.mul (x s) (F.mul (y t) (z (maskXor t (maskXor s u))))))]
  apply sumMask_congr F n
  intro a
  have h1 : maskXor a s = maskXor s a := maskXor_comm a s
  have h2 : maskXor (maskXor a s) (maskXor s u) = maskXor a u := by
    rw [maskXor_assoc, maskXor_cancel_left]
  rw [h2, h1, F.mul_assoc]
  congr 1
  -- Show the two sign expressions agree via signBool_assoc
  have hs := signBool_assoc n s (maskXor s a) (maskXor a u)
  have h3 : maskXor s (maskXor s a) = a := maskXor_cancel_left s a
  have h4 : maskXor (maskXor s a) (maskXor a u) = maskXor s u := by
    rw [maskXor_assoc, maskXor_cancel_left]
  rw [h3, h4] at hs
  rw [Bool.xor_comm (signBool n a (maskXor a u)), hs]

private theorem clRev_one (n : Nat) : clRev n F (clOne n F) = clOne n F := by
  funext s
  simp only [clRev, clOne]
  by_cases h : s = maskEmpty n
  · subst h; rw [revBool_empty, applySign_false]
  · rw [clBasis_ne F n h, applySign_zero]

private theorem clRev_neg (n : Nat) (x : Cl n F) :
    clRev n F (clNeg n F x) = clNeg n F (clRev n F x) := by
  funext s; simp only [clRev, clNeg, applySign_neg]

private theorem clRev_add (n : Nat) (x y : Cl n F) :
    clRev n F (clAdd n F x y) = clAdd n F (clRev n F x) (clRev n F y) := by
  funext s; simp only [clRev, clAdd, applySign_add]

private theorem clRev_mul (n : Nat) (x y : Cl n F) :
    clRev n F (clMul n F x y) = clMul n F (clRev n F y) (clRev n F x) := by
  funext u
  simp only [clRev, clMul]
  rw [← sumMask_applySign]
  -- Change variable on RHS: s' = maskXor s u (so s' ^ u = s)
  rw [← sumMask_xor F n u (fun s' =>
    applySign F (signBool n s' (maskXor s' u))
      (F.mul (applySign F (revBool n s') (y s'))
             (applySign F (revBool n (maskXor s' u)) (x (maskXor s' u)))))]
  apply sumMask_congr F n
  intro s
  have hsu : maskXor (maskXor s u) u = s := maskXor_cancel_right s u
  rw [hsu, applySign_mul_left, applySign_mul_right, ← applySign_xor, ← applySign_xor,
      ← applySign_xor, F.mul_comm (y (maskXor s u)) (x s)]
  congr 1
  have hr := revBool_xor n s (maskXor s u)
  rw [maskXor_cancel_left] at hr
  rw [hr]
  cases revBool n s <;> cases revBool n (maskXor s u) <;>
    cases signBool n (maskXor s u) s <;> rfl

private theorem clRev_vol (n : Nat) :
    clRev n F (clVol n F) =
    if decide (n % 4 = 2 ∨ n % 4 = 3) then clNeg n F (clVol n F) else clVol n F := by
  funext s
  simp only [clRev, clVol]
  by_cases h : s = maskFull n
  · subst h
    rw [revBool_full]
    cases decide (n % 4 = 2 ∨ n % 4 = 3) <;> simp [applySign, clNeg]
  · rw [clBasis_ne F n h, applySign_zero]
    cases decide (n % 4 = 2 ∨ n % 4 = 3) <;> simp [clNeg, clBasis_ne F n h, f_neg_zero]

private theorem clVol_mul_vol (n : Nat) :
    clMul n F (clVol n F) (clVol n F) =
    if decide (n % 4 = 1 ∨ n % 4 = 2) then clNeg n F (clOne n F) else clOne n F := by
  rw [clVol, clMul_basis_basis, maskXor_self, signBool_full_full]
  funext s
  cases decide (n % 4 = 1 ∨ n % 4 = 2) <;> simp [applySign, clOne, clNeg]

private theorem clVec_at_single (n : Nat) (v : Fin n → F.carrier) (k : Fin n) :
    clVec n F v (maskSingle k) = v k := by
  simp only [clVec]
  rw [sumFin_single F n k]
  · simp [maskEq_self]
  · intro i hi
    have hne : maskSingle k ≠ maskSingle i := fun heq => hi (maskSingle_inj heq).symm
    rw [maskEq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem clVec_of_weight_ne_one (n : Nat) (v : Fin n → F.carrier) (s : Mask n)
    (hs : maskWeight n s ≠ 1) : clVec n F v s = F.zero := by
  simp only [clVec]
  trans sumFin F n (fun _ => F.zero)
  · apply sumFin_congr F n
    intro i
    have hne : s ≠ maskSingle i := by
      intro heq; subst heq; exact hs (maskWeight_single n i)
    rw [maskEq_false_of_ne hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  · exact sumFin_zero F n

private theorem clRev_clVec (n : Nat) (v : Fin n → F.carrier) :
    clRev n F (clVec n F v) = clVec n F v := by
  funext s
  simp only [clRev, clVec]
  have hpush : applySign F (revBool n s)
      (sumFin F n (fun i => if maskEq n s (maskSingle i) then v i else F.zero)) =
      sumFin F n (fun i => applySign F (revBool n s)
        (if maskEq n s (maskSingle i) then v i else F.zero)) := by
    cases revBool n s
    · rfl
    · exact (sumFin_neg F n _).symm
  rw [hpush]
  apply sumFin_congr F n
  intro i
  by_cases hi : s = maskSingle i
  · subst hi; rw [maskEq_self, revBool_single, applySign_false]
  · rw [maskEq_false_of_ne hi]; simp [applySign_zero]

private theorem clMul_clVec_left (n : Nat) (v : Fin n → F.carrier) (y : Cl n F) (u : Mask n) :
    clMul n F (clVec n F v) y u =
    sumFin F n (fun i =>
      applySign F (signBool n (maskSingle i) (maskXor (maskSingle i) u))
        (F.mul (v i) (y (maskXor (maskSingle i) u)))) := by
  simp only [clMul]
  rw [sumMask_of_weight_one]
  · apply sumFin_congr F n
    intro i
    rw [clVec_at_single]
  · intro s hs
    rw [clVec_of_weight_ne_one F n v s hs, f_zero_mul, applySign_zero]

private theorem clMul_clVec_right (n : Nat) (x : Cl n F) (w : Fin n → F.carrier) (u : Mask n) :
    clMul n F x (clVec n F w) u =
    sumFin F n (fun j =>
      applySign F (signBool n (maskXor u (maskSingle j)) (maskSingle j))
        (F.mul (x (maskXor u (maskSingle j))) (w j))) := by
  simp only [clMul]
  rw [← sumMask_xor F n u (fun s =>
    applySign F (signBool n s (maskXor s u)) (F.mul (x s) (clVec n F w (maskXor s u))))]
  rw [sumMask_of_weight_one]
  · apply sumFin_congr F n
    intro j
    have h1 : maskXor (maskXor (maskSingle j) u) u = maskSingle j := maskXor_cancel_right _ _
    rw [h1, maskXor_comm (maskSingle j) u, clVec_at_single]
  · intro t ht
    have h1 : maskXor (maskXor t u) u = t := maskXor_cancel_right t u
    rw [h1, clVec_of_weight_ne_one F n w t ht, f_mul_zero, applySign_zero]

private theorem clVec_mul_self (n : Nat) (v : Fin n → F.carrier) (hv : IsUnitVec n F v) :
    clMul n F (clVec n F v) (clVec n F v) = clNeg n F (clOne n F) := by
  funext u
  rw [clMul_clVec_left]
  by_cases hu : u = maskEmpty n
  · subst hu
    simp only [clNeg, clOne, clBasis_self]
    rw [← hv, ← sumFin_neg]
    apply sumFin_congr F n
    intro i
    rw [maskXor_empty_right, clVec_at_single, signBool_single_self, applySign_true]
  · simp only [clNeg, clOne, clBasis_ne F n hu, f_neg_zero]
    -- Expand clVec (maskXor (maskSingle i) u) via sumFin
    have hexp : ∀ i : Fin n,
        applySign F (signBool n (maskSingle i) (maskXor (maskSingle i) u))
          (F.mul (v i) (clVec n F v (maskXor (maskSingle i) u))) =
        sumFin F n (fun j =>
          if maskEq n (maskXor (maskSingle i) u) (maskSingle j) then
            applySign F (signBool n (maskSingle i) (maskSingle j)) (F.mul (v i) (v j))
          else F.zero) := by
      intro i
      simp only [clVec]
      rw [← sumFin_mul_left]
      cases hs : signBool n (maskSingle i) (maskXor (maskSingle i) u)
      · rw [applySign_false]
        apply sumFin_congr F n
        intro j
        by_cases hj : maskXor (maskSingle i) u = maskSingle j
        · rw [hj, maskEq_self]; simp only [↓reduceIte]
          rw [hj] at hs; rw [hs, applySign_false]
        · rw [maskEq_false_of_ne hj]; simp only [Bool.false_eq_true, ↓reduceIte, f_mul_zero]
      · rw [applySign_true, ← sumFin_neg]
        apply sumFin_congr F n
        intro j
        by_cases hj : maskXor (maskSingle i) u = maskSingle j
        · rw [hj, maskEq_self]; simp only [↓reduceIte]
          rw [hj] at hs; rw [hs, applySign_true]
        · rw [maskEq_false_of_ne hj]; simp only [Bool.false_eq_true, ↓reduceIte, f_mul_zero, f_neg_zero]
    rw [sumFin_congr F n hexp]
    apply sumFin_skew_zero F n
    intro i j
    by_cases hij : maskXor (maskSingle i) u = maskSingle j
    · have hne : i ≠ j := by
        intro heq; subst heq
        apply hu
        have := congrArg (maskXor (maskSingle i)) hij
        rw [maskXor_cancel_left, maskXor_self] at this
        exact this
      have hji : maskXor (maskSingle j) u = maskSingle i := by
        rw [← hij, maskXor_assoc, maskXor_self, maskXor_empty_right]
      rw [hij, hji, maskEq_self, maskEq_self]; simp only [↓reduceIte, F.mul_comm (v j) (v i)]
      have hcomm := signBool_single_ne_comm hne
      cases h1 : signBool n (maskSingle i) (maskSingle j) <;>
        cases h2 : signBool n (maskSingle j) (maskSingle i) <;>
        simp_all [applySign, f_neg_neg]
    · have hji : maskXor (maskSingle j) u ≠ maskSingle i := by
        intro heq; apply hij
        rw [← heq, maskXor_assoc, maskXor_self, maskXor_empty_right]
      rw [maskEq_false_of_ne hij, maskEq_false_of_ne hji]
      simp only [Bool.false_eq_true, ↓reduceIte, f_neg_zero]

private def stdVec (n : Nat) (F : BaseField) (k : Fin n) : Fin n → F.carrier :=
  fun i => if i = k then F.one else F.zero

private theorem stdVec_isUnit (n : Nat) (k : Fin n) : IsUnitVec n F (stdVec n F k) := by
  simp only [IsUnitVec]
  rw [sumFin_single F n k]
  · simp [stdVec, F.one_mul]
  · intro i hi; simp [stdVec, hi, f_zero_mul]

private theorem clVec_stdVec (n : Nat) (k : Fin n) :
    clVec n F (stdVec n F k) = clBasis n F (maskSingle k) := by
  funext s
  simp only [clVec, clBasis]
  rw [sumFin_single F n k]
  · simp [stdVec]
  · intro i hi
    simp only [stdVec, hi, ite_false, ite_self]

/-! ### Part 5: Spin Group Properties & Invariance -/

private theorem isSpin_mul (n : Nat) {g1 g2 : Cl n F}
    (h1 : IsSpin n F g1) (h2 : IsSpin n F g2) : IsSpin n F (clMul n F g1 g2) := by
  induction h1 with
  | one => rw [clOne_mul]; exact h2
  | mul_pair v w hv hw g hg ih =>
    rw [clMul_assoc]
    exact IsSpin.mul_pair v w hv hw _ ih

private theorem isSpin_gen_pair (n : Nat) (i j : Fin n) :
    IsSpin n F (clMul n F (clBasis n F (maskSingle i)) (clBasis n F (maskSingle j))) := by
  have h := IsSpin.mul_pair (stdVec n F i) (stdVec n F j)
    (stdVec_isUnit F n i) (stdVec_isUnit F n j) (clOne n F) IsSpin.one
  rw [clVec_stdVec, clVec_stdVec, clMul_one] at h
  exact h

private theorem isSpin_neg_one {n : Nat} (hn : 1 ≤ n) :
    IsSpin n F (clNeg n F (clOne n F)) := by
  let i0 : Fin n := ⟨0, hn⟩
  have h := isSpin_gen_pair F n i0 i0
  rw [clMul_basis_basis, maskXor_self, signBool_single_self] at h
  exact h

private theorem isSpin_neg {n : Nat} (hn : 1 ≤ n) {g : Cl n F} (hg : IsSpin n F g) :
    IsSpin n F (clNeg n F g) := by
  have h := isSpin_mul F n (isSpin_neg_one F hn) hg
  rw [clMul_neg_left, clOne_mul] at h
  exact h

/-- Product of basis generators from index 2*k up to 2*m - 1 is in Spin(n, F). -/
private def tailMask (n : Nat) (k : Nat) : Mask n :=
  fun i => decide (k ≤ i.val)

private theorem isSpin_tailMask_even {n : Nat} (hn : n % 2 = 0) :
    ∀ k, k ≤ n → k % 2 = 0 → IsSpin n F (clBasis n F (tailMask n k)) := by
  intro k hk hkeven
  -- Induction on (n - k) / 2
  have hrec : ∀ m, ∀ k, k ≤ n → n - k = 2 * m → IsSpin n F (clBasis n F (tailMask n k)) := by
    intro m
    induction m with
    | zero =>
      intro k hk hdiff
      have hkeq : k = n := by omega
      have hempty : tailMask n k = maskEmpty n := by
        funext i; simp only [tailMask, maskEmpty, decide_eq_false_iff_not]; omega
      rw [hempty]
      exact IsSpin.one
    | succ m ih =>
      intro k hk hdiff
      have hk0 : k < n := by omega
      have hk1 : k + 1 < n := by omega
      let i0 : Fin n := ⟨k, hk0⟩
      let i1 : Fin n := ⟨k + 1, hk1⟩
      have hpair := isSpin_gen_pair F n i0 i1
      have htail := ih (k + 2) (by omega) (by omega)
      -- Check the combined mask equals tailMask n k
      have hmask : maskXor (maskXor (maskSingle i0) (maskSingle i1)) (tailMask n (k + 2)) =
          tailMask n k := by
        funext ⟨j, hj⟩
        simp only [maskXor, maskSingle, tailMask, i0, i1, Fin.mk.injEq]
        by_cases hj0 : j = k
        · subst hj0; simp
        · by_cases hj1 : j = k + 1
          · subst hj1; simp [show ¬(k + 2 ≤ k + 1) by omega]
          · by_cases hj2 : k + 2 ≤ j
            · simp [hj0, hj1, hj2, show k ≤ j by omega]
            · simp [hj0, hj1, hj2, show ¬(k ≤ j) by omega]
      -- Check the sign: e_{i0} * e_{i1} * e_{tail(k+2)} has sign ±1, both in Spin!
      -- Either sign is false (+1) or true (-1); if -1, multiply by -1 (which is in Spin)!
      have hn1 : 1 ≤ n := by omega
      -- Actually hmul has nested applySign from clMul_basis_basis on hpair:
      have hsimp : clMul n F (fun u => applySign F (signBool n (maskSingle i0) (maskSingle i1))
            (clBasis n F (maskXor (maskSingle i0) (maskSingle i1)) u))
          (clBasis n F (tailMask n (k + 2))) =
        fun u => applySign F (xor (signBool n (maskSingle i0) (maskSingle i1))
            (signBool n (maskXor (maskSingle i0) (maskSingle i1)) (tailMask n (k + 2))))
          (clBasis n F (tailMask n k) u) := by
        funext u
        cases hb : signBool n (maskSingle i0) (maskSingle i1)
        · simp only [applySign_false, Bool.false_xor]
          rw [clMul_basis_basis, hmask]
        · simp only [applySign_true, Bool.true_xor]
          change clMul n F (clNeg n F (clBasis n F (maskXor (maskSingle i0) (maskSingle i1))))
            (clBasis n F (tailMask n (k + 2))) u = _
          rw [clMul_neg_left, clMul_basis_basis, hmask]
          simp only [clNeg, applySign_not]
      -- Use hmul before the second clMul_basis_basis
      have hmul2 := isSpin_mul F n hpair htail
      rw [clMul_basis_basis] at hmul2
      rw [hsimp] at hmul2
      cases hb : xor (signBool n (maskSingle i0) (maskSingle i1))
          (signBool n (maskXor (maskSingle i0) (maskSingle i1)) (tailMask n (k + 2)))
      · simp only [hb, applySign_false] at hmul2
        exact hmul2
      · simp only [hb, applySign_true] at hmul2
        have hneg := isSpin_neg F hn1 hmul2
        have hEq : clNeg n F (fun u => F.neg (clBasis n F (tailMask n k) u)) =
            clBasis n F (tailMask n k) := by
          funext u; simp [clNeg, f_neg_neg]
        rw [hEq] at hneg
        exact hneg
  exact hrec ((n - k) / 2) k hk (by omega)

private theorem isSpin_vol {n : Nat} (hn : n % 2 = 0) : IsSpin n F (clVol n F) := by
  have h := isSpin_tailMask_even F hn 0 (Nat.zero_le n) rfl
  have hfull : tailMask n 0 = maskFull n := by
    funext i; simp [tailMask, maskFull]
  rw [hfull] at h
  exact h

private theorem clMul_isEven_isEven (n : Nat) {x y : Cl n F}
    (hx : IsEven n F x) (hy : IsEven n F y) : IsEven n F (clMul n F x y) := by
  intro u hu
  simp only [clMul]
  rw [← sumMask_zero F n]
  apply sumMask_congr F n
  intro s
  cases hs : maskParity n s
  · have ht : maskParity n (maskXor s u) = true := by
      rw [maskParity_xor, hs, hu]; rfl
    rw [hy _ ht, f_mul_zero, applySign_zero]
  · rw [hx _ hs, f_zero_mul, applySign_zero]

private theorem clVec_mul_clVec_isEven (n : Nat) (v w : Fin n → F.carrier) :
    IsEven n F (clMul n F (clVec n F v) (clVec n F w)) := by
  intro u hu
  rw [clMul_clVec_left, ← sumFin_zero F n]
  apply sumFin_congr F n
  intro i
  have hpar : maskParity n (maskXor (maskSingle i) u) = false := by
    rw [maskParity_xor, maskParity_single, hu]; rfl
  have hwt : maskWeight n (maskXor (maskSingle i) u) ≠ 1 := by
    intro h1
    rw [maskWeight_parity, h1] at hpar
    exact Bool.noConfusion hpar
  rw [clVec_of_weight_ne_one F n w _ hwt, f_mul_zero, applySign_zero]

private theorem isSpin_isEven (n : Nat) {g : Cl n F} (hg : IsSpin n F g) : IsEven n F g := by
  induction hg with
  | one =>
    intro s hs
    have hne : s ≠ maskEmpty n := by
      intro heq; subst heq; rw [maskParity_empty] at hs; exact Bool.noConfusion hs
    exact clBasis_ne F n hne
  | mul_pair v w _ _ g _ ih =>
    exact clMul_isEven_isEven F n (clVec_mul_clVec_isEven F n v w) ih

private theorem isSpin_mul_rev (n : Nat) {g : Cl n F} (hg : IsSpin n F g) :
    clMul n F g (clRev n F g) = clOne n F := by
  induction hg with
  | one => rw [clRev_one, clOne_mul]
  | mul_pair v w hv hw g _ ih =>
    rw [clRev_mul, clRev_mul, clRev_clVec, clRev_clVec]
    rw [clMul_assoc F n (clMul n F (clVec n F v) (clVec n F w)) g]
    rw [← clMul_assoc F n g (clRev n F g), ih, clOne_mul]
    rw [clMul_assoc F n (clVec n F v) (clVec n F w),
        ← clMul_assoc F n (clVec n F w) (clVec n F w),
        clVec_mul_self F n w hw, clMul_neg_left, clOne_mul,
        clMul_neg_right, clVec_mul_self F n v hv, clNeg_neg]

private theorem isSpin_rev_mul (n : Nat) {g : Cl n F} (hg : IsSpin n F g) :
    clMul n F (clRev n F g) g = clOne n F := by
  induction hg with
  | one => rw [clRev_one, clOne_mul]
  | mul_pair v w hv hw g _ ih =>
    rw [clRev_mul, clRev_mul, clRev_clVec, clRev_clVec]
    rw [clMul_assoc F n (clRev n F g), ← clMul_assoc F n (clMul n F (clVec n F w) (clVec n F v))]
    rw [clMul_assoc F n (clVec n F w) (clVec n F v),
        ← clMul_assoc F n (clVec n F v) (clVec n F v),
        clVec_mul_self F n v hv, clMul_neg_left, clOne_mul,
        clMul_neg_right, clVec_mul_self F n w hw, clNeg_neg, clOne_mul]
    exact ih

private theorem isEven_rev (n : Nat) {x : Cl n F} (hx : IsEven n F x) :
    IsEven n F (clRev n F x) := by
  intro s hs
  simp only [clRev, hx s hs, applySign_zero]

private theorem isSpin_conj_even (n : Nat) {g : Cl n F} (hg : IsSpin n F g)
    {x : Cl n F} (hx : IsEven n F x) : IsEven n F (conjAct n F g x) := by
  exact clMul_isEven_isEven F n (clMul_isEven_isEven F n (isSpin_isEven F n hg) hx)
    (isEven_rev F n (isSpin_isEven F n hg))

/-- Single unit-vector reflection on vectors: -v * u * v = clVec (reflVec v u). -/
private def reflVec (n : Nat) (F : BaseField) (v u : Fin n → F.carrier) : Fin n → F.carrier :=
  fun i => F.add (F.neg (u i))
    (F.mul (F.add F.one F.one) (F.mul (sumFin F n (fun j => F.mul (v j) (u j))) (v i)))

private theorem clVec_refl_vec (n : Nat) (v u : Fin n → F.carrier) (hv : IsUnitVec n F v) :
    clNeg n F (clMul n F (clMul n F (clVec n F v) (clVec n F u)) (clVec n F v)) =
    clVec n F (reflVec n F v u) := by
  -- First prove clVec v * clVec u + clVec u * clVec v = -2 * dot(v, u) * 1
  have hanti : ∀ s,
      clAdd n F (clMul n F (clVec n F v) (clVec n F u))
                (clMul n F (clVec n F u) (clVec n F v)) s =
      if maskEq n s (maskEmpty n) then
        F.neg (F.mul (F.add F.one F.one) (sumFin F n (fun j => F.mul (v j) (u j))))
      else F.zero := by
    intro s
    simp only [clAdd, clMul_clVec_left]
    by_cases hs : s = maskEmpty n
    · subst hs
      rw [maskEq_self]; simp only [↓reduceIte]
      rw [f_right_distrib, F.one_mul, f_neg_add_distrib]
      congr 1
      · rw [← sumFin_neg F n]
        apply sumFin_congr F n; intro i
        rw [maskXor_empty_right, clVec_at_single, signBool_single_self, applySign_true]
      · rw [← sumFin_neg F n]
        apply sumFin_congr F n; intro i
        rw [maskXor_empty_right, clVec_at_single, signBool_single_self, applySign_true, F.mul_comm]
    · rw [maskEq_false_of_ne hs]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hexp : ∀ (a b : Fin n → F.carrier) (i : Fin n),
          applySign F (signBool n (maskSingle i) (maskXor (maskSingle i) s))
            (F.mul (a i) (clVec n F b (maskXor (maskSingle i) s))) =
          sumFin F n (fun j =>
            if maskEq n (maskXor (maskSingle i) s) (maskSingle j) then
              applySign F (signBool n (maskSingle i) (maskSingle j)) (F.mul (a i) (b j))
            else F.zero) := by
        intro a b i
        simp only [clVec]
        rw [← sumFin_mul_left]
        cases hsg : signBool n (maskSingle i) (maskXor (maskSingle i) s)
        · rw [applySign_false]
          apply sumFin_congr F n; intro j
          by_cases hj : maskXor (maskSingle i) s = maskSingle j
          · rw [hj, maskEq_self]; simp only [↓reduceIte]; rw [hj] at hsg; rw [hsg, applySign_false]
          · rw [maskEq_false_of_ne hj]; simp only [Bool.false_eq_true, ↓reduceIte, f_mul_zero]
        · rw [applySign_true, ← sumFin_neg]
          apply sumFin_congr F n; intro j
          by_cases hj : maskXor (maskSingle i) s = maskSingle j
          · rw [hj, maskEq_self]; simp only [↓reduceIte]; rw [hj] at hsg; rw [hsg, applySign_true]
          · rw [maskEq_false_of_ne hj]; simp only [Bool.false_eq_true, ↓reduceIte, f_mul_zero, f_neg_zero]
      rw [sumFin_congr F n (hexp v u), sumFin_congr F n (hexp u v)]
      rw [sumFin_swap F n (fun i j =>
        if maskEq n (maskXor (maskSingle i) s) (maskSingle j) then
          applySign F (signBool n (maskSingle i) (maskSingle j)) (F.mul (u i) (v j))
        else F.zero)]
      rw [← sumFin_add]
      trans sumFin F n (fun _ => F.zero)
      · apply sumFin_congr F n; intro i
        rw [← sumFin_add]
        trans sumFin F n (fun _ => F.zero)
        · apply sumFin_congr F n; intro j
          by_cases hij : maskXor (maskSingle i) s = maskSingle j
          · have hne : i ≠ j := by
              intro heq; subst heq; apply hs
              have := congrArg (maskXor (maskSingle i)) hij
              rw [maskXor_cancel_left, maskXor_self] at this; exact this
            have hji : maskXor (maskSingle j) s = maskSingle i := by
              rw [← hij, maskXor_assoc, maskXor_self, maskXor_empty_right]
            rw [hij, hji, maskEq_self, maskEq_self]; simp only [↓reduceIte]; rw [F.mul_comm (u j) (v i)]
            have hcomm := signBool_single_ne_comm hne
            cases h1 : signBool n (maskSingle i) (maskSingle j) <;>
              cases h2 : signBool n (maskSingle j) (maskSingle i) <;>
              simp_all [applySign, F.add_neg, f_neg_add]
          · have hji : maskXor (maskSingle j) s ≠ maskSingle i := by
              intro heq; apply hij
              rw [← heq, maskXor_assoc, maskXor_self, maskXor_empty_right]
            rw [maskEq_false_of_ne hij, maskEq_false_of_ne hji]
            simp only [Bool.false_eq_true, ↓reduceIte, F.zero_add]
        · exact sumFin_zero F n
      · exact sumFin_zero F n
  -- Now compute -(v * u * v): since v * u = -(u * v) + (-2*dot)*1,
  -- -(v * u * v) = u * v^2 + (2*dot) * v = -u + (2*dot) * v
  let c := F.mul (F.add F.one F.one) (sumFin F n (fun j => F.mul (v j) (u j)))
  have hvu : clMul n F (clVec n F v) (clVec n F u) =
      clAdd n F (clNeg n F (clMul n F (clVec n F u) (clVec n F v)))
        (fun s => if maskEq n s (maskEmpty n) then F.neg c else F.zero) := by
    funext s
    have h1 := hanti s
    simp only [clAdd] at h1 ⊢
    apply f_add_right_cancel F (c := clMul n F (clVec n F u) (clVec n F v) s)
    simp only [clNeg]
    rw [F.add_assoc, F.add_comm (if maskEq n s (maskEmpty n) then F.neg c else F.zero),
        ← F.add_assoc, f_neg_add F, F.zero_add]
    exact h1
  rw [hvu, clMul_add_left, clMul_neg_left, clMul_assoc F n, clVec_mul_self F n v hv,
      clMul_neg_right, clMul_one, clNeg_neg, clNeg_add]
  funext s
  simp only [clAdd, clNeg]
  -- Second term: -((if s = empty then -c else 0) * clVec v) = c * clVec v
  have h2 : clMul n F (fun t => if maskEq n t (maskEmpty n) then F.neg c else F.zero) (clVec n F v) s =
      F.neg (F.mul c (clVec n F v s)) := by
    simp only [clMul]
    rw [sumMask_single F n (maskEmpty n)]
    · rw [maskEq_self]; simp only [↓reduceIte, maskXor_empty_left, signBool_empty_left, applySign_false, f_neg_mul]
    · intro t ht
      rw [maskEq_false_of_ne ht]; simp only [Bool.false_eq_true, ↓reduceIte, f_zero_mul, applySign_zero]
  rw [h2, f_neg_neg]
  -- Now compare with clVec (reflVec v u) s
  simp only [clVec, reflVec]
  rw [← sumFin_neg, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr F n
  intro i
  by_cases hi : s = maskSingle i
  · rw [hi, maskEq_self]; simp only [↓reduceIte, c, F.mul_assoc]
  · rw [maskEq_false_of_ne hi]; simp only [Bool.false_eq_true, ↓reduceIte, f_neg_zero, f_mul_zero, F.zero_add]

private theorem isSpin_conj_vec (n : Nat) {g : Cl n F} (hg : IsSpin n F g)
    (u : Fin n → F.carrier) : ∃ u', conjAct n F g (clVec n F u) = clVec n F u' := by
  induction hg generalizing u with
  | one =>
    refine ⟨u, ?_⟩
    simp only [conjAct, clOne_mul, clRev_one, clMul_one]
  | mul_pair v w hv hw g _ ih =>
    rcases ih u with ⟨u1, hu1⟩
    refine ⟨reflVec n F v (reflVec n F w u1), ?_⟩
    simp only [conjAct] at hu1 ⊢
    rw [clRev_mul, clRev_mul, clRev_clVec, clRev_clVec]
    rw [clMul_assoc F n (clMul n F (clVec n F v) (clVec n F w)) g,
        clMul_assoc F n (clMul n F (clVec n F v) (clVec n F w)),
        ← clMul_assoc F n (clMul n F g (clVec n F u)) (clRev n F g),
        hu1]
    have hneg_w : clMul n F (clMul n F (clVec n F w) (clVec n F u1)) (clVec n F w) =
        clNeg n F (clVec n F (reflVec n F w u1)) := by
      rw [← clVec_refl_vec F n w u1 hw, clNeg_neg]
    rw [clMul_assoc F n (clVec n F v) (clVec n F w),
        ← clMul_assoc F n (clVec n F u1) (clVec n F w),
        ← clMul_assoc F n (clVec n F w) (clMul n F (clVec n F u1) (clVec n F w)),
        ← clMul_assoc F n (clVec n F w) (clVec n F u1),
        hneg_w, clMul_neg_left, clMul_neg_right, ← clMul_assoc F n (clVec n F v)]
    exact clVec_refl_vec F n v (reflVec n F w u1) hv

/-- Single unit-vector conjugation preserves bivectors (grade-2 subspace so(n)). -/
private theorem clVec_refl_bivec (n : Nat) (v : Fin n → F.carrier) {x : Cl n F}
    (hx : IsBivec n F x) :
    IsBivec n F (clNeg n F (clMul n F (clMul n F (clVec n F v) x) (clVec n F v))) := by
  intro u hu
  simp only [clNeg]
  suffices h : clMul n F (clMul n F (clVec n F v) x) (clVec n F v) u = F.zero by
    rw [h, f_neg_zero]
  rw [clMul_clVec_right]
  have hinner : ∀ j : Fin n,
      applySign F (signBool n (maskXor u (maskSingle j)) (maskSingle j))
        (F.mul (clMul n F (clVec n F v) x (maskXor u (maskSingle j))) (v j)) =
      sumFin F n (fun i =>
        let s := maskXor (maskSingle i) (maskXor u (maskSingle j))
        applySign F (xor (signBool n (maskXor u (maskSingle j)) (maskSingle j))
                         (signBool n (maskSingle i) s))
          (F.mul (F.mul (v i) (x s)) (v j))) := by
    intro j
    rw [clMul_clVec_left, ← sumFin_mul_right]
    cases hb : signBool n (maskXor u (maskSingle j)) (maskSingle j)
    · rw [applySign_false]
      apply sumFin_congr F n; intro i
      simp only [applySign_mul_left, Bool.false_xor]
    · rw [applySign_true, ← sumFin_neg]
      apply sumFin_congr F n; intro i
      rw [applySign_mul_left, ← applySign_not]
      simp only [Bool.true_xor]
  rw [sumFin_congr F n hinner]
  apply sumFin_skew_zero F n
  intro j i
  dsimp only
  -- Note: s_ji = {i} ^ (u ^ {j}) = {j} ^ (u ^ {i}) = s_ij!
  have hs_eq : maskXor (maskSingle j) (maskXor u (maskSingle i)) =
      maskXor (maskSingle i) (maskXor u (maskSingle j)) := by
    rw [maskXor_comm u (maskSingle i), ← maskXor_assoc, maskXor_comm (maskSingle j) (maskSingle i),
        maskXor_assoc, maskXor_comm (maskSingle j) u]
  rw [hs_eq]
  let s := maskXor (maskSingle i) (maskXor u (maskSingle j))
  by_cases hws : maskWeight n s = 2
  · -- Since |u| ≠ 2 and |s| = 2 and u = {i} ^ s ^ {j}, we must have i ≠ j and s i = s j!
    have hu_eq : u = maskXor (maskXor s (maskSingle i)) (maskSingle j) := by
      funext k; simp only [s, maskXor]
      cases u k <;> cases maskSingle i k <;> cases maskSingle j k <;> rfl
    have hij : i ≠ j := by
      intro heq; subst heq
      rw [maskXor_cancel_right] at hu_eq
      exact hu (hu_eq ▸ hws)
    have hsi_eq_sj : s i = s j := by
      have hw1 := maskWeight_xor_single n s i
      have hw2 := maskWeight_xor_single n (maskXor s (maskSingle i)) j
      rw [← hu_eq] at hw2
      have hbit : maskXor s (maskSingle i) j = s j := by
        simp only [maskXor, maskSingle, decide_eq_false hij.symm, Bool.xor_false]
      rw [hbit, hw1, hws] at hw2
      cases hsi : s i <;> cases hsj : s j
      · rfl
      · simp [hsi, hsj] at hw2; exact absurd hw2 hu
      · simp [hsi, hsj] at hw2; exact absurd hw2 hu
      · rfl
    -- Now prove the two sign bits are opposite!
    have hpar_s : maskParity n s = false := by
      rw [maskWeight_parity, hws]; rfl
    have hmul_eq : F.mul (F.mul (v j) (x s)) (v i) = F.mul (F.mul (v i) (x s)) (v j) := by
      rw [F.mul_assoc, F.mul_comm (x s) (v i), ← F.mul_assoc, F.mul_comm (v j) (v i),
          F.mul_assoc, F.mul_comm (v j) (x s), ← F.mul_assoc]
    rw [hmul_eq]
    have h1 : maskXor u (maskSingle j) = maskXor (maskSingle i) s := by
      simp only [s, maskXor_cancel_left]
    have h2 : maskXor u (maskSingle i) = maskXor (maskSingle j) s := by
      funext k; simp only [s, maskXor]
      cases u k <;> cases maskSingle i k <;> cases maskSingle j k <;> rfl
    have hLsign : signBool n (maskXor u (maskSingle i)) (maskSingle i) =
        xor (signBool n (maskSingle j) (maskSingle i)) (signBool n s (maskSingle i)) := by
      rw [h2, signBool_xor_left]
    have hRsign : signBool n (maskXor u (maskSingle j)) (maskSingle j) =
        xor (signBool n (maskSingle i) (maskSingle j)) (signBool n s (maskSingle j)) := by
      rw [h1, signBool_xor_left]
    change applySign F (xor (signBool n (maskXor u (maskSingle i)) (maskSingle i))
                            (signBool n (maskSingle j) s))
             (F.mul (F.mul (v i) (x s)) (v j)) =
           F.neg (applySign F (xor (signBool n (maskXor u (maskSingle j)) (maskSingle j))
                                   (signBool n (maskSingle i) s))
             (F.mul (F.mul (v i) (x s)) (v j)))
    rw [hLsign, hRsign]
    have hci := signBool_single_comm n i s
    have hcj := signBool_single_comm n j s
    have hcij := signBool_single_ne_comm hij
    rw [hpar_s, Bool.false_xor] at hci hcj
    rw [← hsi_eq_sj] at hcj
    have hflip :
        xor (xor (signBool n (maskSingle j) (maskSingle i))
                 (xor (signBool n s (maskSingle i)) (signBool n (maskSingle j) s)))
            (xor (signBool n (maskSingle i) (maskSingle j))
                 (xor (signBool n s (maskSingle j)) (signBool n (maskSingle i) s))) = true := by
      have hbool : ∀ a1 a2 b1 b2 c1 c2 sb : Bool,
          xor a1 a2 = sb → xor b1 b2 = sb → xor c1 c2 = true →
          xor (xor c2 (xor a2 b1)) (xor c1 (xor b2 a1)) = true := by
        intro a1 a2 b1 b2 c1 c2 sb
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases sb <;> simp_all
      exact hbool _ _ _ _ _ _ _ hci hcj hcij
    have hnot := bool_eq_not_of_xor_true hflip
    rw [Bool.xor_assoc, Bool.xor_assoc]
    rw [hnot, applySign_not]
  · rw [hx s hws, f_mul_zero, f_zero_mul, f_mul_zero, f_zero_mul,
        applySign_zero, applySign_zero, f_neg_zero]

private theorem isSpin_conj_bivec (n : Nat) {g : Cl n F} (hg : IsSpin n F g)
    {x : Cl n F} (hx : IsBivec n F x) : IsBivec n F (conjAct n F g x) := by
  induction hg generalizing x with
  | one =>
    simp only [conjAct, clOne_mul, clRev_one, clMul_one]
    exact hx
  | mul_pair v w _ _ g _ ih =>
    have hx1 : IsBivec n F (conjAct n F g x) := ih hx
    have hstep : conjAct n F (clMul n F (clMul n F (clVec n F v) (clVec n F w)) g) x =
        clNeg n F (clMul n F (clMul n F (clVec n F v)
          (clNeg n F (clMul n F (clMul n F (clVec n F w) (conjAct n F g x)) (clVec n F w))))
          (clVec n F v)) := by
      simp only [conjAct]
      rw [clRev_mul, clRev_mul, clRev_clVec, clRev_clVec]
      rw [clMul_neg_right, clMul_neg_left, clNeg_neg]
      simp only [clMul_assoc]
    rw [hstep]
    exact clVec_refl_bivec F n v (clVec_refl_bivec F n w hx1)

/-! ### Part 6: Commutation & Center Classification -/

private theorem clVol_comm_even {n : Nat} (hn : n % 2 = 0) {x : Cl n F} (hx : IsEven n F x) :
    clMul n F (clVol n F) x = clMul n F x (clVol n F) := by
  funext u
  rw [clVol, clMul_basis_left, clMul_basis_right, maskXor_comm u (maskFull n)]
  let s := maskXor (maskFull n) u
  cases hs : maskParity n s
  · have hc := signBool_full_comm n s
    simp only [hn, decide_true, hs, Bool.and_false] at hc
    rw [bool_eq_of_xor_false hc]
  · rw [hx s hs, applySign_zero, applySign_zero]

private theorem clVol_anticomm_vec {n : Nat} (hn : n % 2 = 0) (v : Fin n → F.carrier) :
    clMul n F (clVol n F) (clVec n F v) = clNeg n F (clMul n F (clVec n F v) (clVol n F)) := by
  funext u
  simp only [clNeg, clVol, clMul_basis_left, clMul_basis_right, maskXor_comm u (maskFull n)]
  let s := maskXor (maskFull n) u
  by_cases hwt : maskWeight n s = 1
  · have hpar : maskParity n s = true := by rw [maskWeight_parity, hwt]; rfl
    have hc := signBool_full_comm n s
    simp only [hn, decide_true, hpar, Bool.and_true] at hc
    rw [bool_eq_not_of_xor_true hc, applySign_not]
  · rw [clVec_of_weight_ne_one F n v s hwt, applySign_zero, applySign_zero, f_neg_zero]

private theorem one_inCenter (n : Nat) : InCenter n F (clOne n F) :=
  ⟨IsSpin.one, fun _ _ => by rw [clOne_mul, clMul_one]⟩

private theorem neg_one_inCenter {n : Nat} (hn : 1 ≤ n) :
    InCenter n F (clNeg n F (clOne n F)) :=
  ⟨isSpin_neg_one F hn, fun _ _ => by
    rw [clMul_neg_left, clMul_neg_right, clOne_mul, clMul_one]⟩

private theorem vol_inCenter {n : Nat} (hn : n % 2 = 0) : InCenter n F (clVol n F) :=
  ⟨isSpin_vol F hn, fun h hh => clVol_comm_even F hn (isSpin_isEven F n hh)⟩

private theorem neg_vol_inCenter {n : Nat} (hn1 : 1 ≤ n) (hn : n % 2 = 0) :
    InCenter n F (clNeg n F (clVol n F)) :=
  ⟨isSpin_neg F hn1 (isSpin_vol F hn), fun h hh => by
    rw [clMul_neg_left, clMul_neg_right, clVol_comm_even F hn (isSpin_isEven F n hh)]⟩

/-- If an even element z commutes with e_i * e_j for all i, j, then z is supported
    only on maskEmpty and maskFull. -/
private theorem center_support {n : Nat} {z : Cl n F} (hz : InCenter n F z) :
    ∀ s, s ≠ maskEmpty n → s ≠ maskFull n → z s = F.zero := by
  intro s hne_empty hne_full
  -- Since s ≠ empty, ∃ i, s i = true; since s ≠ full, ∃ j, s j = false.
  have hex_true : ∃ i : Fin n, s i = true := by
    by_contra h
    apply hne_empty
    funext i
    cases hsi : s i
    · rfl
    · exact absurd ⟨i, hsi⟩ h
  have hex_false : ∃ j : Fin n, s j = false := by
    by_contra h
    apply hne_full
    funext j
    cases hsj : s j
    · exact absurd ⟨j, hsj⟩ h
    · rfl
  rcases hex_true with ⟨i, hi⟩
  rcases hex_false with ⟨j, hj⟩
  have hcomm := hz.2 _ (isSpin_gen_pair F n i j)
  rw [clMul_basis_basis] at hcomm
  -- Evaluate hcomm at u = maskXor (maskXor (maskSingle i) (maskSingle j)) s
  let p := maskXor (maskSingle i) (maskSingle j)
  let u := maskXor p s
  have hcomm_u := congrFun hcomm u
  -- Strip the outer applySign from (e_i * e_j)
  have hL : clMul n F z (fun t => applySign F (signBool n (maskSingle i) (maskSingle j))
        (clBasis n F p t)) u =
      applySign F (xor (signBool n (maskSingle i) (maskSingle j)) (signBool n s p)) (z s) := by
    cases hb : signBool n (maskSingle i) (maskSingle j)
    · simp only [applySign_false, Bool.false_xor]
      rw [clMul_basis_right]
      have hup : maskXor u p = s := by
        simp only [u, maskXor_comm p s, maskXor_cancel_right]
      rw [hup]
    · simp only [applySign_true, Bool.true_xor]
      change clMul n F z (clNeg n F (clBasis n F p)) u = _
      rw [clMul_neg_right]
      simp only [clNeg]
      rw [clMul_basis_right]
      have hup : maskXor u p = s := by
        simp only [u, maskXor_comm p s, maskXor_cancel_right]
      rw [hup, applySign_not]
  have hR : clMul n F (fun t => applySign F (signBool n (maskSingle i) (maskSingle j))
        (clBasis n F p t)) z u =
      applySign F (xor (signBool n (maskSingle i) (maskSingle j)) (signBool n p s)) (z s) := by
    cases hb : signBool n (maskSingle i) (maskSingle j)
    · simp only [applySign_false, Bool.false_xor]
      rw [clMul_basis_left]
      have hpu : maskXor p u = s := by simp only [u, maskXor_cancel_left]
      rw [hpu]
    · simp only [applySign_true, Bool.true_xor]
      change clMul n F (clNeg n F (clBasis n F p)) z u = _
      rw [clMul_neg_left]
      simp only [clNeg]
      rw [clMul_basis_left]
      have hpu : maskXor p u = s := by simp only [u, maskXor_cancel_left]
      rw [hpu, applySign_not]
  rw [hL, hR] at hcomm_u
  -- Show signBool n p s ≠ signBool n s p when s is even and s i = true, s j = false!
  cases hpar : maskParity n s
  · have hpx : xor (signBool n p s) (signBool n s p) = true := by
      simp only [p, signBool_xor_left, signBool_xor_right]
      have hci := signBool_single_comm n i s
      have hcj := signBool_single_comm n j s
      rw [hpar, hi] at hci
      rw [hpar, hj] at hcj
      rw [Bool.false_xor] at hci hcj
      exact xor4_true hci hcj
    rw [bool_eq_not_of_xor_true hpx] at hcomm_u
    cases hb : signBool n (maskSingle i) (maskSingle j) <;>
      cases h2 : signBool n s p
    · simp only [hb, h2, Bool.not_false, Bool.false_xor, applySign_false, applySign_true] at hcomm_u
      exact f_neg_eq_self F hcomm_u.symm
    · simp only [hb, h2, Bool.not_true, Bool.false_xor, applySign_false, applySign_true] at hcomm_u
      exact f_neg_eq_self F hcomm_u
    · simp only [hb, h2, Bool.not_false, Bool.true_xor, Bool.not_true, applySign_false, applySign_true] at hcomm_u
      exact f_neg_eq_self F hcomm_u
    · simp only [hb, h2, Bool.not_true, Bool.true_xor, Bool.not_false, applySign_false, applySign_true] at hcomm_u
      exact f_neg_eq_self F hcomm_u.symm
  · exact isSpin_isEven F n hz.1 s hpar

private theorem center_classify_odd {n : Nat} (hn3 : 3 ≤ n) (hodd : n % 2 = 1) (z : Cl n F) :
    InCenter n F z ↔ z = clOne n F ∨ z = clNeg n F (clOne n F) := by
  constructor
  · intro hz
    have hfull_zero : z (maskFull n) = F.zero := by
      apply isSpin_isEven F n hz.1
      rw [maskParity_full, hodd]; rfl
    have hz_scalar : ∀ s, s ≠ maskEmpty n → z s = F.zero := by
      intro s hs
      by_cases hf : s = maskFull n
      · subst hf; exact hfull_zero
      · exact center_support F hz s hs hf
    -- Compute (z * clRev z) (maskEmpty n) = z(empty)^2 = 1
    have hnorm := congrFun (isSpin_mul_rev F n hz.1) (maskEmpty n)
    simp only [clMul, clOne, clBasis_self] at hnorm
    rw [sumMask_single F n (maskEmpty n)] at hnorm
    · simp only [maskXor_empty_left, signBool_empty_left, applySign_false, clRev, revBool_empty] at hnorm
      rcases f_sq_eq_one F hnorm with ha | ha
      · left; funext s
        by_cases hs : s = maskEmpty n
        · subst hs; rw [ha, clOne, clBasis_self]
        · rw [hz_scalar s hs, clOne, clBasis_ne F n hs]
      · right; funext s
        by_cases hs : s = maskEmpty n
        · subst hs; rw [ha, clNeg, clOne, clBasis_self]
        · rw [hz_scalar s hs, clNeg, clOne, clBasis_ne F n hs, f_neg_zero]
    · intro s hs
      rw [hz_scalar s hs, f_zero_mul, applySign_zero]
  · rintro (rfl | rfl)
    · exact one_inCenter F n
    · exact neg_one_inCenter F (by omega)

private theorem maskEmpty_ne_maskFull {n : Nat} (hn : 1 ≤ n) : maskEmpty n ≠ maskFull n := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  exact Bool.noConfusion h0

private theorem center_classify_even {n : Nat} (hn3 : 3 ≤ n) (heven : n % 2 = 0) (z : Cl n F) :
    InCenter n F z ↔
      z = clOne n F ∨ z = clNeg n F (clOne n F) ∨
      z = clVol n F ∨ z = clNeg n F (clVol n F) := by
  have hn1 : 1 ≤ n := by omega
  have hne_ef : maskEmpty n ≠ maskFull n := maskEmpty_ne_maskFull hn1
  constructor
  · intro hz
    let a := z (maskEmpty n)
    let b := z (maskFull n)
    have hz_supp : ∀ s, s ≠ maskEmpty n → s ≠ maskFull n → z s = F.zero :=
      center_support F hz
    -- Helper: z = a * 1 + b * vol
    have hz_eq : z = clAdd n F (fun s => if maskEq n s (maskEmpty n) then a else F.zero)
                               (fun s => if maskEq n s (maskFull n) then b else F.zero) := by
      funext s
      simp only [clAdd]
      by_cases h1 : s = maskEmpty n
      · subst h1; rw [maskEq_self, maskEq_false_of_ne hne_ef]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ f_add_zero]
      · by_cases h2 : s = maskFull n
        · subst h2; rw [maskEq_self, maskEq_false_of_ne hne_ef.symm]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ F.zero_add]
        · rw [maskEq_false_of_ne h1, maskEq_false_of_ne h2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ F.zero_add]
          exact hz_supp s h1 h2
    -- Compute z * clRev z = (a^2 + b^2) * 1 + ...
    have hnorm := isSpin_mul_rev F n hz.1
    have hnorm_empty : F.add (F.mul a a) (F.mul b b) = F.one := by
      have h0 := congrFun hnorm (maskEmpty n)
      simp only [clMul, clOne, clBasis_self] at h0
      -- Split sumMask into empty + full
      have hsplit : sumMask F n (fun s =>
          applySign F (signBool n s (maskXor s (maskEmpty n)))
            (F.mul (z s) (clRev n F z (maskXor s (maskEmpty n))))) =
          F.add (F.mul a a) (F.mul b b) := by
        have hdecomp : ∀ s,
            applySign F (signBool n s (maskXor s (maskEmpty n)))
              (F.mul (z s) (clRev n F z (maskXor s (maskEmpty n)))) =
            F.add (if maskEq n s (maskEmpty n) then F.mul a a else F.zero)
                  (if maskEq n s (maskFull n) then F.mul b b else F.zero) := by
          intro s
          rw [maskXor_empty_right]
          by_cases h1 : s = maskEmpty n
          · subst h1
            rw [maskEq_self, maskEq_false_of_ne hne_ef]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ f_add_zero,
                signBool_empty_left, applySign_false, clRev, revBool_empty, applySign_false]
          · by_cases h2 : s = maskFull n
            · subst h2
              rw [maskEq_self, maskEq_false_of_ne hne_ef.symm]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ F.zero_add,
                  clRev, applySign_mul_right, ← applySign_xor, signBool_full_full, revBool_full]
              have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
              rcases hmod with hm | hm <;> simp [hm, applySign, b]
            · rw [maskEq_false_of_ne h1, maskEq_false_of_ne h2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ F.zero_add,
                  hz_supp s h1 h2, f_zero_mul, applySign_zero]
        rw [sumMask_congr F n hdecomp, sumMask_add]
        rw [sumMask_single F n (maskEmpty n) _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl),
            sumMask_single F n (maskFull n) _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl)]
        rw [maskEq_self, maskEq_self]; simp only [↓reduceIte]
      rw [hsplit] at h0
      exact h0
    -- Now prove a * b = 0 in BOTH cases (n % 4 = 0 and n % 4 = 2)!
    have hab : F.mul a b = F.zero := by
      have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
      rcases hmod with hm | hm
      · -- Case n % 4 = 0: coefficient of maskFull in z * clRev z is 2*a*b = 0!
        have hf := congrFun hnorm (maskFull n)
        simp only [clMul, clOne, clBasis_ne F n hne_ef.symm] at hf
        have hsplit : sumMask F n (fun s =>
            applySign F (signBool n s (maskXor s (maskFull n)))
              (F.mul (z s) (clRev n F z (maskXor s (maskFull n))))) =
            F.add (F.mul a b) (F.mul b a) := by
          have hdecomp : ∀ s,
              applySign F (signBool n s (maskXor s (maskFull n)))
                (F.mul (z s) (clRev n F z (maskXor s (maskFull n)))) =
              F.add (if maskEq n s (maskEmpty n) then F.mul a b else F.zero)
                    (if maskEq n s (maskFull n) then F.mul b a else F.zero) := by
            intro s
            by_cases h1 : s = maskEmpty n
            · subst h1
              rw [maskEq_self, maskEq_false_of_ne hne_ef]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ f_add_zero,
                  maskXor_empty_left, signBool_empty_left, applySign_false, clRev, revBool_full]
              simp [hm, applySign, a, b]
            · by_cases h2 : s = maskFull n
              · subst h2
                rw [maskEq_self, maskEq_false_of_ne hne_ef.symm]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ F.zero_add,
                    maskXor_self, signBool_empty_right, applySign_false, clRev, revBool_empty,
                    applySign_false]
              · rw [maskEq_false_of_ne h1, maskEq_false_of_ne h2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ F.zero_add,
                    hz_supp s h1 h2, f_zero_mul, applySign_zero]
          rw [sumMask_congr F n hdecomp, sumMask_add]
          rw [sumMask_single F n (maskEmpty n) _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl),
              sumMask_single F n (maskFull n) _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl)]
          rw [maskEq_self, maskEq_self]; simp only [↓reduceIte]
        rw [hsplit, F.mul_comm b a] at hf
        exact f_add_self_eq_zero F hf
      · -- Case n % 4 = 2: conjAct z (e_0) must be a vector (weight 1),
        -- so its coefficient at maskXor (maskSingle 0) (maskFull n) (weight n - 1 ≥ 2) is 0!
        let i0 : Fin n := ⟨0, hn1⟩
        rcases isSpin_conj_vec F n hz.1 (stdVec n F i0) with ⟨v', hv'⟩
        rw [clVec_stdVec] at hv'
        let u := maskXor (maskSingle i0) (maskFull n)
        have hwt_u : maskWeight n u ≠ 1 := by
          have hw := maskWeight_xor_single n (maskFull n) i0
          rw [maskXor_comm, maskWeight_full] at hw
          simp only [maskFull, ite_true] at hw
          change maskWeight n (maskXor (maskSingle i0) (maskFull n)) ≠ 1
          rw [hw]; omega
        have hcoeff0 : conjAct n F z (clBasis n F (maskSingle i0)) u = F.zero := by
          rw [hv', clVec_of_weight_ne_one F n v' u hwt_u]
        -- Compute conjAct z (e_0) u = z * e_0 * clRev z at u!
        -- First compute (z * e_0) at any mask t:
        have hze0 : ∀ t, clMul n F z (clBasis n F (maskSingle i0)) t =
            F.add (if maskEq n t (maskSingle i0) then a else F.zero)
                  (if maskEq n t u then applySign F (signBool n (maskFull n) (maskSingle i0)) b else F.zero) := by
          intro t
          rw [clMul_basis_right]
          by_cases h1 : maskXor t (maskSingle i0) = maskEmpty n
          · have ht : t = maskSingle i0 := by
              rw [← maskXor_empty_right t, ← maskXor_self (maskSingle i0), ← maskXor_assoc,
                  h1, maskXor_empty_left]
            have hne_tu : maskSingle i0 ≠ u := by
              intro heq; apply hne_ef
              have := congrArg (maskXor (maskSingle i0)) heq
              simp only [u, maskXor_self, maskXor_cancel_left] at this; exact this
            rw [ht, maskEq_self, maskEq_false_of_ne hne_tu]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ f_add_zero,
                maskXor_self, signBool_empty_left, applySign_false]
          · by_cases h2 : maskXor t (maskSingle i0) = maskFull n
            · have ht : t = u := by
                simp only [u]
                rw [← h2, maskXor_comm t (maskSingle i0), maskXor_cancel_left]
              have hne_tu : u ≠ maskSingle i0 := by
                intro heq; apply hne_ef
                have := congrArg (maskXor (maskSingle i0)) heq
                simp only [u, maskXor_self, maskXor_cancel_left] at this; exact this.symm
              rw [ht, maskEq_self, maskEq_false_of_ne hne_tu]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ F.zero_add]
              rw [← ht, h2]
            · have ht1 : t ≠ maskSingle i0 := fun heq => h1 (by rw [heq, maskXor_self])
              have ht2 : t ≠ u := fun heq => h2 (by
                rw [heq]; simp only [u, maskXor_comm (maskSingle i0), maskXor_cancel_right])
              rw [maskEq_false_of_ne ht1, maskEq_false_of_ne ht2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [ F.zero_add,
                  hz_supp _ h1 h2, applySign_zero]
        -- Now evaluate (z * e_0) * clRev z at u
        change sumMask F n (fun s =>
          applySign F (signBool n s (maskXor s u))
            (F.mul (clMul n F z (clBasis n F (maskSingle i0)) s)
                   (clRev n F z (maskXor s u)))) = F.zero at hcoeff0
        have hdecomp : ∀ s,
            applySign F (signBool n s (maskXor s u))
              (F.mul (clMul n F z (clBasis n F (maskSingle i0)) s)
                     (clRev n F z (maskXor s u))) =
            F.add (if maskEq n s (maskSingle i0) then
                     F.neg (applySign F (signBool n (maskSingle i0) (maskFull n)) (F.mul a b))
                   else F.zero)
                  (if maskEq n s u then
                     applySign F (signBool n (maskFull n) (maskSingle i0)) (F.mul b a)
                   else F.zero) := by
          intro s
          rw [hze0 s]
          by_cases h1 : s = maskSingle i0
          · subst h1
            have hne_tu : maskSingle i0 ≠ u := by
              intro heq; apply hne_ef
              have := congrArg (maskXor (maskSingle i0)) heq
              simp only [u, maskXor_self, maskXor_cancel_left] at this; exact this
            rw [maskEq_self, maskEq_false_of_ne hne_tu]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ f_add_zero, f_add_zero]
            have hsu : maskXor (maskSingle i0) u = maskFull n := by
              simp only [u, maskXor_cancel_left]
            rw [hsu, clRev, revBool_full]
            have hd : decide (n % 4 = 2 ∨ n % 4 = 3) = true := by simp [hm]
            rw [hd, applySign_true, f_mul_neg, applySign_neg]
          · by_cases h2 : s = u
            · subst h2
              have hne_tu : u ≠ maskSingle i0 := by
                intro heq; apply hne_ef
                have := congrArg (maskXor (maskSingle i0)) heq
                simp only [u, maskXor_self, maskXor_cancel_left] at this; exact this.symm
              rw [maskEq_self, maskEq_false_of_ne hne_tu]; simp only [↓reduceIte, Bool.false_eq_true]; rw [ F.zero_add, F.zero_add,
                  maskXor_self, signBool_empty_right, applySign_false, clRev, revBool_empty,
                  applySign_false, applySign_mul_left]
            · rw [maskEq_false_of_ne h1, maskEq_false_of_ne h2]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [F.zero_add, f_zero_mul, applySign_zero]
        rw [sumMask_congr F n hdecomp, sumMask_add] at hcoeff0
        rw [sumMask_single F n (maskSingle i0) _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl),
            sumMask_single F n u _ (fun s hs => by rw [maskEq_false_of_ne hs]; rfl)] at hcoeff0
        rw [maskEq_self, maskEq_self] at hcoeff0; simp only [↓reduceIte] at hcoeff0
        -- Note signBool full e_0 = !(signBool e_0 full) because n is even!
        have hcomm_e0 := signBool_full_comm n (maskSingle i0)
        rw [maskParity_single] at hcomm_e0
        simp only [heven, decide_true, Bool.and_true] at hcomm_e0
        rw [F.mul_comm b a] at hcoeff0
        cases h1 : signBool n (maskFull n) (maskSingle i0) <;>
          cases h2 : signBool n (maskSingle i0) (maskFull n) <;>
          simp_all [applySign, f_neg_neg]
        · exact f_add_self_eq_zero F hcoeff0
        · rw [← f_neg_add_distrib] at hcoeff0
          have h0 := congrArg F.neg hcoeff0
          rw [f_neg_neg, f_neg_zero] at h0
          exact f_add_self_eq_zero F h0
    -- Now from a * b = 0 and a^2 + b^2 = 1, deduce the 4 cases!
    rcases f_mul_eq_zero F hab with ha0 | hb0
    · rw [ha0, f_zero_mul, F.zero_add] at hnorm_empty
      rcases f_sq_eq_one F hnorm_empty with hb1 | hb1
      · right; right; left
        funext s; rw [hz_eq]; simp only [clAdd, ha0, hb1, ite_self, F.zero_add, clVol, clBasis]
      · right; right; right
        funext s; rw [hz_eq]; simp only [clAdd, ha0, hb1, ite_self, F.zero_add, clNeg, clVol, clBasis]
        cases maskEq n s (maskFull n) <;> simp [f_neg_zero]
    · rw [hb0, f_zero_mul, f_add_zero] at hnorm_empty
      rcases f_sq_eq_one F hnorm_empty with ha1 | ha1
      · left
        funext s; rw [hz_eq]; simp only [clAdd, ha1, hb0, ite_self, f_add_zero, clOne, clBasis]
      · right; left
        funext s; rw [hz_eq]; simp only [clAdd, ha1, hb0, ite_self, f_add_zero, clNeg, clOne, clBasis]
        cases maskEq n s (maskEmpty n) <;> simp [f_neg_zero]
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_inCenter F n
    · exact neg_one_inCenter F hn1
    · exact vol_inCenter F heven
    · exact neg_vol_inCenter F hn1 heven

/-! ### Part 7: Representation Witnesses & Spin(4) Self-Dual Subspace -/

private theorem clOne_ne_neg_one (n : Nat) : clOne n F ≠ clNeg n F (clOne n F) := by
  intro h
  have h0 := congrFun h (maskEmpty n)
  simp only [clOne, clNeg, clBasis_self] at h0
  exact f_one_ne_neg_one F h0

private theorem clOne_ne_vol {n : Nat} (hn : 1 ≤ n) : clOne n F ≠ clVol n F := by
  intro h
  have h0 := congrFun h (maskEmpty n)
  simp only [clOne, clVol, clBasis_self, clBasis_ne F n (maskEmpty_ne_maskFull hn)] at h0
  exact F.one_ne_zero h0

private theorem clOne_ne_neg_vol {n : Nat} (hn : 1 ≤ n) : clOne n F ≠ clNeg n F (clVol n F) := by
  intro h
  have h0 := congrFun h (maskEmpty n)
  simp only [clOne, clNeg, clVol, clBasis_self, clBasis_ne F n (maskEmpty_ne_maskFull hn),
    f_neg_zero] at h0
  exact F.one_ne_zero h0

private theorem clNeg_one_ne_vol {n : Nat} (hn : 1 ≤ n) :
    clNeg n F (clOne n F) ≠ clVol n F := by
  intro h
  have h0 := congrFun h (maskFull n)
  simp only [clOne, clNeg, clVol, clBasis_self, clBasis_ne F n (maskEmpty_ne_maskFull hn).symm,
    f_neg_zero] at h0
  exact F.one_ne_zero h0.symm

private theorem clNeg_one_ne_neg_vol {n : Nat} (hn : 1 ≤ n) :
    clNeg n F (clOne n F) ≠ clNeg n F (clVol n F) := by
  intro h
  apply clOne_ne_vol F hn
  have := congrArg (clNeg n F) h
  rw [clNeg_neg, clNeg_neg] at this
  exact this

private theorem clVol_ne_neg_vol (n : Nat) : clVol n F ≠ clNeg n F (clVol n F) := by
  intro h
  have h0 := congrFun h (maskFull n)
  simp only [clVol, clNeg, clBasis_self] at h0
  exact f_one_ne_neg_one F h0

private theorem center_acts_trivially_even {n : Nat} (hn3 : 3 ≤ n) {z : Cl n F}
    (hz : InCenter n F z) {x : Cl n F} (hx : IsEven n F x) : conjAct n F z x = x := by
  -- Show z commutes with x, then conjAct z x = z * x * tilde(z) = x * (z * tilde(z)) = x
  have hcomm : clMul n F z x = clMul n F x z := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · rcases (center_classify_even F hn3 hev z).mp hz with rfl | rfl | rfl | rfl
      · rw [clOne_mul, clMul_one]
      · rw [clMul_neg_left, clMul_neg_right, clOne_mul, clMul_one]
      · exact clVol_comm_even F hev hx
      · rw [clMul_neg_left, clMul_neg_right, clVol_comm_even F hev hx]
    · rcases (center_classify_odd F hn3 hodd z).mp hz with rfl | rfl
      · rw [clOne_mul, clMul_one]
      · rw [clMul_neg_left, clMul_neg_right, clOne_mul, clMul_one]
  simp only [conjAct]
  rw [hcomm, clMul_assoc, isSpin_mul_rev F n hz.1, clMul_one]

private theorem vec_center_trivial_iff {n : Nat} (hn3 : 3 ≤ n) :
    (∀ z, InCenter n F z → ∀ v, conjAct n F z (clVec n F v) = clVec n F v) ↔ n % 2 = 1 := by
  constructor
  · intro htriv
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with hev | hodd
    · exfalso
      let i0 : Fin n := ⟨0, by omega⟩
      have hact := htriv (clVol n F) (vol_inCenter F hev) (stdVec n F i0)
      simp only [conjAct] at hact
      rw [clVol_anticomm_vec F hev, clMul_neg_left, clMul_assoc,
          isSpin_mul_rev F n (isSpin_vol F hev), clMul_one, clVec_stdVec] at hact
      have h0 := congrFun hact (maskSingle i0)
      simp only [clNeg, clBasis_self] at h0
      exact f_one_ne_neg_one F h0.symm
    · exact hodd
  · intro hodd z hz v
    rcases (center_classify_odd F hn3 hodd z).mp hz with rfl | rfl
    · simp only [conjAct, clOne_mul, clRev_one, clMul_one]
    · simp only [conjAct, clRev_neg, clRev_one, clMul_neg_left, clMul_neg_right,
        clOne_mul, clMul_one, clNeg_neg]

private theorem vec_spin_nontrivial {n : Nat} (hn3 : 3 ≤ n) :
    ∃ g, IsSpin n F g ∧ ∃ v, conjAct n F g (clVec n F v) ≠ clVec n F v := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
  refine ⟨clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i1)),
          isSpin_gen_pair F n i0 i1, stdVec n F i0, ?_⟩
  simp only [conjAct]
  rw [clRev_mul, ← clVec_stdVec F n i0, ← clVec_stdVec F n i1, clRev_clVec, clRev_clVec]
  -- (e0 * e1) * e0 * (e1 * e0) = e0 * (e1 * e0) * (e1 * e0)
  -- Easier: use clVec_refl_vec twice!
  -- Wait: e0 * e1 * e0 * e1 * e0 = -(e0^2) * (e1^2) * e0 = -(-1)*(-1)*e0 = -e0!
  rw [clVec_stdVec, clVec_stdVec]
  -- Compute directly using clMul_basis_basis!
  have hcalc : clMul n F (clMul n F (clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i1)))
        (clBasis n F (maskSingle i0)))
      (clMul n F (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i0))) =
      clNeg n F (clBasis n F (maskSingle i0)) := by
    have h01 : clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i1)) =
        clNeg n F (clMul n F (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i0))) := by
      rw [clMul_basis_basis, clMul_basis_basis, maskXor_comm]
      funext s
      simp only [clNeg]
      have hc := signBool_single_ne_comm hne01
      cases h1 : signBool n (maskSingle i0) (maskSingle i1) <;>
        cases h2 : signBool n (maskSingle i1) (maskSingle i0) <;>
        simp_all [applySign, f_neg_neg]
    have he0sq : clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i0)) =
        clNeg n F (clOne n F) := by
      rw [← clVec_stdVec, clVec_mul_self F n _ (stdVec_isUnit F n i0)]
    have he1sq : clMul n F (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i1)) =
        clNeg n F (clOne n F) := by
      rw [← clVec_stdVec, clVec_mul_self F n _ (stdVec_isUnit F n i1)]
    rw [h01, clMul_neg_left, clMul_neg_left,
        clMul_assoc F n (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i0)),
        he0sq, clMul_neg_right, clMul_one, clMul_neg_left, clNeg_neg,
        ← clMul_assoc F n (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i1)),
        he1sq, clMul_neg_left, clOne_mul]
  rw [hcalc]
  intro heq
  have h0 := congrFun heq (maskSingle i0)
  simp only [clNeg, clBasis_self] at h0
  exact f_one_ne_neg_one F h0.symm

private theorem clBasis_pair_isBivec {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    IsBivec n F (clBasis n F (maskXor (maskSingle i) (maskSingle j))) := by
  intro s hs
  apply clBasis_ne F n
  intro heq; subst heq; apply hs
  rw [maskWeight_xor_single, maskWeight_single]
  have h0 : maskSingle i j = false := by
    simp only [maskSingle, decide_eq_false_iff_not]; exact hij.symm
  rw [h0]; rfl

private theorem bivec_spin_nontrivial {n : Nat} (hn3 : 3 ≤ n) :
    ∃ g, IsSpin n F g ∧ ∃ x, IsBivec n F x ∧ conjAct n F g x ≠ x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
  have h02 : i0 ≠ i2 := by intro h; simp [i0, i2] at h
  have h12 : i1 ≠ i2 := by intro h; simp [i1, i2] at h
  let g := clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i1))
  let x := clBasis n F (maskXor (maskSingle i0) (maskSingle i2))
  refine ⟨g, isSpin_gen_pair F n i0 i1, x, clBasis_pair_isBivec F h02, ?_⟩
  -- Compute conjAct g x = (e0 e1) (e0 e2) (e1 e0) = - (e0 e2) (up to sign of x)!
  -- First express x = ± (e0 * e2)
  have hx_mul : clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i2)) =
      fun u => applySign F (signBool n (maskSingle i0) (maskSingle i2)) (x u) :=
    clMul_basis_basis F n (maskSingle i0) (maskSingle i2)
  -- Helper: e_a * e_b = -(e_b * e_a) for a ≠ b, and e_a^2 = -1
  have hanti : ∀ (a b : Fin n), a ≠ b →
      clMul n F (clBasis n F (maskSingle a)) (clBasis n F (maskSingle b)) =
      clNeg n F (clMul n F (clBasis n F (maskSingle b)) (clBasis n F (maskSingle a))) := by
    intro a b hab
    rw [clMul_basis_basis, clMul_basis_basis, maskXor_comm]
    funext s; simp only [clNeg]
    have hc := signBool_single_ne_comm hab
    cases h1 : signBool n (maskSingle a) (maskSingle b) <;>
      cases h2 : signBool n (maskSingle b) (maskSingle a) <;>
      simp_all [applySign, f_neg_neg]
  have hsq : ∀ (a : Fin n),
      clMul n F (clBasis n F (maskSingle a)) (clBasis n F (maskSingle a)) =
      clNeg n F (clOne n F) := by
    intro a; rw [← clVec_stdVec, clVec_mul_self F n _ (stdVec_isUnit F n a)]
  -- Compute conjAct g (e0 * e2) = -(e0 * e2)
  have hconj_e02 :
      conjAct n F g (clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i2))) =
      clNeg n F (clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i2))) := by
    simp only [conjAct, g]
    rw [clRev_mul, ← clVec_stdVec F n i0, ← clVec_stdVec F n i1, clRev_clVec, clRev_clVec,
        clVec_stdVec, clVec_stdVec]
    -- (e0*e1)*(e0*e2)*(e1*e0) = (-(e1*e0)*e0*e2)*(e1*e0) = (e1*e2)*(e1*e0)
    -- = (-(e2*e1)*e1)*e0 = e2*e0 = -(e0*e2)
    rw [hanti i0 i1 h01, clMul_neg_left, clMul_neg_left,
        ← clMul_assoc F n (clMul n F (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i0))),
        clMul_assoc F n (clBasis n F (maskSingle i1)) (clBasis n F (maskSingle i0)),
        hsq i0, clMul_neg_right, clMul_one, clMul_neg_left, clMul_neg_left, clNeg_neg]
    rw [hanti i1 i2 h12, clMul_neg_left,
        ← clMul_assoc F n (clMul n F (clBasis n F (maskSingle i2)) (clBasis n F (maskSingle i1))),
        clMul_assoc F n (clBasis n F (maskSingle i2)) (clBasis n F (maskSingle i1)),
        hsq i1, clMul_neg_right, clMul_one, clMul_neg_left, clNeg_neg]
    exact hanti i2 i0 h02.symm
  -- Transfer from e0 * e2 to x = ±(e0 * e2)
  have hconj_x : conjAct n F g x = clNeg n F x := by
    cases hb : signBool n (maskSingle i0) (maskSingle i2)
    · have hxeq : clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i2)) = x := by
        rw [hx_mul, hb]; rfl
      rw [← hxeq]; exact hconj_e02
    · have hxeq : clMul n F (clBasis n F (maskSingle i0)) (clBasis n F (maskSingle i2)) =
          clNeg n F x := by
        rw [hx_mul, hb]; rfl
      rw [hxeq] at hconj_e02
      simp only [conjAct] at hconj_e02 ⊢
      rw [clMul_neg_right, clMul_neg_left, clNeg_neg] at hconj_e02
      have := congrArg (clNeg n F) hconj_e02
      rw [clNeg_neg] at this
      exact this
  rw [hconj_x]
  intro heq
  have h0 := congrFun heq (maskXor (maskSingle i0) (maskSingle i2))
  simp only [x, clNeg, clBasis_self] at h0
  exact f_one_ne_neg_one F h0.symm

private theorem spin4_selfdual_witness :
    ∃ g, IsSpin 4 F g ∧ ∃ x, IsBivec 4 F x ∧ clMul 4 F (clVol 4 F) x = x ∧
      conjAct 4 F g x ≠ x := by
  let i0 : Fin 4 := ⟨0, by decide⟩
  let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩
  let i3 : Fin 4 := ⟨3, by decide⟩
  have h01 : i0 ≠ i1 := by decide
  have h23 : i2 ≠ i3 := by decide
  have h02 : i0 ≠ i2 := by decide
  have h12 : i1 ≠ i2 := by decide
  have h03 : i0 ≠ i3 := by decide
  have h20 : i2 ≠ i0 := by decide
  let m01 := maskXor (maskSingle i0) (maskSingle i1)
  let m23 := maskXor (maskSingle i2) (maskSingle i3)
  let x := clAdd 4 F (clBasis 4 F m01) (clNeg 4 F (clBasis 4 F m23))
  let g := clMul 4 F (clBasis 4 F (maskSingle i0)) (clBasis 4 F (maskSingle i2))
  refine ⟨g, isSpin_gen_pair F 4 i0 i2, x, ?_, ?_, ?_⟩
  · -- IsBivec 4 F x
    intro s hs
    simp only [x, clAdd, clNeg]
    rw [clBasis_pair_isBivec F h01 s hs, clBasis_pair_isBivec F h23 s hs, f_neg_zero, F.zero_add]
  · -- clVol 4 F * x = x
    have hm_xor : maskXor (maskFull 4) m01 = m23 := by
      funext ⟨k, hk⟩; match k with | 0 | 1 | 2 | 3 => rfl
    have hm_xor2 : maskXor (maskFull 4) m23 = m01 := by
      funext ⟨k, hk⟩; match k with | 0 | 1 | 2 | 3 => rfl
    have hs1 : signBool 4 (maskFull 4) m01 = true := by decide
    have hs2 : signBool 4 (maskFull 4) m23 = true := by decide
    simp only [x]
    rw [clMul_add_right, clMul_neg_right, clVol, clMul_basis_basis, clMul_basis_basis,
        hm_xor, hm_xor2, hs1, hs2]
    funext u
    simp only [clAdd, clNeg, applySign_true, f_neg_neg, F.add_comm]
  · -- conjAct 4 F g x ≠ x (in fact conjAct g x = -x)
    have hconj_m : ∀ (m : Mask 4),
        maskParity 4 m = false → m i0 ≠ m i2 →
        conjAct 4 F g (clBasis 4 F m) = clNeg 4 F (clBasis 4 F m) := by
      intro m hpar hm
      let p := maskXor (maskSingle i0) (maskSingle i2)
      have hg_eq : g = clBasis 4 F p := by
        have hb := clMul_basis_basis F 4 (maskSingle i0) (maskSingle i2)
        have hs02 : signBool 4 (maskSingle i0) (maskSingle i2) = false := by decide
        rw [hs02] at hb
        exact hb
      have hcomm_pm : clMul 4 F g (clBasis 4 F m) =
          clNeg 4 F (clMul 4 F (clBasis 4 F m) g) := by
        rw [hg_eq, clMul_basis_basis, clMul_basis_basis, maskXor_comm m p]
        funext u
        simp only [clNeg]
        have hpx : xor (signBool 4 p m) (signBool 4 m p) = true := by
          simp only [p, signBool_xor_left, signBool_xor_right]
          have hc0 := signBool_single_comm 4 i0 m
          have hc2 := signBool_single_comm 4 i2 m
          rw [hpar, Bool.false_xor] at hc0 hc2
          cases hm0 : m i0 <;> cases hm2 : m i2 <;>
            cases ha0 : signBool 4 (maskSingle i0) m <;> cases hb0 : signBool 4 m (maskSingle i0) <;>
            cases ha2 : signBool 4 (maskSingle i2) m <;> cases hb2 : signBool 4 m (maskSingle i2) <;>
            simp_all
        cases ha : signBool 4 p m <;> cases hb : signBool 4 m p <;> simp_all [applySign, f_neg_neg]
      simp only [conjAct]
      rw [hcomm_pm, clMul_neg_left, clMul_assoc, isSpin_mul_rev F 4 (isSpin_gen_pair F 4 i0 i2),
          clMul_one]
    have hconj_x : conjAct 4 F g x = clNeg 4 F x := by
      simp only [conjAct, x]
      rw [clMul_add_right, clMul_add_left, clMul_neg_right, clMul_neg_left]
      have h1 := hconj_m m01 (by decide) (by decide)
      have h2 := hconj_m m23 (by decide) (by decide)
      simp only [conjAct] at h1 h2
      rw [h1, h2, clNeg_add]
    rw [hconj_x]
    intro heq
    have h0 := congrFun heq m01
    have hne : m01 ≠ m23 := by intro h; have := congrFun h i0; exact Bool.noConfusion this
    simp only [x, clAdd, clNeg, clBasis_self, clBasis_ne F 4 hne, f_neg_zero, f_add_zero] at h0
    exact f_one_ne_neg_one F h0.symm

/-! ### Part 8: Non-Vacuousness Witness (Rat : BaseField) -/

private def ratBaseField : BaseField where
  carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Rat.inv
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv := Rat.mul_inv_cancel
  one_ne_zero := by decide
  two_ne_zero := by
    intro h
    have h1 : (1 : Rat) + 0 < 1 + 1 := Rat.add_lt_add_left.mpr (by decide)
    rw [Rat.add_zero, h] at h1
    exact absurd h1 (by decide)

end CliffordOps

end OMA.P_mo_348667

open OMA.S_mo_348667 in
theorem OMA.solution : type_of% @OMA.S_mo_348667.main := by
  refine ⟨fun F n hn3 => ?_, fun F => ?_, ⟨OMA.P_mo_348667.ratBaseField, rfl⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hodd
      exact ⟨OMA.P_mo_348667.center_classify_odd F hn3 hodd,
             OMA.P_mo_348667.clOne_ne_neg_one F n⟩
    · intro hev
      refine ⟨OMA.P_mo_348667.center_classify_even F hn3 hev,
              OMA.P_mo_348667.clOne_ne_neg_one F n,
              OMA.P_mo_348667.clOne_ne_vol F (by omega),
              OMA.P_mo_348667.clOne_ne_neg_vol F (by omega),
              OMA.P_mo_348667.clNeg_one_ne_vol F (by omega),
              OMA.P_mo_348667.clNeg_one_ne_neg_vol F (by omega),
              OMA.P_mo_348667.clVol_ne_neg_vol F n, ?_, ?_⟩
      · intro hm2
        rw [OMA.P_mo_348667.clVol_mul_vol]
        simp [hm2]
      · intro hm0
        rw [OMA.P_mo_348667.clVol_mul_vol]
        simp [hm0]
    · refine ⟨clNeg n F (clOne n F), OMA.P_mo_348667.neg_one_inCenter F (by omega),
              clOne n F, ?_⟩
      simp only [spinorAct, OMA.P_mo_348667.clMul_neg_left, OMA.P_mo_348667.clOne_mul]
      exact (OMA.P_mo_348667.clOne_ne_neg_one F n).symm
    · exact OMA.P_mo_348667.vec_center_trivial_iff F hn3
    · exact OMA.P_mo_348667.vec_spin_nontrivial F hn3
    · intro z hz x hx
      exact OMA.P_mo_348667.center_acts_trivially_even F hn3 hz hx
    · intro g hg x hx
      exact OMA.P_mo_348667.isSpin_conj_even F n hg hx
    · intro g hg x hx
      exact OMA.P_mo_348667.isSpin_conj_bivec F n hg hx
    · exact OMA.P_mo_348667.bivec_spin_nontrivial F hn3
  · refine ⟨?_, ?_, OMA.P_mo_348667.spin4_selfdual_witness F⟩
    · intro g hg x hx hsd
      refine ⟨OMA.P_mo_348667.isSpin_conj_bivec F 4 hg hx, ?_⟩
      simp only [conjAct]
      rw [← OMA.P_mo_348667.clMul_assoc, ← OMA.P_mo_348667.clMul_assoc,
          OMA.P_mo_348667.clVol_comm_even F rfl (OMA.P_mo_348667.isSpin_isEven F 4 hg),
          OMA.P_mo_348667.clMul_assoc, OMA.P_mo_348667.clMul_assoc,
          ← OMA.P_mo_348667.clMul_assoc F 4 (clVol 4 F) x, hsd,
          ← OMA.P_mo_348667.clMul_assoc]
    · intro z hz x hx _
      have hev : IsEven 4 F x := fun s hs => hx s (by
        intro h2; rw [OMA.P_mo_348667.maskWeight_parity, h2] at hs; exact Bool.noConfusion hs)
      exact OMA.P_mo_348667.center_acts_trivially_even F (by decide) hz hev
