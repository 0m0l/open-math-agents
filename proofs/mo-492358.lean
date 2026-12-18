import OMAStatements.S_mo_492358

namespace OMA.P_mo_492358

open OMA.S_mo_492358

/-!
## Section 1: Field, `qPow`, `qInt`, `finSum`, and Finite-Dimensional Linear Algebra Toolkit
-/

private local instance {k : Type} [Field k] : Std.Associative (α := k) (· + ·) := ⟨add_assoc⟩
private local instance {k : Type} [Field k] : Std.Commutative (α := k) (· + ·) := ⟨add_comm⟩
private local instance {k : Type} [Field k] : Std.Associative (α := k) (· * ·) := ⟨mul_assoc⟩
private local instance {k : Type} [Field k] : Std.Commutative (α := k) (· * ·) := ⟨mul_comm⟩

section FieldToolkit

variable {k : Type} [Field k]

private lemma add_left_comm' (a b c : k) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma neg_neg' (a : k) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

private lemma neg_add' (a b : k) : -(a + b) = -a + -b := by
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by
          have h : (a + b) + (-a + -b) = 0 := by
            calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
              _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
              _ = 0 := add_zero 0
          rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _


private lemma sub_add_sub' (a b c d : k) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add']
  ac_rfl
private lemma one_ne_zero' : (1 : k) ≠ 0 := by
  intro h10
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h10]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h10]
    _ = y := mul_one y

private lemma zero_ne_one' : (0 : k) ≠ 1 := fun h => one_ne_zero' h.symm

private lemma inv_mul_cancel₀' {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma mul_left_cancel₀' {a b c : k} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀' ha]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = (a⁻¹ * a) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [inv_mul_cancel₀' ha]
    _ = c := one_mul c

private lemma mul_eq_zero' {a b : k} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    apply mul_left_cancel₀' ha
    rw [h, mul_zero]

private lemma sub_eq_zero' {a b : k} (h : a - b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (-b + b) := by rw [neg_add_cancel]
    _ = (a + -b) + b := (add_assoc _ _ _).symm
    _ = (a - b) + b := by rw [sub_eq_add_neg]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma inv_ne_zero' {a : k} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  rw [h, mul_zero] at h1
  exact zero_ne_one' h1

private lemma inv_one' : (1 : k)⁻¹ = 1 := by
  apply mul_left_cancel₀' (one_ne_zero' (k := k))
  rw [mul_inv_cancel₀ (one_ne_zero' (k := k)), mul_one]

private lemma pow_ne_zero' {a : k} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => by rw [pow_zero]; exact one_ne_zero'
  | n + 1 => by
    rw [pow_succ]
    intro h
    rcases mul_eq_zero' h with h1 | h2
    · exact pow_ne_zero' ha n h1
    · exact ha h2

private lemma inv_pow' (a : k) : ∀ n : Nat, (a ^ n)⁻¹ = a⁻¹ ^ n
  | 0 => by rw [pow_zero, pow_zero, inv_one']
  | n + 1 => by
    by_cases ha : a = 0
    · subst ha; rw [pow_succ, pow_succ, mul_zero, inv_zero, mul_zero]
    · apply mul_left_cancel₀' (pow_ne_zero' ha (n + 1))
      rw [mul_inv_cancel₀ (pow_ne_zero' ha (n + 1))]
      rw [pow_succ, pow_succ]
      have ih := inv_pow' a n
      have h1 : a ^ n * a⁻¹ ^ n = 1 := by
        rw [← ih, mul_inv_cancel₀ (pow_ne_zero' ha n)]
      calc 1 = 1 * 1 := (mul_one 1).symm
        _ = (a ^ n * a⁻¹ ^ n) * (a * a⁻¹) := by rw [h1, mul_inv_cancel₀ ha]
        _ = a ^ n * a * (a⁻¹ ^ n * a⁻¹) := by ac_rfl

private lemma pow_mul_inv_pow {a : k} (ha : a ≠ 0) (n : Nat) : a ^ n * a⁻¹ ^ n = 1 := by
  rw [← inv_pow', mul_inv_cancel₀ (pow_ne_zero' ha n)]

private lemma inv_pow_mul_pow {a : k} (ha : a ≠ 0) (n : Nat) : a⁻¹ ^ n * a ^ n = 1 := by
  rw [mul_comm, pow_mul_inv_pow ha n]

private lemma pow_add' (a : k) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

private lemma qPow_zero (q : k) : qPow q 0 = 1 := by
  change q ^ 0 = 1
  exact pow_zero q

private lemma qPow_ofNat (q : k) (n : Nat) : qPow q (n : Int) = q ^ n := rfl

private lemma qPow_neg_ofNat {q : k} (n : Nat) : qPow q (-(n : Int)) = q⁻¹ ^ n := by
  cases n with
  | zero =>
    change qPow q 0 = q⁻¹ ^ 0
    rw [qPow_zero, pow_zero]
  | succ n => rfl

private lemma pow_sub_of_le {q : k} (hq : q ≠ 0) {m n : Nat} (h : n ≤ m) :
    q ^ m * q⁻¹ ^ n = q ^ (m - n) := by
  have hm : m = (m - n) + n := by omega
  calc q ^ m * q⁻¹ ^ n = q ^ ((m - n) + n) * q⁻¹ ^ n := by rw [← hm]
    _ = (q ^ (m - n) * q ^ n) * q⁻¹ ^ n := by rw [pow_add']
    _ = q ^ (m - n) * (q ^ n * q⁻¹ ^ n) := mul_assoc _ _ _
    _ = q ^ (m - n) * 1 := by rw [pow_mul_inv_pow hq n]
    _ = q ^ (m - n) := mul_one _

private lemma inv_pow_sub_of_le {q : k} (hq : q ≠ 0) {m n : Nat} (h : m ≤ n) :
    q ^ m * q⁻¹ ^ n = q⁻¹ ^ (n - m) := by
  have hn : n = (n - m) + m := by omega
  calc q ^ m * q⁻¹ ^ n = q ^ m * q⁻¹ ^ ((n - m) + m) := by rw [← hn]
    _ = q ^ m * (q⁻¹ ^ (n - m) * q⁻¹ ^ m) := by rw [pow_add']
    _ = q⁻¹ ^ (n - m) * (q ^ m * q⁻¹ ^ m) := by ac_rfl
    _ = q⁻¹ ^ (n - m) * 1 := by rw [pow_mul_inv_pow hq m]
    _ = q⁻¹ ^ (n - m) := mul_one _

private lemma qPow_add {q : k} (hq : q ≠ 0) (a b : Int) :
    qPow q (a + b) = qPow q a * qPow q b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact pow_add' q m n
    | negSucc n =>
      change qPow q ((m : Int) - ((n + 1 : Nat) : Int)) = q ^ m * q⁻¹ ^ (n + 1)
      by_cases h : n + 1 ≤ m
      · have heq : (m : Int) - ((n + 1 : Nat) : Int) = ((m - (n + 1) : Nat) : Int) := by omega
        rw [heq, qPow_ofNat, pow_sub_of_le hq h]
      · have hle : m ≤ n + 1 := by omega
        have heq : (m : Int) - ((n + 1 : Nat) : Int) = -(((n + 1 - m : Nat) : Int)) := by omega
        rw [heq, qPow_neg_ofNat, inv_pow_sub_of_le hq hle]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, mul_comm]
      change qPow q ((n : Int) - ((m + 1 : Nat) : Int)) = q ^ n * q⁻¹ ^ (m + 1)
      by_cases h : m + 1 ≤ n
      · have heq : (n : Int) - ((m + 1 : Nat) : Int) = ((n - (m + 1) : Nat) : Int) := by omega
        rw [heq, qPow_ofNat, pow_sub_of_le hq h]
      · have hle : n ≤ m + 1 := by omega
        have heq : (n : Int) - ((m + 1 : Nat) : Int) = -(((m + 1 - n : Nat) : Int)) := by omega
        rw [heq, qPow_neg_ofNat, inv_pow_sub_of_le hq hle]
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = -(((m + 1 + (n + 1) : Nat) : Int)) := by omega
      rw [heq, qPow_neg_ofNat]
      exact pow_add' q⁻¹ (m + 1) (n + 1)

private lemma q_sub_inv_ne_zero {q : k} (hq : IsGenericQ q) : q - q⁻¹ ≠ 0 := by
  intro h
  have h1 : q = q⁻¹ := sub_eq_zero' h
  have h2 : q ^ (2 * 1) = 1 := by
    calc q ^ (2 * 1) = q * q := by rw [show 2 * 1 = 2 from rfl, pow_succ, pow_one]
      _ = q * q⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hq.1
  exact hq.2 1 (Nat.le_refl 1) h2

private lemma qInt_zero (q : k) : qInt q 0 = 0 := by
  simp only [qInt, pow_zero, sub_self, zero_mul]

private lemma qInt_one {q : k} (hq : IsGenericQ q) : qInt q 1 = 1 := by
  simp only [qInt, pow_one]
  exact mul_inv_cancel₀ (q_sub_inv_ne_zero hq)

private lemma qInt_two {q : k} (hq : IsGenericQ q) : qInt q 2 = q + q⁻¹ := by
  unfold qInt
  have hne := q_sub_inv_ne_zero hq
  have hdiff : q ^ 2 - q⁻¹ ^ 2 = (q + q⁻¹) * (q - q⁻¹) := by
    rw [pow_succ, pow_one, pow_succ, pow_one, add_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg]
    calc q * q + -(q⁻¹ * q⁻¹)
        = q * q + (q⁻¹ * q + -(q * q⁻¹)) + -(q⁻¹ * q⁻¹) := by
            rw [mul_comm q⁻¹ q, add_neg_cancel, add_zero]
      _ = q * q + -(q * q⁻¹) + (q⁻¹ * q + -(q⁻¹ * q⁻¹)) := by ac_rfl
  rw [hdiff, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma qInt_ne_zero {q : k} (hq : IsGenericQ q) {n : Nat} (hn : 1 ≤ n) :
    qInt q n ≠ 0 := by
  unfold qInt
  intro h
  rcases mul_eq_zero' h with h1 | h2
  · have heq : q ^ n = q⁻¹ ^ n := sub_eq_zero' h1
    have hpow : q ^ (2 * n) = 1 := by
      have h2n : 2 * n = n + n := by omega
      calc q ^ (2 * n) = q ^ n * q ^ n := by rw [h2n, pow_add']
        _ = q ^ n * q⁻¹ ^ n := by rw [heq]
        _ = 1 := pow_mul_inv_pow hq.1 n
    exact hq.2 n hn hpow
  · exact inv_ne_zero' (q_sub_inv_ne_zero hq) h2

private lemma qInt_mul_sub {q : k} (hq : IsGenericQ q) (n : Nat) :
    (q - q⁻¹) * qInt q n = q ^ n - q⁻¹ ^ n := by
  unfold qInt
  rw [mul_comm (q - q⁻¹), mul_assoc, inv_mul_cancel₀' (q_sub_inv_ne_zero hq), mul_one]

private lemma qInt_comm_rel {q : k} (hq : IsGenericQ q) (d r : Nat) (hr : r ≤ d) :
    (q - q⁻¹) * (qInt q (r + 1) * qInt q (d - r) - qInt q r * qInt q (d - r + 1)) =
    qPow q ((d : Int) - 2 * (r : Int)) - qPow q (2 * (r : Int) - (d : Int)) := by
  have hne := q_sub_inv_ne_zero hq
  apply mul_left_cancel₀' hne
  have hL : (q - q⁻¹) * ((q - q⁻¹) *
      (qInt q (r + 1) * qInt q (d - r) - qInt q r * qInt q (d - r + 1))) =
      ((q - q⁻¹) * qInt q (r + 1)) * ((q - q⁻¹) * qInt q (d - r)) -
      ((q - q⁻¹) * qInt q r) * ((q - q⁻¹) * qInt q (d - r + 1)) := by
    rw [mul_sub, mul_sub]
    congr 1 <;> ac_rfl
  rw [hL, qInt_mul_sub hq, qInt_mul_sub hq, qInt_mul_sub hq, qInt_mul_sub hq]
  have h1 : ∀ a : Nat, q ^ a = qPow q (a : Int) := fun _ => rfl
  have h2 : ∀ a : Nat, q⁻¹ ^ a = qPow q (-(a : Int)) := fun a => (qPow_neg_ofNat a).symm
  rw [h1 (r + 1), h2 (r + 1), h1 (d - r), h2 (d - r),
      h1 r, h2 r, h1 (d - r + 1), h2 (d - r + 1)]
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
  simp only [← qPow_add hq.1]
  have e1 : ((r + 1 : Nat) : Int) + ((d - r : Nat) : Int) = (d : Int) + 1 := by omega
  have e2 : ((r + 1 : Nat) : Int) + -((d - r : Nat) : Int) = 2 * (r : Int) - (d : Int) + 1 := by omega
  have e3 : -((r + 1 : Nat) : Int) + ((d - r : Nat) : Int) = (d : Int) - 2 * (r : Int) - 1 := by omega
  have e4 : -((r + 1 : Nat) : Int) + -((d - r : Nat) : Int) = -((d : Int) + 1) := by omega
  have e5 : (r : Int) + ((d - r + 1 : Nat) : Int) = (d : Int) + 1 := by omega
  have e6 : (r : Int) + -((d - r + 1 : Nat) : Int) = 2 * (r : Int) - (d : Int) - 1 := by omega
  have e7 : -(r : Int) + ((d - r + 1 : Nat) : Int) = (d : Int) - 2 * (r : Int) + 1 := by omega
  have e8 : -(r : Int) + -((d - r + 1 : Nat) : Int) = -((d : Int) + 1) := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  have hR : (q - q⁻¹) * (qPow q ((d : Int) - 2 * (r : Int)) - qPow q (2 * (r : Int) - (d : Int))) =
      qPow q ((d : Int) - 2 * (r : Int) + 1) - qPow q (2 * (r : Int) - (d : Int) + 1) -
      (qPow q ((d : Int) - 2 * (r : Int) - 1) - qPow q (2 * (r : Int) - (d : Int) - 1)) := by
    have hq1 : q = qPow q 1 := (pow_one q).symm
    have hqm1 : q⁻¹ = qPow q (-1) := (pow_one q⁻¹).symm
    calc (q - q⁻¹) * (qPow q ((d : Int) - 2 * (r : Int)) - qPow q (2 * (r : Int) - (d : Int)))
        = (qPow q 1 - qPow q (-1)) *
            (qPow q ((d : Int) - 2 * (r : Int)) - qPow q (2 * (r : Int) - (d : Int))) := by
              rw [← hq1, ← hqm1]
      _ = (qPow q 1 * qPow q ((d : Int) - 2 * (r : Int)) -
           qPow q 1 * qPow q (2 * (r : Int) - (d : Int))) -
          (qPow q (-1) * qPow q ((d : Int) - 2 * (r : Int)) -
           qPow q (-1) * qPow q (2 * (r : Int) - (d : Int))) := by
              rw [sub_mul, mul_sub, mul_sub]
      _ = _ := by
              simp only [← qPow_add hq.1]
              have s1 : (1 : Int) + ((d : Int) - 2 * (r : Int)) = (d : Int) - 2 * (r : Int) + 1 := by omega
              have s2 : (1 : Int) + (2 * (r : Int) - (d : Int)) = 2 * (r : Int) - (d : Int) + 1 := by omega
              have s3 : (-1 : Int) + ((d : Int) - 2 * (r : Int)) = (d : Int) - 2 * (r : Int) - 1 := by omega
              have s4 : (-1 : Int) + (2 * (r : Int) - (d : Int)) = 2 * (r : Int) - (d : Int) - 1 := by omega
              rw [s1, s2, s3, s4]
  rw [hR]
  let A := qPow q ((d : Int) + 1)
  let B := qPow q (2 * (r : Int) - (d : Int) + 1)
  let C := qPow q ((d : Int) - 2 * (r : Int) - 1)
  let D := qPow q (-((d : Int) + 1))
  let E := qPow q (2 * (r : Int) - (d : Int) - 1)
  let F := qPow q ((d : Int) - 2 * (r : Int) + 1)
  change (A - B - (C - D)) - (A - E - (F - D)) = F - B - (C - E)
  simp only [sub_eq_add_neg, neg_add', neg_neg']
  calc A + -B + (-C + D) + (-A + E + (F + -D))
      = (A + -A) + (D + -D) + (F + -B + (-C + E)) := by ac_rfl
    _ = F + -B + (-C + E) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]

private lemma casimirVal_ne {q : k} (hq : IsGenericQ q) {m₁ m₂ : Nat} (hne : m₁ ≠ m₂) :
    casimirVal q m₁ ≠ casimirVal q m₂ := by
  intro heq
  unfold casimirVal at heq
  have h1 : (q ^ (m₁ + 1) - q ^ (m₂ + 1)) * (1 - q⁻¹ ^ (m₁ + m₂ + 2)) = 0 := by
    have hmul : q ^ (m₁ + 1) * q⁻¹ ^ (m₁ + m₂ + 2) = q⁻¹ ^ (m₂ + 1) := by
      have hle : m₁ + 1 ≤ m₁ + m₂ + 2 := by omega
      rw [inv_pow_sub_of_le hq.1 hle]
      congr 1; omega
    have hmul2 : q ^ (m₂ + 1) * q⁻¹ ^ (m₁ + m₂ + 2) = q⁻¹ ^ (m₁ + 1) := by
      have hle : m₂ + 1 ≤ m₁ + m₂ + 2 := by omega
      rw [inv_pow_sub_of_le hq.1 hle]
      congr 1; omega
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, hmul, hmul2]
    have hsub : (q ^ (m₁ + 1) + q⁻¹ ^ (m₁ + 1)) - (q ^ (m₂ + 1) + q⁻¹ ^ (m₂ + 1)) = 0 := by
      rw [heq, sub_self]
    rw [← hsub]
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    ac_rfl
  rcases mul_eq_zero' h1 with ha | hb
  · have hpow : q ^ (m₁ + 1) = q ^ (m₂ + 1) := sub_eq_zero' ha
    by_cases hlt : m₁ < m₂
    · have hd : 1 ≤ m₂ - m₁ := by omega
      have hqpow : q ^ (m₂ - m₁) = 1 := by
        apply mul_left_cancel₀' (pow_ne_zero' hq.1 (m₁ + 1))
        rw [← pow_add', mul_one]
        have he : m₁ + 1 + (m₂ - m₁) = m₂ + 1 := by omega
        rw [he, hpow]
      have h2d : q ^ (2 * (m₂ - m₁)) = 1 := by
        have e : 2 * (m₂ - m₁) = (m₂ - m₁) + (m₂ - m₁) := by omega
        rw [e, pow_add', hqpow, mul_one]
      exact hq.2 (m₂ - m₁) hd h2d
    · have hd : 1 ≤ m₁ - m₂ := by omega
      have hqpow : q ^ (m₁ - m₂) = 1 := by
        apply mul_left_cancel₀' (pow_ne_zero' hq.1 (m₂ + 1))
        rw [← pow_add', mul_one]
        have he : m₂ + 1 + (m₁ - m₂) = m₁ + 1 := by omega
        rw [he, hpow]
      have h2d : q ^ (2 * (m₁ - m₂)) = 1 := by
        have e : 2 * (m₁ - m₂) = (m₁ - m₂) + (m₁ - m₂) := by omega
        rw [e, pow_add', hqpow, mul_one]
      exact hq.2 (m₁ - m₂) hd h2d
  · have hinv : (1 : k) = q⁻¹ ^ (m₁ + m₂ + 2) := sub_eq_zero' hb
    have hpow : q ^ (m₁ + m₂ + 2) = 1 := by
      calc q ^ (m₁ + m₂ + 2) = q ^ (m₁ + m₂ + 2) * 1 := (mul_one _).symm
        _ = q ^ (m₁ + m₂ + 2) * q⁻¹ ^ (m₁ + m₂ + 2) := by rw [← hinv]
        _ = 1 := pow_mul_inv_pow hq.1 (m₁ + m₂ + 2)
    have h2 : q ^ (2 * (m₁ + m₂ + 2)) = 1 := by
      have e : 2 * (m₁ + m₂ + 2) = (m₁ + m₂ + 2) + (m₁ + m₂ + 2) := by omega
      rw [e, pow_add', hpow, mul_one]
    exact hq.2 (m₁ + m₂ + 2) (by omega) h2

end FieldToolkit

/-!
## Section 1b: Vector Space & Linear Algebra Toolkit
-/

section VecToolkit

variable {k : Type} [Field k]

private def vZero {dim : Nat} : Fin dim → k := fun _ => 0

private def vBasis {dim : Nat} (i : Fin dim) : Fin dim → k :=
  fun j => if j = i then 1 else 0

private def vFinSum {n dim : Nat} : (Fin n → (Fin dim → k)) → (Fin dim → k)
  | f => fun j => finSum (fun i : Fin n => f i j)

private lemma finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

private lemma finSum_congr {n : Nat} {f g : Fin n → k} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h 0]
    congr 1
    exact ih (fun i => h i.succ)

private lemma finSum_add {n : Nat} (f g : Fin n → k) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    ac_rfl

private lemma finSum_mul_left {n : Nat} (c : k) (f : Fin n → k) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, ih, mul_add]

private lemma finSum_mul_right {n : Nat} (f : Fin n → k) (c : k) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum, ih, add_mul]

private lemma finSum_ite_eq {n : Nat} (a : Fin n) (v : k) :
    finSum (fun i : Fin n => if a = i then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases h0 : a = 0
    · subst h0
      simp only [↓reduceIte]
      have hrest : finSum (fun i : Fin n => if (0 : Fin (n + 1)) = i.succ then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : (0 : Fin (n + 1)) ≠ i.succ := fun h => by
            have hv := congrArg Fin.val h
            simp only [Fin.val_zero, Fin.val_succ] at hv; omega
          simp only [hne, ↓reduceIte]
      rw [hrest, add_zero]
    · simp only [h0, ↓reduceIte, zero_add]
      have ha_pos : 0 < a.val := by
        cases h : a.val with
        | zero => exfalso; exact h0 (Fin.ext h)
        | succ _ => exact Nat.succ_pos _
      let a' : Fin n := ⟨a.val - 1, by omega⟩
      have ha' : a = a'.succ := by
        apply Fin.ext; simp only [a', Fin.val_succ]; omega
      rw [ha']
      rw [finSum_congr (g := fun i : Fin n => if a' = i then v else 0)]
      · exact ih a'
      · intro i
        by_cases hi : a' = i
        · subst hi; simp only [↓reduceIte]
        · have hne : a'.succ ≠ i.succ := fun h => hi (Fin.succ_inj.mp h)
          simp only [hi, hne, ↓reduceIte]

private lemma finSum_comm {m n : Nat} (f : Fin m → Fin n → k) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih, finSum_add]

private lemma lin_zero {m n : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f) :
    f vZero = vZero := by
  have h := hf.2 0 vZero
  have hz : vSmul (0 : k) (vZero (k := k) (dim := m)) = vZero :=
    funext (fun _ => zero_mul 0)
  rw [hz] at h
  rw [h]
  exact funext (fun _ => zero_mul _)

private lemma lin_sub {m n : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f)
    (u v : Fin m → k) : f (vSub u v) = vSub (f u) (f v) := by
  have h1 : vSub u v = vAdd u (vSmul (-1 : k) v) := by
    funext i; dsimp only [vSub, vAdd, vSmul]
    rw [sub_eq_add_neg, neg_mul, one_mul]
  rw [h1, hf.1, hf.2]
  funext i; dsimp only [vSub, vAdd, vSmul]
  rw [sub_eq_add_neg, neg_mul, one_mul]

private lemma lin_vFinSum {r m n : Nat} {f : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f)
    (g : Fin r → (Fin m → k)) :
    f (vFinSum g) = vFinSum (fun i => f (g i)) := by
  induction r with
  | zero =>
    have h0 : vFinSum (k := k) (n := 0) (dim := m) g = vZero := rfl
    have h1 : vFinSum (k := k) (n := 0) (dim := n) (fun i => f (g i)) = vZero := rfl
    rw [h0, h1, lin_zero hf]
  | succ r ih =>
    have hsplit : vFinSum g = vAdd (g 0) (vFinSum (fun i : Fin r => g i.succ)) := rfl
    rw [hsplit, hf.1, ih]
    rfl

private lemma vec_eq_sum_basis {dim : Nat} (v : Fin dim → k) :
    v = vFinSum (fun i : Fin dim => vSmul (v i) (vBasis i)) := by
  funext j
  dsimp only [vFinSum, vSmul, vBasis]
  rw [finSum_congr (g := fun i : Fin dim => if j = i then v j else 0)]
  · exact (finSum_ite_eq j (v j)).symm
  · intro i
    by_cases h : j = i
    · subst h; simp only [↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte, mul_zero]

private lemma lin_eq_of_basis {m n : Nat} {f g : (Fin m → k) → (Fin n → k)}
    (hf : IsKLinear f) (hg : IsKLinear g) (hb : ∀ i : Fin m, f (vBasis i) = g (vBasis i)) :
    ∀ v, f v = g v := by
  intro v
  calc f v = f (vFinSum (fun i : Fin m => vSmul (v i) (vBasis i))) := by
            rw [← vec_eq_sum_basis v]
    _ = vFinSum (fun i : Fin m => f (vSmul (v i) (vBasis i))) := lin_vFinSum hf _
    _ = vFinSum (fun i : Fin m => g (vSmul (v i) (vBasis i))) := by
            congr 1; funext i; rw [hf.2, hg.2, hb i]
    _ = g (vFinSum (fun i : Fin m => vSmul (v i) (vBasis i))) := (lin_vFinSum hg _).symm
    _ = g v := by rw [← vec_eq_sum_basis v]

private lemma fin_dep_of_gt :
    ∀ {dim m : Nat} (w : Fin m → (Fin dim → k)),
      dim < m →
      ∃ c : Fin m → k, (∃ i : Fin m, c i ≠ 0) ∧ vFinSum (fun i => vSmul (c i) (w i)) = vZero
  | 0, m, w, hlt => by
      refine ⟨vBasis ⟨0, hlt⟩, ⟨⟨0, hlt⟩, ?_⟩, ?_⟩
      · simp only [vBasis, ↓reduceIte]; exact one_ne_zero'
      · funext j; exact Fin.elim0 j
  | dim + 1, m, w, hlt => by
      by_cases hall : ∀ i : Fin m, w i 0 = 0
      · have hlt' : dim < m := by omega
        obtain ⟨c, hcne, hcsum⟩ := fin_dep_of_gt (fun i (j : Fin dim) => w i j.succ) hlt'
        refine ⟨c, hcne, ?_⟩
        funext j
        cases j using Fin.cases with
        | zero =>
          dsimp only [vFinSum, vSmul, vZero]
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero
          · intro i; rw [hall i, mul_zero]
        | succ j' =>
          exact congrFun hcsum j'
      · have hex : ∃ p : Fin m, w p 0 ≠ 0 :=
          Classical.byContradiction fun hno =>
            hall fun i => Classical.byContradiction fun hi => hno ⟨i, hi⟩
        obtain ⟨p, hp⟩ := hex
        -- Build m - 1 reduced vectors in Fin dim → k by skipping index p
        let m' : Nat := m - 1
        have hm : m = m' + 1 := by omega
        have hlt' : dim < m' := by omega
        let skip (i : Fin m') : Fin m :=
          if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hskip_ne : ∀ i : Fin m', skip i ≠ p := by
          intro i h
          dsimp only [skip] at h
          by_cases hi : i.val < p.val
          · simp only [hi, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · simp only [hi, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hskip_inj : ∀ i₁ i₂ : Fin m', skip i₁ = skip i₂ → i₁ = i₂ := by
          intro i₁ i₂ h
          dsimp only [skip] at h
          by_cases h1 : i₁.val < p.val <;> by_cases h2 : i₂.val < p.val <;>
            simp only [h1, h2, ↓reduceDIte] at h <;>
            (have hv := congrArg Fin.val h; dsimp only at hv; apply Fin.ext; omega)
        let u : Fin m' → (Fin dim → k) := fun i j =>
          w (skip i) j.succ - (w (skip i) 0 * (w p 0)⁻¹) * w p j.succ
        obtain ⟨d, ⟨i0, hi0⟩, hdsum⟩ := fin_dep_of_gt u hlt'
        -- Lift coefficients d : Fin m' → k to c : Fin m → k
        let c : Fin m → k := fun r =>
          if hr : r = p then
            - (finSum (fun i : Fin m' => d i * (w (skip i) 0 * (w p 0)⁻¹)))
          else if hltp : r.val < p.val then
            d ⟨r.val, by omega⟩
          else
            d ⟨r.val - 1, by omega⟩
        have hc_skip : ∀ i : Fin m', c (skip i) = d i := by
          intro i
          dsimp only [c]
          have hne := hskip_ne i
          simp only [hne, ↓reduceDIte]
          dsimp only [skip]
          by_cases hi : i.val < p.val
          · simp only [hi, ↓reduceDIte]
          · have hnot : ¬ (i.val + 1 < p.val) := by omega
            simp only [hi, hnot, ↓reduceDIte]
            exact congrArg d (Fin.ext (Nat.add_sub_cancel i.val 1))
        -- Prove ∑_{r : Fin m} f r = f p + ∑_{i : Fin m'} f (skip i)
        have hsum_split : ∀ f : Fin m → k,
            finSum f = f p + finSum (fun i : Fin m' => f (skip i)) := by
          intro f
          -- Show via replacing f r with ∑_s (if r = s then f s else 0)
          have h1 : finSum f = finSum (fun r : Fin m =>
              (if r = p then f p else 0) +
              finSum (fun i : Fin m' => if r = skip i then f (skip i) else 0)) := by
            apply finSum_congr; intro r
            by_cases hrp : r = p
            · rw [hrp]
              simp only [↓reduceIte]
              have hz : finSum (fun i : Fin m' => if p = skip i then f (skip i) else 0) = 0 := by
                rw [finSum_congr (g := fun _ => 0)]
                · exact finSum_zero
                · intro i
                  have hne : p ≠ skip i := fun h => hskip_ne i h.symm
                  simp only [hne, ↓reduceIte]
              rw [hz, add_zero]
            · simp only [hrp, ↓reduceIte, zero_add]
              -- r = skip idx for a unique idx : Fin m'
              let idx : Fin m' :=
                if h : r.val < p.val then ⟨r.val, by omega⟩ else ⟨r.val - 1, by omega⟩
              have hidx : skip idx = r := by
                dsimp only [skip, idx]
                by_cases h : r.val < p.val
                · simp only [h, ↓reduceDIte]
                · simp only [h, ↓reduceDIte]
                  have hnot : ¬ (r.val - 1 < p.val) := by
                    have hne_val : r.val ≠ p.val := fun hv => hrp (Fin.ext hv)
                    omega
                  simp only [hnot, ↓reduceDIte]
                  apply Fin.ext; dsimp only
                  have hne_val : r.val ≠ p.val := fun hv => hrp (Fin.ext hv)
                  omega
              rw [finSum_congr (g := fun i : Fin m' => if idx = i then f r else 0)]
              · exact (finSum_ite_eq idx (f r)).symm
              · intro i
                by_cases he : idx = i
                · subst he; rw [hidx]; simp only [↓reduceIte]
                · have hne : r ≠ skip i := fun h => he (hskip_inj idx i (by rw [hidx, h]))
                  simp only [he, hne, ↓reduceIte]
          rw [h1, finSum_add, finSum_comm]
          congr 1
          · rw [finSum_congr (g := fun r : Fin m => if p = r then f p else 0)]
            · exact finSum_ite_eq p (f p)
            · intro r; by_cases h : r = p
              · subst h; simp only [↓reduceIte]
              · have h' : p ≠ r := fun e => h e.symm
                simp only [h, h', ↓reduceIte]
          · apply finSum_congr; intro i
            rw [finSum_congr (g := fun r : Fin m => if skip i = r then f (skip i) else 0)]
            · exact finSum_ite_eq (skip i) (f (skip i))
            · intro r; by_cases h : r = skip i
              · subst h; simp only [↓reduceIte]
              · have h' : skip i ≠ r := fun e => h e.symm
                simp only [h, h', ↓reduceIte]
        refine ⟨c, ⟨skip i0, by rw [hc_skip i0]; exact hi0⟩, ?_⟩
        funext j
        dsimp only [vFinSum, vSmul, vZero]
        rw [hsum_split]
        have hcp : c p = - (finSum (fun i : Fin m' => d i * (w (skip i) 0 * (w p 0)⁻¹))) := by
          dsimp only [c]; simp only [↓reduceDIte]
        have htail_eq : finSum (fun i : Fin m' => c (skip i) * w (skip i) j) =
            finSum (fun i : Fin m' => d i * w (skip i) j) :=
          finSum_congr (fun i => by rw [hc_skip i])
        rw [hcp, htail_eq]
        cases j using Fin.cases with
        | zero =>
          rw [neg_mul, ← finSum_mul_right]
          have hsimp : finSum (fun i : Fin m' => d i * (w (skip i) 0 * (w p 0)⁻¹) * w p 0) =
              finSum (fun i : Fin m' => d i * w (skip i) 0) := by
            apply finSum_congr; intro i
            calc d i * (w (skip i) 0 * (w p 0)⁻¹) * w p 0
                = d i * (w (skip i) 0 * ((w p 0)⁻¹ * w p 0)) := by ac_rfl
              _ = d i * (w (skip i) 0 * 1) := by rw [inv_mul_cancel₀' hp]
              _ = d i * w (skip i) 0 := by rw [mul_one]
          rw [hsimp, neg_add_cancel]
        | succ j' =>
          have h0 : finSum (fun i : Fin m' => d i * u i j') = 0 := congrFun hdsum j'
          rw [← h0, neg_mul, ← finSum_mul_right]
          have hrew : finSum (fun i : Fin m' => d i * u i j') =
              finSum (fun i : Fin m' =>
                d i * w (skip i) j'.succ +
                -(d i * (w (skip i) 0 * (w p 0)⁻¹) * w p j'.succ)) := by
            apply finSum_congr; intro i
            dsimp only [u]
            rw [mul_sub, sub_eq_add_neg]
            congr 1; ac_rfl
          rw [hrew, finSum_add]
          have hneg : finSum (fun i : Fin m' => -(d i * (w (skip i) 0 * (w p 0)⁻¹) * w p j'.succ)) =
              - finSum (fun i : Fin m' => d i * (w (skip i) 0 * (w p 0)⁻¹) * w p j'.succ) := by
            have hneg1 : ∀ (x : k), -x = (-1 : k) * x := fun x => by rw [neg_mul, one_mul]
            rw [finSum_congr (g := fun i : Fin m' => (-1 : k) * (d i * (w (skip i) 0 * (w p 0)⁻¹) * w p j'.succ))
              (fun i => hneg1 _)]
            rw [finSum_mul_left, neg_mul, one_mul]
          rw [hneg, add_comm]

private lemma linIndep_span {dim : Nat} (w : Fin dim → (Fin dim → k))
    (hind : ∀ c : Fin dim → k, vFinSum (fun i => vSmul (c i) (w i)) = vZero → ∀ i, c i = 0) :
    ∀ v : Fin dim → k, ∃ c : Fin dim → k, v = vFinSum (fun i => vSmul (c i) (w i)) := by
  intro v
  let w' : Fin (dim + 1) → (Fin dim → k) := Fin.cases v w
  obtain ⟨c, ⟨i0, hi0⟩, hsum⟩ := fin_dep_of_gt w' (Nat.lt_succ_self dim)
  have hc0 : c 0 ≠ 0 := by
    intro h0
    have htail : vFinSum (fun i : Fin dim => vSmul (c i.succ) (w i)) = vZero := by
      funext j
      have hj := congrFun hsum j
      dsimp only [vFinSum, vSmul, vZero, finSum, w'] at hj ⊢
      simp only [Fin.cases_zero, Fin.cases_succ] at hj
      rw [h0, zero_mul, zero_add] at hj
      exact hj
    have hall := hind (fun i => c i.succ) htail
    cases i0 using Fin.cases with
    | zero => exact hi0 h0
    | succ i' => exact hi0 (hall i')
  refine ⟨fun i => -(c 0)⁻¹ * c i.succ, ?_⟩
  funext j
  have hj := congrFun hsum j
  dsimp only [vFinSum, vSmul, vZero, finSum, w'] at hj ⊢
  simp only [Fin.cases_zero, Fin.cases_succ] at hj
  have h1 : c 0 * v j = - finSum (fun i : Fin dim => c i.succ * w i j) := by
    calc c 0 * v j = c 0 * v j + 0 := (add_zero _).symm
      _ = c 0 * v j + (finSum (fun i : Fin dim => c i.succ * w i j) +
          -finSum (fun i : Fin dim => c i.succ * w i j)) := by rw [add_neg_cancel]
      _ = (c 0 * v j + finSum (fun i : Fin dim => c i.succ * w i j)) +
          -finSum (fun i : Fin dim => c i.succ * w i j) := (add_assoc _ _ _).symm
      _ = 0 + -finSum (fun i : Fin dim => c i.succ * w i j) := by rw [hj]
      _ = -finSum (fun i : Fin dim => c i.succ * w i j) := zero_add _
  calc v j = 1 * v j := (one_mul _).symm
    _ = ((c 0)⁻¹ * c 0) * v j := by rw [inv_mul_cancel₀' hc0]
    _ = (c 0)⁻¹ * (c 0 * v j) := mul_assoc _ _ _
    _ = (c 0)⁻¹ * (- finSum (fun i : Fin dim => c i.succ * w i j)) := by rw [h1]
    _ = (-(c 0)⁻¹) * finSum (fun i : Fin dim => c i.succ * w i j) := by
          rw [mul_neg, neg_mul]
    _ = finSum (fun i : Fin dim => -(c 0)⁻¹ * (c i.succ * w i j)) := (finSum_mul_left _ _).symm
    _ = finSum (fun i : Fin dim => -(c 0)⁻¹ * c i.succ * w i j) := by
          apply finSum_congr; intro i; rw [mul_assoc]

end VecToolkit

/-!
## Section 2: Part 1 — Irreducible Modules `L(d)`, Tensor Products `M ⊗ N`, and Schur's Lemma
-/

section Part1

variable {k : Type} [Field k]

private lemma irrepE_lin (q : k) (d : Nat) : IsKLinear (irrepE q d) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext r
    dsimp only [irrepE, vAdd]
    by_cases h : r.val + 1 < d + 1
    · simp only [h, ↓reduceDIte, mul_add]
    · simp only [h, ↓reduceDIte, add_zero]
  · funext r
    dsimp only [irrepE, vSmul]
    by_cases h : r.val + 1 < d + 1
    · simp only [h, ↓reduceDIte]; ac_rfl
    · simp only [h, ↓reduceDIte, mul_zero]

private lemma irrepF_lin (d : Nat) : IsKLinear (irrepF (k := k) d) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext r
    dsimp only [irrepF, vAdd]
    by_cases h : 0 < r.val
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, add_zero]
  · funext r
    dsimp only [irrepF, vSmul]
    by_cases h : 0 < r.val
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, mul_zero]

private lemma irrepK_lin (q : k) (d : Nat) : IsKLinear (irrepK q d) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext r; dsimp only [irrepK, vAdd]; exact mul_add _ _ _
  · funext r; dsimp only [irrepK, vSmul]; ac_rfl

private lemma irrepKinv_lin (q : k) (d : Nat) : IsKLinear (irrepKinv q d) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext r; dsimp only [irrepKinv, vAdd]; exact mul_add _ _ _
  · funext r; dsimp only [irrepKinv, vSmul]; ac_rfl

private def mkIrrepMod {q : k} (hq : IsGenericQ q) (d : Nat) : UqMod k q (d + 1) :=
  { opE := irrepE q d
    opF := irrepF d
    opK := irrepK q d
    opKinv := irrepKinv q d
    linE := irrepE_lin q d
    linF := irrepF_lin d
    linK := irrepK_lin q d
    linKinv := irrepKinv_lin q d
    rel_KKinv := fun v => by
      funext r
      dsimp only [irrepK, irrepKinv]
      rw [← mul_assoc, ← qPow_add hq.1]
      have hz : ((d : Int) - 2 * (r.val : Int)) + (2 * (r.val : Int) - (d : Int)) = 0 := by omega
      rw [hz, qPow_zero, one_mul]
    rel_KinvK := fun v => by
      funext r
      dsimp only [irrepK, irrepKinv]
      rw [← mul_assoc, ← qPow_add hq.1]
      have hz : (2 * (r.val : Int) - (d : Int)) + ((d : Int) - 2 * (r.val : Int)) = 0 := by omega
      rw [hz, qPow_zero, one_mul]
    rel_KE := fun v => by
      funext r
      dsimp only [irrepK, irrepE, irrepKinv, vSmul]
      by_cases h : r.val + 1 < d + 1
      · simp only [h, ↓reduceDIte]
        have hpow : qPow q ((d : Int) - 2 * (r.val : Int)) *
            qPow q (2 * ((r.val + 1 : Nat) : Int) - (d : Int)) = q ^ 2 := by
          rw [← qPow_add hq.1]
          have he : ((d : Int) - 2 * (r.val : Int)) + (2 * ((r.val + 1 : Nat) : Int) - (d : Int)) = (2 : Nat) := by omega
          rw [he, qPow_ofNat]
        calc qPow q ((d : Int) - 2 * (r.val : Int)) *
              (qInt q (r.val + 1) * qInt q (d - r.val) *
                (qPow q (2 * ((r.val + 1 : Nat) : Int) - (d : Int)) * v ⟨r.val + 1, h⟩))
            = (qPow q ((d : Int) - 2 * (r.val : Int)) *
                qPow q (2 * ((r.val + 1 : Nat) : Int) - (d : Int))) *
              (qInt q (r.val + 1) * qInt q (d - r.val) * v ⟨r.val + 1, h⟩) := by ac_rfl
          _ = q ^ 2 * (qInt q (r.val + 1) * qInt q (d - r.val) * v ⟨r.val + 1, h⟩) := by rw [hpow]
      · simp only [h, ↓reduceDIte, mul_zero]
    rel_KF := fun v => by
      funext r
      dsimp only [irrepK, irrepF, irrepKinv, vSmul]
      by_cases h : 0 < r.val
      · simp only [h, ↓reduceDIte]
        have hpow : qPow q ((d : Int) - 2 * (r.val : Int)) *
            qPow q (2 * ((r.val - 1 : Nat) : Int) - (d : Int)) = q⁻¹ ^ 2 := by
          rw [← qPow_add hq.1]
          have he : ((d : Int) - 2 * (r.val : Int)) + (2 * ((r.val - 1 : Nat) : Int) - (d : Int)) = -((2 : Nat) : Int) := by omega
          rw [he, qPow_neg_ofNat]
        rw [← mul_assoc, hpow]
      · simp only [h, ↓reduceDIte, mul_zero]
    rel_EF := fun v => by
      funext r
      dsimp only [vSmul, vSub, irrepE, irrepF, irrepK, irrepKinv]
      have hEF : (if h : r.val + 1 < d + 1 then
            qInt q (r.val + 1) * qInt q (d - r.val) *
              (if h0 : 0 < r.val + 1 then v ⟨r.val + 1 - 1, by omega⟩ else 0)
          else 0) = qInt q (r.val + 1) * qInt q (d - r.val) * v r := by
        by_cases h : r.val + 1 < d + 1
        · simp only [h, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
        · have hrd : r.val = d := by omega
          rw [dif_neg h, hrd, Nat.sub_self, qInt_zero, mul_zero, zero_mul]
      have hFE : (if h : 0 < r.val then
            if h1 : r.val - 1 + 1 < d + 1 then
              qInt q (r.val - 1 + 1) * qInt q (d - (r.val - 1)) * v ⟨r.val - 1 + 1, h1⟩
            else 0
          else 0) = qInt q r.val * qInt q (d - r.val + 1) * v r := by
        by_cases h : 0 < r.val
        · have h1 : r.val - 1 + 1 < d + 1 := by omega
          rw [dif_pos h, dif_pos h1]
          have e1 : r.val - 1 + 1 = r.val := by omega
          have e2 : d - (r.val - 1) = d - r.val + 1 := by omega
          have efin : (⟨r.val - 1 + 1, h1⟩ : Fin (d + 1)) = r := Fin.ext e1
          rw [efin, e1, e2]
        · have hr0 : r.val = 0 := by omega
          rw [dif_neg h, hr0, qInt_zero, zero_mul, zero_mul]
      rw [hEF, hFE, ← sub_mul, ← mul_assoc, qInt_comm_rel hq d r.val (by omega), sub_mul] }

private lemma flatIdx_div_mod {m n : Nat} (i : Fin m) (j : Fin n) :
    (flatIdx i j).val / n = i.val ∧ (flatIdx i j).val % n = j.val := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  constructor
  · dsimp only [flatIdx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · dsimp only [flatIdx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private lemma flatIdx_div_mod_eq {m n : Nat} (p : Fin (m * n)) (hn : 0 < n) :
    flatIdx ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩
            ⟨p.val % n, Nat.mod_lt p.val hn⟩ = p := by
  apply Fin.ext
  dsimp only [flatIdx]
  rw [Nat.mul_comm (p.val / n) n]
  exact Nat.div_add_mod p.val n

private lemma actLeft_flatIdx {m n : Nat} (A : (Fin m → k) → (Fin m → k))
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    actLeft A v (flatIdx i j) = A (fun r : Fin m => v (flatIdx r j)) i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [actLeft]
  simp only [hn, ↓reduceDIte]
  obtain ⟨hd, hm⟩ := flatIdx_div_mod i j
  have hi : (⟨(flatIdx i j).val / n,
      Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ (flatIdx i j).isLt)⟩ : Fin m) = i := Fin.ext hd
  have hj : (⟨(flatIdx i j).val % n, Nat.mod_lt (flatIdx i j).val hn⟩ : Fin n) = j := Fin.ext hm
  rw [hi, hj]

private lemma actRight_flatIdx {m n : Nat} (B : (Fin n → k) → (Fin n → k))
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    actRight B v (flatIdx i j) = B (fun s : Fin n => v (flatIdx i s)) j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [actRight]
  simp only [hn, ↓reduceDIte]
  obtain ⟨hd, hm⟩ := flatIdx_div_mod i j
  have hi : (⟨(flatIdx i j).val / n,
      Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ (flatIdx i j).isLt)⟩ : Fin m) = i := Fin.ext hd
  have hj : (⟨(flatIdx i j).val % n, Nat.mod_lt (flatIdx i j).val hn⟩ : Fin n) = j := Fin.ext hm
  rw [hi, hj]

private lemma actLeft_lin {m n : Nat} {A : (Fin m → k) → (Fin m → k)} (hA : IsKLinear A) :
    IsKLinear (actLeft (n := n) A) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext p; dsimp only [actLeft, vAdd]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact congrFun (hA.1 _ _) _
    · simp only [hn, ↓reduceDIte, add_zero]
  · funext p; dsimp only [actLeft, vSmul]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact congrFun (hA.2 c _) _
    · simp only [hn, ↓reduceDIte, mul_zero]

private lemma actRight_lin {m n : Nat} {B : (Fin n → k) → (Fin n → k)} (hB : IsKLinear B) :
    IsKLinear (actRight (m := m) B) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext p; dsimp only [actRight, vAdd]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact congrFun (hB.1 _ _) _
    · simp only [hn, ↓reduceDIte, add_zero]
  · funext p; dsimp only [actRight, vSmul]
    by_cases hn : 0 < n
    · simp only [hn, ↓reduceDIte]
      exact congrFun (hB.2 c _) _
    · simp only [hn, ↓reduceDIte, mul_zero]

private lemma tensorOp_lin {m n : Nat} {A : (Fin m → k) → (Fin m → k)}
    {B : (Fin n → k) → (Fin n → k)} (hA : IsKLinear A) (hB : IsKLinear B) :
    IsKLinear (tensorOp A B) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · dsimp only [tensorOp]; rw [(actRight_lin hB).1, (actLeft_lin hA).1]
  · dsimp only [tensorOp]; rw [(actRight_lin hB).2, (actLeft_lin hA).2]

private lemma actLeft_id {m n : Nat} (v : Fin (m * n) → k) :
    actLeft (m := m) (n := n) (fun x => x) v = v := by
  funext p
  by_cases hn : 0 < n
  · dsimp only [actLeft]; simp only [hn, ↓reduceDIte]
    rw [flatIdx_div_mod_eq p hn]
  · exfalso; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.mul_zero] at p; exact Fin.elim0 p

private lemma actRight_id {m n : Nat} (v : Fin (m * n) → k) :
    actRight (m := m) (n := n) (fun x => x) v = v := by
  funext p
  by_cases hn : 0 < n
  · dsimp only [actRight]; simp only [hn, ↓reduceDIte]
    rw [flatIdx_div_mod_eq p hn]
  · exfalso; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.mul_zero] at p; exact Fin.elim0 p

private lemma actLeft_comp {m n : Nat} (A₁ A₂ : (Fin m → k) → (Fin m → k)) (v : Fin (m * n) → k) :
    actLeft (n := n) A₁ (actLeft (n := n) A₂ v) = actLeft (n := n) (fun x => A₁ (A₂ x)) v := by
  funext p
  by_cases hn : 0 < n
  · rw [← flatIdx_div_mod_eq p hn]
    rw [actLeft_flatIdx, actLeft_flatIdx]
    congr 1; funext r; exact actLeft_flatIdx A₂ v r _
  · exfalso; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.mul_zero] at p; exact Fin.elim0 p

private lemma actRight_comp {m n : Nat} (B₁ B₂ : (Fin n → k) → (Fin n → k)) (v : Fin (m * n) → k) :
    actRight (m := m) B₁ (actRight (m := m) B₂ v) = actRight (m := m) (fun x => B₁ (B₂ x)) v := by
  funext p
  by_cases hn : 0 < n
  · rw [← flatIdx_div_mod_eq p hn]
    rw [actRight_flatIdx, actRight_flatIdx]
    congr 1; funext s; exact actRight_flatIdx B₂ v _ s
  · exfalso; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.mul_zero] at p; exact Fin.elim0 p

private lemma actLeft_actRight_comm {m n : Nat}
    {A : (Fin m → k) → (Fin m → k)} {B : (Fin n → k) → (Fin n → k)}
    (hA : IsKLinear A) (hB : IsKLinear B) (v : Fin (m * n) → k) :
    actLeft A (actRight B v) = actRight B (actLeft A v) := by
  -- Evaluate on basis vectors vBasis (flatIdx i0 j0) using linearity
  have hlhs : IsKLinear (fun x => actLeft A (actRight B x)) :=
    ⟨fun u w => by dsimp only; rw [(actRight_lin hB).1, (actLeft_lin hA).1],
     fun c w => by dsimp only; rw [(actRight_lin hB).2, (actLeft_lin hA).2]⟩
  have hrhs : IsKLinear (fun x => actRight B (actLeft A x)) :=
    ⟨fun u w => by dsimp only; rw [(actLeft_lin hA).1, (actRight_lin hB).1],
     fun c w => by dsimp only; rw [(actLeft_lin hA).2, (actRight_lin hB).2]⟩
  apply lin_eq_of_basis hlhs hrhs _ v
  intro p
  by_cases hn : 0 < n
  · let i0 : Fin m := ⟨p.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ p.isLt)⟩
    let j0 : Fin n := ⟨p.val % n, Nat.mod_lt p.val hn⟩
    have hp : p = flatIdx i0 j0 := (flatIdx_div_mod_eq p hn).symm
    rw [hp]
    funext q
    rw [← flatIdx_div_mod_eq q hn]
    let i : Fin m := ⟨q.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ q.isLt)⟩
    let j : Fin n := ⟨q.val % n, Nat.mod_lt q.val hn⟩
    rw [actLeft_flatIdx, actRight_flatIdx]
    have hL : (fun r : Fin m => actRight B (vBasis (flatIdx i0 j0)) (flatIdx r j)) =
        vSmul (B (vBasis j0) j) (vBasis i0) := by
      funext r
      rw [actRight_flatIdx]
      have hrow : (fun s : Fin n => vBasis (k := k) (flatIdx i0 j0) (flatIdx r s)) =
          vSmul (vBasis (k := k) i0 r) (vBasis j0) := by
        funext s
        dsimp only [vBasis, vSmul]
        by_cases hr : r = i0
        · rw [hr]
          simp only [↓reduceIte, one_mul]
          by_cases hs : s = j0
          · rw [hs]; simp only [↓reduceIte]
          · have hne : flatIdx i0 s ≠ flatIdx i0 j0 := fun h => by
              have hmod := (flatIdx_div_mod i0 s).2
              rw [h, (flatIdx_div_mod i0 j0).2] at hmod
              exact hs (Fin.ext hmod.symm)
            simp only [hs, hne, ↓reduceIte]
        · simp only [hr, ↓reduceIte, zero_mul]
          have hne : flatIdx r s ≠ flatIdx i0 j0 := fun h => by
            have hdiv := (flatIdx_div_mod r s).1
            rw [h, (flatIdx_div_mod i0 j0).1] at hdiv
            exact hr (Fin.ext hdiv.symm)
          simp only [hne, ↓reduceIte]
      rw [hrow, hB.2]
      dsimp only [vSmul]; rw [mul_comm]
    have hR : (fun s : Fin n => actLeft A (vBasis (flatIdx i0 j0)) (flatIdx i s)) =
        vSmul (A (vBasis i0) i) (vBasis j0) := by
      funext s
      rw [actLeft_flatIdx]
      have hcol : (fun r : Fin m => vBasis (k := k) (flatIdx i0 j0) (flatIdx r s)) =
          vSmul (vBasis (k := k) j0 s) (vBasis i0) := by
        funext r
        dsimp only [vBasis, vSmul]
        by_cases hs : s = j0
        · rw [hs]
          simp only [↓reduceIte, one_mul]
          by_cases hr : r = i0
          · rw [hr]; simp only [↓reduceIte]
          · have hne : flatIdx r j0 ≠ flatIdx i0 j0 := fun h => by
              have hdiv := (flatIdx_div_mod r j0).1
              rw [h, (flatIdx_div_mod i0 j0).1] at hdiv
              exact hr (Fin.ext hdiv.symm)
            simp only [hr, hne, ↓reduceIte]
        · simp only [hs, ↓reduceIte, zero_mul]
          have hne : flatIdx r s ≠ flatIdx i0 j0 := fun h => by
            have hmod := (flatIdx_div_mod r s).2
            rw [h, (flatIdx_div_mod i0 j0).2] at hmod
            exact hs (Fin.ext hmod.symm)
          simp only [hne, ↓reduceIte]
      rw [hcol, hA.2]
      dsimp only [vSmul]; rw [mul_comm]
    rw [hL, hR, hA.2, hB.2]
    dsimp only [vSmul]; rw [mul_comm]
  · exfalso; have hn0 : n = 0 := by omega
    subst hn0; rw [Nat.mul_zero] at p; exact Fin.elim0 p

private lemma tensorOp_comp {m n : Nat}
    {A₁ A₂ : (Fin m → k) → (Fin m → k)} {B₁ B₂ : (Fin n → k) → (Fin n → k)}
    (hA₂ : IsKLinear A₂) (hB₁ : IsKLinear B₁) (v : Fin (m * n) → k) :
    tensorOp A₁ B₁ (tensorOp A₂ B₂ v) =
    tensorOp (fun x => A₁ (A₂ x)) (fun y => B₁ (B₂ y)) v := by
  dsimp only [tensorOp]
  rw [← actLeft_actRight_comm hA₂ hB₁, actLeft_comp, actRight_comp]

private lemma actLeft_smul {m n : Nat} (c : k) (A : (Fin m → k) → (Fin m → k))
    (v : Fin (m * n) → k) :
    actLeft (n := n) (fun x => vSmul c (A x)) v = vSmul c (actLeft (n := n) A v) := by
  funext p; dsimp only [actLeft, vSmul]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
  · simp only [hn, ↓reduceDIte, mul_zero]

private lemma actRight_smul {m n : Nat} (c : k) (B : (Fin n → k) → (Fin n → k))
    (v : Fin (m * n) → k) :
    actRight (m := m) (fun y => vSmul c (B y)) v = vSmul c (actRight (m := m) B v) := by
  funext p; dsimp only [actRight, vSmul]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
  · simp only [hn, ↓reduceDIte, mul_zero]

private lemma actLeft_sub {m n : Nat} (A₁ A₂ : (Fin m → k) → (Fin m → k))
    (v : Fin (m * n) → k) :
    actLeft (n := n) (fun x => vSub (A₁ x) (A₂ x)) v =
    vSub (actLeft (n := n) A₁ v) (actLeft (n := n) A₂ v) := by
  funext p; dsimp only [actLeft, vSub]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
  · simp only [hn, ↓reduceDIte, sub_self]

private lemma actRight_sub {m n : Nat} (B₁ B₂ : (Fin n → k) → (Fin n → k))
    (v : Fin (m * n) → k) :
    actRight (m := m) (fun y => vSub (B₁ y) (B₂ y)) v =
    vSub (actRight (m := m) B₁ v) (actRight (m := m) B₂ v) := by
  funext p; dsimp only [actRight, vSub]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
  · simp only [hn, ↓reduceDIte, sub_self]

private lemma vAdd_lin {m n : Nat} {f g : (Fin m → k) → (Fin n → k)}
    (hf : IsKLinear f) (hg : IsKLinear g) : IsKLinear (fun v => vAdd (f v) (g v)) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · dsimp only; rw [hf.1, hg.1]; funext i; dsimp only [vAdd]; ac_rfl
  · dsimp only; rw [hf.2, hg.2]; funext i; dsimp only [vAdd, vSmul]; exact (mul_add c _ _).symm

private lemma comp_lin {l m n : Nat} {f : (Fin l → k) → (Fin m → k)}
    {g : (Fin m → k) → (Fin n → k)} (hf : IsKLinear f) (hg : IsKLinear g) :
    IsKLinear (fun x => g (f x)) :=
  ⟨fun u v => by dsimp only; rw [hf.1, hg.1],
   fun c v => by dsimp only; rw [hf.2, hg.2]⟩

private def mkTensorMod {q : k} (hq : q ≠ 0) {m n : Nat} (M : UqMod k q m) (N : UqMod k q n) :
    UqMod k q (m * n) :=
  { opE := tensorE M N
    opF := tensorF M N
    opK := tensorK M N
    opKinv := tensorKinv M N
    linE := vAdd_lin (tensorOp_lin M.linE N.linK) (actRight_lin N.linE)
    linF := vAdd_lin (actLeft_lin M.linF) (tensorOp_lin M.linKinv N.linF)
    linK := tensorOp_lin M.linK N.linK
    linKinv := tensorOp_lin M.linKinv N.linKinv
    rel_KKinv := fun v => by
      dsimp only [tensorK, tensorKinv]
      rw [tensorOp_comp M.linKinv N.linK]
      have hM : (fun x => M.opK (M.opKinv x)) = fun x => x := funext M.rel_KKinv
      have hN : (fun y => N.opK (N.opKinv y)) = fun y => y := funext N.rel_KKinv
      rw [hM, hN]; dsimp only [tensorOp]; rw [actRight_id, actLeft_id]
    rel_KinvK := fun v => by
      dsimp only [tensorK, tensorKinv]
      rw [tensorOp_comp M.linK N.linKinv]
      have hM : (fun x => M.opKinv (M.opK x)) = fun x => x := funext M.rel_KinvK
      have hN : (fun y => N.opKinv (N.opK y)) = fun y => y := funext N.rel_KinvK
      rw [hM, hN]; dsimp only [tensorOp]; rw [actRight_id, actLeft_id]
    rel_KE := fun v => by
      dsimp only [tensorK, tensorE, tensorKinv]
      rw [(tensorOp_lin M.linK N.linK).1]
      have h1 : tensorOp M.opK N.opK (tensorOp M.opE N.opK (tensorOp M.opKinv N.opKinv v)) =
          vSmul (q ^ 2) (tensorOp M.opE N.opK v) := by
        rw [tensorOp_comp M.linKinv N.linK, tensorOp_comp (comp_lin M.linKinv M.linE) N.linK]
        have hM : (fun x => M.opK (M.opE (M.opKinv x))) = fun x => vSmul (q ^ 2) (M.opE x) :=
          funext M.rel_KE
        have hN : (fun y => N.opK (N.opK (N.opKinv y))) = N.opK :=
          funext (fun y => by rw [N.rel_KKinv])
        rw [hM, hN]; dsimp only [tensorOp]; rw [actLeft_smul]
      have h2 : tensorOp M.opK N.opK (actRight N.opE (tensorOp M.opKinv N.opKinv v)) =
          vSmul (q ^ 2) (actRight N.opE v) := by
        dsimp only [tensorOp]
        rw [← actLeft_actRight_comm M.linKinv N.linE, actRight_comp,
            ← actLeft_actRight_comm M.linKinv N.linK, actLeft_comp, actRight_comp]
        have hM : (fun x => M.opK (M.opKinv x)) = fun x => x := funext M.rel_KKinv
        have hN : (fun y => N.opK (N.opE (N.opKinv y))) = fun y => vSmul (q ^ 2) (N.opE y) :=
          funext N.rel_KE
        rw [hM, hN, actLeft_id, actRight_smul]
      rw [h1, h2]
      funext p; dsimp only [vAdd, vSmul]; exact (mul_add (q ^ 2) _ _).symm
    rel_KF := fun v => by
      dsimp only [tensorK, tensorF, tensorKinv]
      rw [(tensorOp_lin M.linK N.linK).1]
      have h1 : tensorOp M.opK N.opK (actLeft M.opF (tensorOp M.opKinv N.opKinv v)) =
          vSmul (q⁻¹ ^ 2) (actLeft M.opF v) := by
        dsimp only [tensorOp]
        rw [actLeft_comp, ← actLeft_actRight_comm (comp_lin M.linKinv M.linF) N.linK,
            actLeft_comp, actRight_comp]
        have hM : (fun x => M.opK (M.opF (M.opKinv x))) = fun x => vSmul (q⁻¹ ^ 2) (M.opF x) :=
          funext M.rel_KF
        have hN : (fun y => N.opK (N.opKinv y)) = fun y => y := funext N.rel_KKinv
        rw [hM, hN, actRight_id, actLeft_smul]
      have h2 : tensorOp M.opK N.opK (tensorOp M.opKinv N.opF (tensorOp M.opKinv N.opKinv v)) =
          vSmul (q⁻¹ ^ 2) (tensorOp M.opKinv N.opF v) := by
        rw [tensorOp_comp M.linKinv N.linF, tensorOp_comp (comp_lin M.linKinv M.linKinv) N.linK]
        have hM : (fun x => M.opK (M.opKinv (M.opKinv x))) = M.opKinv :=
          funext (fun x => by rw [M.rel_KKinv])
        have hN : (fun y => N.opK (N.opF (N.opKinv y))) = fun y => vSmul (q⁻¹ ^ 2) (N.opF y) :=
          funext N.rel_KF
        rw [hM, hN]; dsimp only [tensorOp]; rw [actRight_smul, (actLeft_lin M.linKinv).2]
      rw [h1, h2]
      funext p; dsimp only [vAdd, vSmul]; exact (mul_add (q⁻¹ ^ 2) _ _).symm
    rel_EF := fun v => by
      dsimp only [tensorE, tensorF, tensorK, tensorKinv]
      rw [(tensorOp_lin M.linE N.linK).1, (actRight_lin N.linE).1,
          (actLeft_lin M.linF).1, (tensorOp_lin M.linKinv N.linF).1]
      -- Cross term 1: (E ⊗ K)(K⁻¹ ⊗ F) = (K⁻¹ ⊗ F)(E ⊗ K)
      have hcross1 : tensorOp M.opE N.opK (tensorOp M.opKinv N.opF v) =
          tensorOp M.opKinv N.opF (tensorOp M.opE N.opK v) := by
        rw [tensorOp_comp M.linKinv N.linK, tensorOp_comp M.linE N.linF]
        have hEM : (fun x => M.opE (M.opKinv x)) =
            fun x => vSmul (q ^ 2) (M.opKinv (M.opE x)) := by
          funext x
          have h1 := congrArg M.opKinv (M.rel_KE x)
          rw [M.rel_KinvK, M.linKinv.2] at h1
          exact h1
        have hFN : (fun y => N.opK (N.opF y)) =
            fun y => vSmul (q⁻¹ ^ 2) (N.opF (N.opK y)) := by
          funext y
          have h1 := N.rel_KF (N.opK y)
          rw [N.rel_KinvK] at h1
          exact h1
        rw [hEM, hFN]
        dsimp only [tensorOp]
        have hlinM : IsKLinear (fun x => vSmul (q ^ 2) (M.opKinv (M.opE x))) :=
          ⟨fun u w => by
              dsimp only; rw [M.linE.1, M.linKinv.1]
              funext i; dsimp only [vSmul, vAdd]; exact mul_add _ _ _,
           fun c w => by
              dsimp only; rw [M.linE.2, M.linKinv.2]
              funext i; dsimp only [vSmul]; ac_rfl⟩
        rw [actRight_smul, (actLeft_lin hlinM).2, actLeft_smul]
        funext p; dsimp only [vSmul]
        rw [← mul_assoc, inv_pow_mul_pow hq 2, one_mul]
      -- Cross term 2: (1 ⊗ E)(F ⊗ 1) = (F ⊗ 1)(1 ⊗ E)
      have hcross2 : actRight N.opE (actLeft M.opF v) = actLeft M.opF (actRight N.opE v) :=
        (actLeft_actRight_comm M.linF N.linE v).symm
      -- Diagonal term 1: (q - q⁻¹) • ((E⊗K)(F⊗1) - (F⊗1)(E⊗K)) = (K - K⁻¹) ⊗ K
      have hdiag1 : vSmul (q - q⁻¹) (vSub (tensorOp M.opE N.opK (actLeft M.opF v))
          (actLeft M.opF (tensorOp M.opE N.opK v))) =
          vSub (tensorOp M.opK N.opK v) (tensorOp M.opKinv N.opK v) := by
        dsimp only [tensorOp]
        rw [← actLeft_actRight_comm M.linF N.linK, actLeft_comp, actLeft_comp,
            ← actLeft_sub, ← actLeft_smul]
        have hM : (fun x => vSmul (q - q⁻¹) (vSub (M.opE (M.opF x)) (M.opF (M.opE x)))) =
            fun x => vSub (M.opK x) (M.opKinv x) := funext M.rel_EF
        rw [hM, actLeft_sub]
      -- Diagonal term 2: (q - q⁻¹) • ((1⊗E)(K⁻¹⊗F) - (K⁻¹⊗F)(1⊗E)) = K⁻¹ ⊗ (K - K⁻¹)
      have hdiag2 : vSmul (q - q⁻¹) (vSub (actRight N.opE (tensorOp M.opKinv N.opF v))
          (tensorOp M.opKinv N.opF (actRight N.opE v))) =
          vSub (tensorOp M.opKinv N.opK v) (tensorOp M.opKinv N.opKinv v) := by
        dsimp only [tensorOp]
        rw [← actLeft_actRight_comm M.linKinv N.linE, actRight_comp, actRight_comp,
            ← lin_sub (actLeft_lin M.linKinv), ← actRight_sub,
            ← (actLeft_lin M.linKinv).2, ← actRight_smul]
        have hN : (fun y => vSmul (q - q⁻¹) (vSub (N.opE (N.opF y)) (N.opF (N.opE y)))) =
            fun y => vSub (N.opK y) (N.opKinv y) := funext N.rel_EF
        rw [hN, actRight_sub, lin_sub (actLeft_lin M.linKinv)]
      -- Combine using hcross1, hcross2, hdiag1, hdiag2
      funext p
      have hc1 := congrFun hcross1 p
      have hc2 := congrFun hcross2 p
      have hd1 := congrFun hdiag1 p
      have hd2 := congrFun hdiag2 p
      dsimp only [vSmul, vSub, vAdd] at hc1 hc2 hd1 hd2 ⊢
      rw [hc1, hc2]
      have hcomb : (q - q⁻¹) * ((tensorOp M.opE N.opK (actLeft M.opF v) p +
            tensorOp M.opKinv N.opF (tensorOp M.opE N.opK v) p +
            (actLeft M.opF (actRight N.opE v) p + actRight N.opE (tensorOp M.opKinv N.opF v) p)) -
            (actLeft M.opF (tensorOp M.opE N.opK v) p + actLeft M.opF (actRight N.opE v) p +
            (tensorOp M.opKinv N.opF (tensorOp M.opE N.opK v) p +
              tensorOp M.opKinv N.opF (actRight N.opE v) p))) =
          (q - q⁻¹) * (tensorOp M.opE N.opK (actLeft M.opF v) p -
              actLeft M.opF (tensorOp M.opE N.opK v) p) +
          (q - q⁻¹) * (actRight N.opE (tensorOp M.opKinv N.opF v) p -
              tensorOp M.opKinv N.opF (actRight N.opE v) p) := by
        rw [← mul_add]
        congr 1
        simp only [sub_eq_add_neg, neg_add']
        let A1 := tensorOp M.opE N.opK (actLeft M.opF v) p
        let A2 := actLeft M.opF (tensorOp M.opE N.opK v) p
        let B1 := actRight N.opE (tensorOp M.opKinv N.opF v) p
        let B2 := tensorOp M.opKinv N.opF (actRight N.opE v) p
        let X1 := tensorOp M.opKinv N.opF (tensorOp M.opE N.opK v) p
        let X2 := actLeft M.opF (actRight N.opE v) p
        change A1 + X1 + (X2 + B1) + (-A2 + -X2 + (-X1 + -B2)) = A1 + -A2 + (B1 + -B2)
        calc A1 + X1 + (X2 + B1) + (-A2 + -X2 + (-X1 + -B2))
            = (X1 + -X1) + (X2 + -X2) + (A1 + -A2 + (B1 + -B2)) := by ac_rfl
          _ = A1 + -A2 + (B1 + -B2) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
      rw [hcomb, hd1, hd2]
      simp only [sub_eq_add_neg]
      let T1 := tensorOp M.opK N.opK v p
      let T2 := tensorOp M.opKinv N.opK v p
      let T3 := tensorOp M.opKinv N.opKinv v p
      change (T1 + -T2) + (T2 + -T3) = T1 + -T3
      calc (T1 + -T2) + (T2 + -T3) = (-T2 + T2) + (T1 + -T3) := by ac_rfl
        _ = T1 + -T3 := by rw [neg_add_cancel, zero_add] }

private lemma irrepF_basis {d : Nat} (r : Fin (d + 1)) (hr : r.val + 1 < d + 1) :
    irrepF (k := k) d (vBasis r) = vBasis ⟨r.val + 1, hr⟩ := by
  funext s
  dsimp only [irrepF, vBasis]
  by_cases hs : 0 < s.val
  · simp only [hs, ↓reduceDIte]
    by_cases heq : (⟨s.val - 1, by omega⟩ : Fin (d + 1)) = r
    · have hs' : s = ⟨r.val + 1, hr⟩ := by
        apply Fin.ext; have hv := congrArg Fin.val heq; dsimp only at hv ⊢; omega
      rw [if_pos heq, if_pos hs']
    · have hs' : s ≠ ⟨r.val + 1, hr⟩ := by
        intro h; apply heq; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
      rw [if_neg heq, if_neg hs']
  · simp only [hs, ↓reduceDIte]
    have hs' : s ≠ ⟨r.val + 1, hr⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [hs', ↓reduceIte]

private lemma irrepE_basis_zero (q : k) (d : Nat) :
    irrepE q d (vBasis (0 : Fin (d + 1))) = vZero := by
  funext r
  dsimp only [irrepE, vBasis, vZero]
  by_cases h : r.val + 1 < d + 1
  · simp only [h, ↓reduceDIte]
    have hne : (⟨r.val + 1, h⟩ : Fin (d + 1)) ≠ 0 := by
      intro heq; have hv := congrArg Fin.val heq; simp only [Fin.val_zero] at hv; omega
    simp only [hne, ↓reduceIte, mul_zero]
  · simp only [h, ↓reduceDIte]

private lemma irrepK_basis (q : k) (d : Nat) (r : Fin (d + 1)) :
    irrepK q d (vBasis r) = vSmul (qPow q ((d : Int) - 2 * (r.val : Int))) (vBasis r) := by
  funext s
  dsimp only [irrepK, vSmul, vBasis]
  by_cases h : s = r
  · subst h; simp only [↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

private lemma irrep_hw_unique {q : k} (hq : IsGenericQ q) {d : Nat}
    (v : Fin (d + 1) → k) (hE : irrepE q d v = vZero) :
    v = vSmul (v 0) (vBasis 0) := by
  funext r
  dsimp only [vSmul, vBasis]
  by_cases hr : r = 0
  · subst hr; simp only [↓reduceIte, mul_one]
  · simp only [hr, ↓reduceIte, mul_zero]
    have hrpos : 0 < r.val := by
      cases h : r.val with
      | zero => exfalso; exact hr (Fin.ext h)
      | succ _ => exact Nat.succ_pos _
    let r' : Fin (d + 1) := ⟨r.val - 1, by omega⟩
    have hlt : r'.val + 1 < d + 1 := by dsimp only [r']; omega
    have h0 := congrFun hE r'
    dsimp only [irrepE, vZero] at h0
    rw [dif_pos hlt] at h0
    have hfin : (⟨r'.val + 1, hlt⟩ : Fin (d + 1)) = r := by
      apply Fin.ext; dsimp only [r']; omega
    rw [hfin] at h0
    have hc1 : qInt q (r'.val + 1) ≠ 0 := qInt_ne_zero hq (by omega)
    have hc2 : qInt q (d - r'.val) ≠ 0 := qInt_ne_zero hq (by dsimp only [r']; omega)
    rcases mul_eq_zero' h0 with h12 | hv
    · exfalso; rcases mul_eq_zero' h12 with h1 | h2
      · exact hc1 h1
      · exact hc2 h2
    · exact hv

private lemma schur_end {q : k} (hq : IsGenericQ q) {d : Nat}
    (L : UqMod k q (d + 1)) (hL : IsIrrepMod d L) (T : UqEnd L) :
    ∃ c : k, UqHomEq T (uqSmul c (uqId L)) := by
  have hE0 : irrepE q d (T.toFun (vBasis 0)) = vZero := by
    rw [← hL.1, ← T.commE, hL.1, irrepE_basis_zero, lin_zero T.lin]
  have hw := irrep_hw_unique hq (T.toFun (vBasis 0)) hE0
  refine ⟨T.toFun (vBasis 0) 0, ?_⟩
  apply lin_eq_of_basis T.lin (uqSmul (T.toFun (vBasis 0) 0) (uqId L)).lin
  intro r
  -- Induction on r.val
  suffices hall : ∀ (m : Nat) (hm : m < d + 1),
      T.toFun (vBasis ⟨m, hm⟩) = vSmul (T.toFun (vBasis 0) 0) (vBasis ⟨m, hm⟩) by
    exact hall r.val r.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    exact hw
  | succ m ih =>
    intro hm
    have hm' : m < d + 1 := by omega
    have hF : vBasis (k := k) ⟨m + 1, hm⟩ = L.opF (vBasis ⟨m, hm'⟩) := by
      rw [hL.2.1]; exact (irrepF_basis ⟨m, hm'⟩ hm).symm
    rw [hF, T.commF, ih hm', L.linF.2]

private lemma schur_hom_zero {q : k} (hq : IsGenericQ q) {d₁ d₂ : Nat}
    (L₁ : UqMod k q (d₁ + 1)) (L₂ : UqMod k q (d₂ + 1))
    (hL₁ : IsIrrepMod d₁ L₁) (hL₂ : IsIrrepMod d₂ L₂) (hne : d₁ ≠ d₂)
    (f : UqHom L₁ L₂) : UqHomEq f (uqZero L₁ L₂) := by
  have hE0 : irrepE q d₂ (f.toFun (vBasis 0)) = vZero := by
    rw [← hL₂.1, ← f.commE, hL₁.1, irrepE_basis_zero, lin_zero f.lin]
  have hw := irrep_hw_unique hq (f.toFun (vBasis 0)) hE0
  have hK0 : f.toFun (L₁.opK (vBasis 0)) = L₂.opK (f.toFun (vBasis 0)) := f.commK (vBasis 0)
  rw [hL₁.2.2.1, hL₂.2.2.1, irrepK_basis, f.lin.2, hw, (irrepK_lin q d₂).2, irrepK_basis] at hK0
  have hc0 : f.toFun (vBasis 0) 0 = 0 := by
    have hcoord := congrFun hK0 0
    dsimp only [vSmul, vBasis] at hcoord
    simp only [↓reduceIte, mul_one, Fin.val_zero] at hcoord
    have hz1 : (d₁ : Int) - 2 * ((0 : Nat) : Int) = (d₁ : Int) := by omega
    have hz2 : (d₂ : Int) - 2 * ((0 : Nat) : Int) = (d₂ : Int) := by omega
    rw [hz1, hz2, qPow_ofNat, qPow_ofNat] at hcoord
    -- qPow q d₁ * c = c * qPow q d₂
    have hdiff : (q ^ d₁ - q ^ d₂) * f.toFun (vBasis 0) 0 = 0 := by
      rw [sub_mul]
      have h1 : q ^ d₁ * f.toFun (vBasis 0) 0 = q ^ d₂ * f.toFun (vBasis 0) 0 := by
        calc q ^ d₁ * f.toFun (vBasis 0) 0 = f.toFun (vBasis 0) 0 * q ^ d₂ := hcoord
          _ = q ^ d₂ * f.toFun (vBasis 0) 0 := mul_comm _ _
      rw [h1, sub_self]
    rcases mul_eq_zero' hdiff with hqeq | hc
    · exfalso
      have heq : q ^ d₁ = q ^ d₂ := sub_eq_zero' hqeq
      by_cases hlt : d₁ < d₂
      · have hd : 1 ≤ d₂ - d₁ := by omega
        have h1 : q ^ (d₂ - d₁) = 1 := by
          apply mul_left_cancel₀' (pow_ne_zero' hq.1 d₁)
          rw [← pow_add', mul_one]
          have e : d₁ + (d₂ - d₁) = d₂ := by omega
          rw [e, heq]
        have h2 : q ^ (2 * (d₂ - d₁)) = 1 := by
          have e : 2 * (d₂ - d₁) = (d₂ - d₁) + (d₂ - d₁) := by omega
          rw [e, pow_add', h1, mul_one]
        exact hq.2 (d₂ - d₁) hd h2
      · have hd : 1 ≤ d₁ - d₂ := by omega
        have h1 : q ^ (d₁ - d₂) = 1 := by
          apply mul_left_cancel₀' (pow_ne_zero' hq.1 d₂)
          rw [← pow_add', mul_one]
          have e : d₂ + (d₁ - d₂) = d₁ := by omega
          rw [e, heq]
        have h2 : q ^ (2 * (d₁ - d₂)) = 1 := by
          have e : 2 * (d₁ - d₂) = (d₁ - d₂) + (d₁ - d₂) := by omega
          rw [e, pow_add', h1, mul_one]
        exact hq.2 (d₁ - d₂) hd h2
    · exact hc
  have hf0 : f.toFun (vBasis 0) = vZero := by
    rw [hw, hc0]; funext i; dsimp only [vSmul, vZero]; exact zero_mul _
  apply lin_eq_of_basis f.lin (uqZero L₁ L₂).lin
  intro r
  suffices hall : ∀ (m : Nat) (hm : m < d₁ + 1), f.toFun (vBasis ⟨m, hm⟩) = vZero by
    exact hall r.val r.isLt
  intro m
  induction m with
  | zero => intro _; exact hf0
  | succ m ih =>
    intro hm
    have hm' : m < d₁ + 1 := by omega
    have hF : vBasis (k := k) ⟨m + 1, hm⟩ = L₁.opF (vBasis ⟨m, hm'⟩) := by
      rw [hL₁.2.1]; exact (irrepF_basis ⟨m, hm'⟩ hm).symm
    rw [hF, f.commF, ih hm', lin_zero L₂.linF]

end Part1

/-!
## Section 3: Part 2 — Central Casimir Operator, Clebsch–Gordan Embeddings, and `A_{d,2} ≅ k^{d+1}`
-/

section Part2

variable {k : Type} [Field k]

private lemma vSmul_smul {m : Nat} (a b : k) (v : Fin m → k) :
    vSmul a (vSmul b v) = vSmul (a * b) v := by
  funext i; dsimp only [vSmul]; exact (mul_assoc a b (v i)).symm

private lemma vSmul_one {m : Nat} (v : Fin m → k) : vSmul (1 : k) v = v := by
  funext i; dsimp only [vSmul]; exact one_mul (v i)

private lemma mod_KE_eq {q : k} {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opK (M.opE v) = vSmul (q ^ 2) (M.opE (M.opK v)) := by
  have h := M.rel_KE (M.opK v)
  rw [M.rel_KinvK] at h
  exact h

private lemma mod_EK {q : k} (hq : q ≠ 0) {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opE (M.opK v) = vSmul (q⁻¹ ^ 2) (M.opK (M.opE v)) := by
  rw [mod_KE_eq M v, vSmul_smul, inv_pow_mul_pow hq 2, vSmul_one]

private lemma mod_EKinv {q : k} {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opE (M.opKinv v) = vSmul (q ^ 2) (M.opKinv (M.opE v)) := by
  have h := congrArg M.opKinv (M.rel_KE v)
  rw [M.rel_KinvK, M.linKinv.2] at h
  exact h

private lemma mod_KF_eq {q : k} {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opK (M.opF v) = vSmul (q⁻¹ ^ 2) (M.opF (M.opK v)) := by
  have h := M.rel_KF (M.opK v)
  rw [M.rel_KinvK] at h
  exact h

private lemma mod_FKinv {q : k} {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opF (M.opKinv v) = vSmul (q⁻¹ ^ 2) (M.opKinv (M.opF v)) := by
  have h := congrArg M.opKinv (M.rel_KF v)
  rw [M.rel_KinvK, M.linKinv.2] at h
  exact h

private lemma mod_KinvF {q : k} (hq : q ≠ 0) {m : Nat} (M : UqMod k q m) (v : Fin m → k) :
    M.opKinv (M.opF v) = vSmul (q ^ 2) (M.opF (M.opKinv v)) := by
  rw [mod_FKinv M v, vSmul_smul, pow_mul_inv_pow hq 2, vSmul_one]

private lemma casimirFun_lin {q : k} {m : Nat} (M : UqMod k q m) :
    IsKLinear (casimirFun M) := by
  have hFE : IsKLinear (fun v => vSmul ((q - q⁻¹) ^ 2) (M.opF (M.opE v))) :=
    ⟨fun u v => by
        dsimp only; rw [M.linE.1, M.linF.1]
        funext i; dsimp only [vSmul, vAdd]; exact mul_add _ _ _,
     fun c v => by
        dsimp only; rw [M.linE.2, M.linF.2]
        funext i; dsimp only [vSmul]; ac_rfl⟩
  have hK : IsKLinear (fun v => vSmul q (M.opK v)) :=
    ⟨fun u v => by dsimp only; rw [M.linK.1]; funext i; dsimp only [vSmul, vAdd]; exact mul_add _ _ _,
     fun c v => by dsimp only; rw [M.linK.2]; funext i; dsimp only [vSmul]; ac_rfl⟩
  have hKi : IsKLinear (fun v => vSmul q⁻¹ (M.opKinv v)) :=
    ⟨fun u v => by dsimp only; rw [M.linKinv.1]; funext i; dsimp only [vSmul, vAdd]; exact mul_add _ _ _,
     fun c v => by dsimp only; rw [M.linKinv.2]; funext i; dsimp only [vSmul]; ac_rfl⟩
  exact vAdd_lin hFE (vAdd_lin hK hKi)

private def casimirEnd {q : k} (hq : q ≠ 0) {m : Nat} (M : UqMod k q m) : UqEnd M :=
  { toFun := casimirFun M
    lin := casimirFun_lin M
    commE := fun v => by
      dsimp only [casimirFun]
      rw [M.linE.1, M.linE.1, M.linE.2, M.linE.2, M.linE.2]
      have hEF := M.rel_EF (M.opE v)
      have hEF2 : vSmul ((q - q⁻¹) ^ 2) (vSub (M.opE (M.opF (M.opE v))) (M.opF (M.opE (M.opE v)))) =
          vSmul (q - q⁻¹) (vSub (M.opK (M.opE v)) (M.opKinv (M.opE v))) := by
        rw [pow_succ, pow_one, ← vSmul_smul, hEF]
      have hEK : vSmul q (M.opE (M.opK v)) = vSmul q⁻¹ (M.opK (M.opE v)) := by
        rw [mod_EK hq M v, vSmul_smul]
        congr 1; rw [pow_succ, pow_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
      have hEKi : vSmul q⁻¹ (M.opE (M.opKinv v)) = vSmul q (M.opKinv (M.opE v)) := by
        rw [mod_EKinv M v, vSmul_smul]
        congr 1; rw [pow_succ, pow_one, ← mul_assoc, inv_mul_cancel₀' hq, one_mul]
      funext i
      have h1 := congrFun hEF2 i
      have h2 := congrFun hEK i
      have h3 := congrFun hEKi i
      dsimp only [vAdd, vSmul, vSub] at h1 h2 h3 ⊢
      rw [h2, h3]
      -- Goal: (q-q⁻¹)² * F(E(E v)) + (q * K(E v) + q⁻¹ * K⁻¹(E v))
      --     = (q-q⁻¹)² * E(F(E v)) + (q⁻¹ * K(E v) + q * K⁻¹(E v))
      have h1' : (q - q⁻¹) ^ 2 * M.opE (M.opF (M.opE v)) i -
          (q - q⁻¹) ^ 2 * M.opF (M.opE (M.opE v)) i =
          (q - q⁻¹) * M.opK (M.opE v) i - (q - q⁻¹) * M.opKinv (M.opE v) i := by
        rw [← mul_sub, ← mul_sub]; exact h1
      let X := (q - q⁻¹) ^ 2 * M.opF (M.opE (M.opE v)) i
      let Y := (q - q⁻¹) ^ 2 * M.opE (M.opF (M.opE v)) i
      let A := M.opK (M.opE v) i
      let B := M.opKinv (M.opE v) i
      change X + (q * A + q⁻¹ * B) = Y + (q⁻¹ * A + q * B)
      have hY : Y = X + ((q - q⁻¹) * A - (q - q⁻¹) * B) := by
        calc Y = X + (Y - X) := by
                simp only [sub_eq_add_neg]; calc Y = (X + -X) + Y := by rw [add_neg_cancel, zero_add]
                  _ = X + (Y + -X) := by ac_rfl
          _ = X + ((q - q⁻¹) * A - (q - q⁻¹) * B) := by rw [h1']
      rw [hY, sub_mul, sub_mul]
      simp only [sub_eq_add_neg, neg_add', neg_neg']
      calc X + (q * A + q⁻¹ * B)
          = (q⁻¹ * A + -(q⁻¹ * A)) + (q * B + -(q * B)) + (X + (q * A + q⁻¹ * B)) := by
              rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
        _ = X + (q * A + -(q⁻¹ * A) + (-(q * B) + q⁻¹ * B)) + (q⁻¹ * A + q * B) := by ac_rfl
    commF := fun v => by
      dsimp only [casimirFun]
      rw [M.linF.1, M.linF.1, M.linF.2, M.linF.2, M.linF.2]
      have hEF := congrArg M.opF (M.rel_EF v)
      rw [M.linF.2, lin_sub M.linF, lin_sub M.linF] at hEF
      have hEF2 : vSmul ((q - q⁻¹) ^ 2) (vSub (M.opF (M.opE (M.opF v))) (M.opF (M.opF (M.opE v)))) =
          vSmul (q - q⁻¹) (vSub (M.opF (M.opK v)) (M.opF (M.opKinv v))) := by
        rw [pow_succ, pow_one, ← vSmul_smul, hEF]
      have hKF : vSmul q (M.opK (M.opF v)) = vSmul q⁻¹ (M.opF (M.opK v)) := by
        rw [mod_KF_eq M v, vSmul_smul]
        congr 1; rw [pow_succ, pow_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
      have hKiF : vSmul q⁻¹ (M.opKinv (M.opF v)) = vSmul q (M.opF (M.opKinv v)) := by
        rw [mod_KinvF hq M v, vSmul_smul]
        congr 1; rw [pow_succ, pow_one, ← mul_assoc, inv_mul_cancel₀' hq, one_mul]
      funext i
      have h1 := congrFun hEF2 i
      have h2 := congrFun hKF i
      have h3 := congrFun hKiF i
      dsimp only [vAdd, vSmul, vSub] at h1 h2 h3 ⊢
      rw [h2, h3]
      have h1' : (q - q⁻¹) ^ 2 * M.opF (M.opE (M.opF v)) i -
          (q - q⁻¹) ^ 2 * M.opF (M.opF (M.opE v)) i =
          (q - q⁻¹) * M.opF (M.opK v) i - (q - q⁻¹) * M.opF (M.opKinv v) i := by
        rw [← mul_sub, ← mul_sub]; exact h1
      let X := (q - q⁻¹) ^ 2 * M.opF (M.opF (M.opE v)) i
      let Y := (q - q⁻¹) ^ 2 * M.opF (M.opE (M.opF v)) i
      let A := M.opF (M.opK v) i
      let B := M.opF (M.opKinv v) i
      change Y + (q⁻¹ * A + q * B) = X + (q * A + q⁻¹ * B)
      have hY : Y = X + ((q - q⁻¹) * A - (q - q⁻¹) * B) := by
        calc Y = X + (Y - X) := by
                simp only [sub_eq_add_neg]; calc Y = (X + -X) + Y := by rw [add_neg_cancel, zero_add]
                  _ = X + (Y + -X) := by ac_rfl
          _ = X + ((q - q⁻¹) * A - (q - q⁻¹) * B) := by rw [h1']
      rw [hY, sub_mul, sub_mul]
      simp only [sub_eq_add_neg, neg_add', neg_neg']
      calc X + (q * A + -(q⁻¹ * A) + (-(q * B) + q⁻¹ * B)) + (q⁻¹ * A + q * B)
          = (q⁻¹ * A + -(q⁻¹ * A)) + (q * B + -(q * B)) + (X + (q * A + q⁻¹ * B)) := by ac_rfl
        _ = X + (q * A + q⁻¹ * B) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]
    commK := fun v => by
      dsimp only [casimirFun]
      rw [M.linK.1, M.linK.1, M.linK.2, M.linK.2, M.linK.2]
      have hKFE : M.opF (M.opE (M.opK v)) = M.opK (M.opF (M.opE v)) := by
        rw [mod_EK hq M v, M.linF.2, mod_KF_eq M (M.opE v)]
      rw [hKFE, M.rel_KKinv, M.rel_KinvK]
    commKinv := fun v => by
      dsimp only [casimirFun]
      rw [M.linKinv.1, M.linKinv.1, M.linKinv.2, M.linKinv.2, M.linKinv.2]
      have hKiFE : M.opF (M.opE (M.opKinv v)) = M.opKinv (M.opF (M.opE v)) := by
        rw [mod_EKinv M v, M.linF.2, mod_KinvF hq M (M.opE v)]
      rw [hKiFE, M.rel_KKinv, M.rel_KinvK] }

private lemma casimir_comm_hom {q : k} {m n : Nat}
    {M : UqMod k q m} {N : UqMod k q n} (f : UqHom M N) (v : Fin m → k) :
    f.toFun (casimirFun M v) = casimirFun N (f.toFun v) := by
  dsimp only [casimirFun]
  rw [f.lin.1, f.lin.1, f.lin.2, f.lin.2, f.lin.2,
      f.commF, f.commE, f.commK, f.commKinv]

private lemma casimir_irrep {q : k} (hq : IsGenericQ q) {d : Nat}
    (L : UqMod k q (d + 1)) (hL : IsIrrepMod d L) (v : Fin (d + 1) → k) :
    casimirFun L v = vSmul (casimirVal q d) v := by
  funext r
  dsimp only [casimirFun, vAdd, vSmul]
  rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
  dsimp only [irrepF, irrepE, irrepK, irrepKinv, casimirVal]
  have hFE : (if h : 0 < r.val then
        if h1 : r.val - 1 + 1 < d + 1 then
          qInt q (r.val - 1 + 1) * qInt q (d - (r.val - 1)) * v ⟨r.val - 1 + 1, h1⟩
        else 0
      else 0) = qInt q r.val * qInt q (d - r.val + 1) * v r := by
    by_cases h : 0 < r.val
    · have h1 : r.val - 1 + 1 < d + 1 := by omega
      rw [dif_pos h, dif_pos h1]
      have e1 : r.val - 1 + 1 = r.val := by omega
      have e2 : d - (r.val - 1) = d - r.val + 1 := by omega
      have efin : (⟨r.val - 1 + 1, h1⟩ : Fin (d + 1)) = r := Fin.ext e1
      rw [efin, e1, e2]
    · have hr0 : r.val = 0 := by omega
      rw [dif_neg h, hr0, qInt_zero, zero_mul, zero_mul]
  rw [hFE]
  have hterm : (q - q⁻¹) ^ 2 * (qInt q r.val * qInt q (d - r.val + 1)) =
      (q ^ (d + 1) + q⁻¹ ^ (d + 1)) -
      (q * qPow q ((d : Int) - 2 * (r.val : Int)) +
       q⁻¹ * qPow q (2 * (r.val : Int) - (d : Int))) := by
    have h1 : (q - q⁻¹) ^ 2 * (qInt q r.val * qInt q (d - r.val + 1)) =
        ((q - q⁻¹) * qInt q r.val) * ((q - q⁻¹) * qInt q (d - r.val + 1)) := by
      rw [pow_succ, pow_one]; ac_rfl
    rw [h1, qInt_mul_sub hq, qInt_mul_sub hq]
    have hq1 : ∀ a : Nat, q ^ a = qPow q (a : Int) := fun _ => rfl
    have hq2 : ∀ a : Nat, q⁻¹ ^ a = qPow q (-(a : Int)) := fun a => (qPow_neg_ofNat a).symm
    have hq_1 : q = qPow q 1 := (pow_one q).symm
    have hqi_1 : q⁻¹ = qPow q (-1) := (pow_one q⁻¹).symm
    rw [hq1 r.val, hq2 r.val, hq1 (d - r.val + 1), hq2 (d - r.val + 1),
        hq1 (d + 1), hq2 (d + 1)]
    calc (qPow q (r.val : Int) - qPow q (-(r.val : Int))) *
          (qPow q ((d - r.val + 1 : Nat) : Int) - qPow q (-((d - r.val + 1 : Nat) : Int)))
        = (qPow q ((r.val : Int) + ((d - r.val + 1 : Nat) : Int)) -
           qPow q ((r.val : Int) + -((d - r.val + 1 : Nat) : Int))) -
          (qPow q (-(r.val : Int) + ((d - r.val + 1 : Nat) : Int)) -
           qPow q (-(r.val : Int) + -((d - r.val + 1 : Nat) : Int))) := by
            rw [sub_mul, mul_sub, mul_sub]; simp only [← qPow_add hq.1]
      _ = (qPow q ((d + 1 : Nat) : Int) + qPow q (-((d + 1 : Nat) : Int))) -
          (qPow q ((1 : Int) + ((d : Int) - 2 * (r.val : Int))) +
           qPow q ((-1 : Int) + (2 * (r.val : Int) - (d : Int)))) := by
            have e1 : (r.val : Int) + ((d - r.val + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) := by omega
            have e2 : (r.val : Int) + -((d - r.val + 1 : Nat) : Int) = (-1 : Int) + (2 * (r.val : Int) - (d : Int)) := by omega
            have e3 : -(r.val : Int) + ((d - r.val + 1 : Nat) : Int) = (1 : Int) + ((d : Int) - 2 * (r.val : Int)) := by omega
            have e4 : -(r.val : Int) + -((d - r.val + 1 : Nat) : Int) = -((d + 1 : Nat) : Int) := by omega
            rw [e1, e2, e3, e4]
            simp only [sub_eq_add_neg, neg_add', neg_neg']
            let X1 := qPow q ((d + 1 : Nat) : Int)
            let X2 := qPow q (-((d + 1 : Nat) : Int))
            let Y1 := qPow q ((1 : Int) + ((d : Int) - 2 * (r.val : Int)))
            let Y2 := qPow q ((-1 : Int) + (2 * (r.val : Int) - (d : Int)))
            change X1 + -Y2 + (-Y1 + X2) = X1 + X2 + (-Y1 + -Y2)
            ac_rfl
      _ = _ := by
            rw [qPow_add hq.1 1, qPow_add hq.1 (-1), ← hq_1, ← hqi_1]
  calc (q - q⁻¹) ^ 2 * (qInt q r.val * qInt q (d - r.val + 1) * v r) +
        (q * (qPow q ((d : Int) - 2 * (r.val : Int)) * v r) +
         q⁻¹ * (qPow q (2 * (r.val : Int) - (d : Int)) * v r))
      = ((q - q⁻¹) ^ 2 * (qInt q r.val * qInt q (d - r.val + 1)) +
         (q * qPow q ((d : Int) - 2 * (r.val : Int)) +
          q⁻¹ * qPow q (2 * (r.val : Int) - (d : Int)))) * v r := by
        rw [add_mul, add_mul]; congr 1; ac_rfl; congr 1 <;> ac_rfl
    _ = (q ^ (d + 1) + q⁻¹ ^ (d + 1)) * v r := by
        rw [hterm]
        congr 1
        simp only [sub_eq_add_neg]
        let A := q ^ (d + 1) + q⁻¹ ^ (d + 1)
        let B := q * qPow q ((d : Int) - 2 * (r.val : Int)) +
                 q⁻¹ * qPow q (2 * (r.val : Int) - (d : Int))
        change A + -B + B = A
        rw [add_assoc, neg_add_cancel, add_zero]

private def iterF {q : k} {m : Nat} (M : UqMod k q m) : Nat → (Fin m → k) → (Fin m → k)
  | 0, v => v
  | r + 1, v => M.opF (iterF M r v)

private lemma iterF_K {q : k} {m : Nat} (M : UqMod k q m) (hq : q ≠ 0)
    (v : Fin m → k) (N : Int) (hK : M.opK v = vSmul (qPow q N) v) :
    ∀ r : Nat, M.opK (iterF M r v) = vSmul (qPow q (N - 2 * (r : Int))) (iterF M r v)
  | 0 => by
    have h0 : N - 2 * ((0 : Nat) : Int) = N := by omega
    rw [h0]; exact hK
  | r + 1 => by
    dsimp only [iterF]
    rw [mod_KF_eq M, iterF_K M hq v N hK r, M.linF.2, vSmul_smul]
    congr 1
    have hq2 : q⁻¹ ^ 2 = qPow q (-2) := (qPow_neg_ofNat 2).symm
    rw [hq2, ← qPow_add hq]
    congr 1; omega

private lemma iterF_Kinv {q : k} {m : Nat} (M : UqMod k q m) (hq : q ≠ 0)
    (v : Fin m → k) (N : Int) (hKi : M.opKinv v = vSmul (qPow q (-N)) v) :
    ∀ r : Nat, M.opKinv (iterF M r v) = vSmul (qPow q (2 * (r : Int) - N)) (iterF M r v)
  | 0 => by
    have h0 : 2 * ((0 : Nat) : Int) - N = -N := by omega
    rw [h0]; exact hKi
  | r + 1 => by
    dsimp only [iterF]
    rw [mod_KinvF hq M, iterF_Kinv M hq v N hKi r, M.linF.2, vSmul_smul]
    congr 1
    have hq2 : q ^ 2 = qPow q 2 := rfl
    rw [hq2, ← qPow_add hq]
    congr 1; omega

private lemma iterF_E {q : k} (hq : IsGenericQ q) {m : Nat} (M : UqMod k q m)
    (v : Fin m → k) (N : Int)
    (hE : M.opE v = vZero)
    (hK : M.opK v = vSmul (qPow q N) v)
    (hKi : M.opKinv v = vSmul (qPow q (-N)) v) :
    ∀ r : Nat,
      vSmul ((q - q⁻¹) ^ 2) (M.opE (iterF M (r + 1) v)) =
      vSmul ((qPow q ((r + 1 : Nat) : Int) - qPow q (-((r + 1 : Nat) : Int))) *
             (qPow q (N - (r : Int)) - qPow q ((r : Int) - N))) (iterF M r v)
  | 0 => by
    dsimp only [iterF]
    have h1 := M.rel_EF v
    rw [hE, lin_zero M.linF] at h1
    have hsub : vSub (M.opE (M.opF v)) vZero = M.opE (M.opF v) := by
      funext i; dsimp only [vSub, vZero]; rw [sub_eq_add_neg, neg_zero, add_zero]
    rw [hsub, hK, hKi] at h1
    rw [pow_succ, pow_one, ← vSmul_smul, h1]
    funext i; dsimp only [vSmul, vSub]
    have hq1 : qPow q ((1 : Nat) : Int) - qPow q (-((1 : Nat) : Int)) = q - q⁻¹ := by
      rw [qPow_ofNat, qPow_neg_ofNat, pow_one, pow_one]
    have hN0 : N - ((0 : Nat) : Int) = N := by omega
    have h0N : ((0 : Nat) : Int) - N = -N := by omega
    rw [hq1, hN0, h0N, ← sub_mul, mul_assoc]
  | r + 1 => by
    dsimp only [iterF]
    have hrel := M.rel_EF (iterF M (r + 1) v)
    have hK' := iterF_K M hq.1 v N hK (r + 1)
    have hKi' := iterF_Kinv M hq.1 v N hKi (r + 1)
    rw [hK', hKi'] at hrel
    have hih := congrArg M.opF (iterF_E hq M v N hE hK hKi r)
    rw [M.linF.2, M.linF.2] at hih
    -- (q-q⁻¹)² E(F(x)) = (q-q⁻¹)² F(E(x)) + (q-q⁻¹)(K x - K⁻¹ x)
    have hstep : vSmul ((q - q⁻¹) ^ 2) (M.opE (M.opF (iterF M (r + 1) v))) =
        vAdd (vSmul ((q - q⁻¹) ^ 2) (M.opF (M.opE (iterF M (r + 1) v))))
             (vSmul (q - q⁻¹) (vSub (vSmul (qPow q (N - 2 * ((r + 1 : Nat) : Int))) (iterF M (r + 1) v))
                                    (vSmul (qPow q (2 * ((r + 1 : Nat) : Int) - N)) (iterF M (r + 1) v)))) := by
      rw [← hrel, vSmul_smul, show (q - q⁻¹) * (q - q⁻¹) = (q - q⁻¹) ^ 2 by rw [pow_succ, pow_one]]
      funext i; dsimp only [vAdd, vSmul, vSub]
      rw [mul_sub]
      simp only [sub_eq_add_neg]
      let A := (q + -q⁻¹) ^ 2 * M.opE (M.opF (iterF M (r + 1) v)) i
      let B := (q + -q⁻¹) ^ 2 * M.opF (M.opE (iterF M (r + 1) v)) i
      change A = B + (A + -B)
      calc A = (B + -B) + A := by rw [add_neg_cancel, zero_add]
        _ = B + (A + -B) := by ac_rfl
    change vSmul ((q - q⁻¹) ^ 2) (M.opE (M.opF (iterF M (r + 1) v))) = _
    rw [hstep, hih]
    funext i; dsimp only [vAdd, vSmul, vSub]
    dsimp only [iterF]; rw [← sub_mul, ← mul_assoc, ← add_mul]
    congr 1
    -- Pure qPow identity:
    -- (q^{r+1} - q^{-r-1})(q^{N-r} - q^{r-N}) + (q - q⁻¹)(q^{N-2r-2} - q^{2r+2-N})
    -- = (q^{r+2} - q^{-r-2})(q^{N-r-1} - q^{r+1-N})
    have hq1 : q = qPow q 1 := (pow_one q).symm
    have hqm1 : q⁻¹ = qPow q (-1) := (pow_one q⁻¹).symm
    have hL : (q - q⁻¹) * (qPow q (N - 2 * ((r + 1 : Nat) : Int)) - qPow q (2 * ((r + 1 : Nat) : Int) - N)) =
        (qPow q (N - 2 * (r : Int) - 1) - qPow q (2 * (r : Int) - N + 3)) -
        (qPow q (N - 2 * (r : Int) - 3) - qPow q (2 * (r : Int) - N + 1)) := by
      calc (q - q⁻¹) * (qPow q (N - 2 * ((r + 1 : Nat) : Int)) - qPow q (2 * ((r + 1 : Nat) : Int) - N))
          = (qPow q 1 - qPow q (-1)) *
              (qPow q (N - 2 * ((r + 1 : Nat) : Int)) - qPow q (2 * ((r + 1 : Nat) : Int) - N)) := by
                rw [← hq1, ← hqm1]
        _ = (qPow q 1 * qPow q (N - 2 * ((r + 1 : Nat) : Int)) -
             qPow q 1 * qPow q (2 * ((r + 1 : Nat) : Int) - N)) -
            (qPow q (-1) * qPow q (N - 2 * ((r + 1 : Nat) : Int)) -
             qPow q (-1) * qPow q (2 * ((r + 1 : Nat) : Int) - N)) := by
                rw [sub_mul, mul_sub, mul_sub]
        _ = _ := by
                simp only [← qPow_add hq.1]
                have e1 : (1 : Int) + (N - 2 * ((r + 1 : Nat) : Int)) = N - 2 * (r : Int) - 1 := by omega
                have e2 : (1 : Int) + (2 * ((r + 1 : Nat) : Int) - N) = 2 * (r : Int) - N + 3 := by omega
                have e3 : (-1 : Int) + (N - 2 * ((r + 1 : Nat) : Int)) = N - 2 * (r : Int) - 3 := by omega
                have e4 : (-1 : Int) + (2 * ((r + 1 : Nat) : Int) - N) = 2 * (r : Int) - N + 1 := by omega
                rw [e1, e2, e3, e4]
    rw [hL, sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]
    simp only [← qPow_add hq.1]
    have a1 : ((r + 1 : Nat) : Int) + (N - (r : Int)) = N + 1 := by omega
    have a2 : ((r + 1 : Nat) : Int) + ((r : Int) - N) = 2 * (r : Int) - N + 1 := by omega
    have a3 : -((r + 1 : Nat) : Int) + (N - (r : Int)) = N - 2 * (r : Int) - 1 := by omega
    have a4 : -((r + 1 : Nat) : Int) + ((r : Int) - N) = -(N + 1) := by omega
    have b1 : ((r + 1 + 1 : Nat) : Int) + (N - ((r + 1 : Nat) : Int)) = N + 1 := by omega
    have b2 : ((r + 1 + 1 : Nat) : Int) + (((r + 1 : Nat) : Int) - N) = 2 * (r : Int) - N + 3 := by omega
    have b3 : -((r + 1 + 1 : Nat) : Int) + (N - ((r + 1 : Nat) : Int)) = N - 2 * (r : Int) - 3 := by omega
    have b4 : -((r + 1 + 1 : Nat) : Int) + (((r + 1 : Nat) : Int) - N) = -(N + 1) := by omega
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
    let A := qPow q (N + 1)
    let B := qPow q (2 * (r : Int) - N + 1)
    let C := qPow q (N - 2 * (r : Int) - 1)
    let D := qPow q (-(N + 1))
    let E := qPow q (2 * (r : Int) - N + 3)
    let G := qPow q (N - 2 * (r : Int) - 3)
    change (A - B - (C - D)) + (C - E - (G - B)) = A - E - (G - D)
    simp only [sub_eq_add_neg, neg_add', neg_neg']
    calc A + -B + (-C + D) + (C + -E + (-G + B))
        = (B + -B) + (C + -C) + (A + -E + (-G + D)) := by ac_rfl
      _ = A + -E + (-G + D) := by rw [add_neg_cancel, add_neg_cancel, zero_add, zero_add]


private lemma iterF_nilpotent_tensor {q : k} {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (v : Fin ((d + 1) * (d + 1)) → k) :
    iterF L2 (2 * d + 1) v = vZero := by
  have hsupp : ∀ (n : Nat) (r s : Fin (d + 1)),
      r.val + s.val < n → iterF L2 n v (flatIdx r s) = 0 := by
    intro n
    induction n with
    | zero => intro r s h; omega
    | succ n ih =>
      intro r s hlt
      dsimp only [iterF]
      rw [hL2.2.1]
      dsimp only [tensorF, vAdd, tensorOp]
      rw [actLeft_flatIdx, actLeft_flatIdx, hLd.2.1, hLd.2.2.2]
      dsimp only [irrepF, irrepKinv]
      have h1 : (if h : 0 < r.val then iterF L2 n v (flatIdx ⟨r.val - 1, by omega⟩ s) else 0) = 0 := by
        by_cases hr : 0 < r.val
        · rw [dif_pos hr]
          exact ih ⟨r.val - 1, by omega⟩ s (by dsimp only; omega)
        · rw [dif_neg hr]
      have h2 : actRight (irrepF d) (iterF L2 n v) (flatIdx r s) = 0 := by
        rw [actRight_flatIdx]
        dsimp only [irrepF]
        by_cases hs : 0 < s.val
        · rw [dif_pos hs]
          exact ih r ⟨s.val - 1, by omega⟩ (by dsimp only; omega)
        · rw [dif_neg hs]
      rw [h1, h2, mul_zero, add_zero]
  funext p
  have hd : 0 < d + 1 := Nat.succ_pos d
  rw [← flatIdx_div_mod_eq p hd]
  let r : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
  let s : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd⟩
  exact hsupp (2 * d + 1) r s (by omega)

private lemma iterF_vanish_of_hw {q : k} (hq : IsGenericQ q) {m : Nat} (M : UqMod k q m)
    (v : Fin m → k) (N : Nat) (Mnil : Nat)
    (hE : M.opE v = vZero)
    (hK : M.opK v = vSmul (qPow q (N : Int)) v)
    (hKi : M.opKinv v = vSmul (qPow q (-(N : Int))) v)
    (hnil : ∀ w, iterF M Mnil w = vZero) :
    iterF M (N + 1) v = vZero := by
  let w := iterF M (N + 1) v
  have hEw : M.opE w = vZero := by
    have h := iterF_E hq M v (N : Int) hE hK hKi N
    have hz : (N : Int) - (N : Int) = 0 := by omega
    rw [hz, qPow_zero, sub_self, mul_zero] at h
    funext i
    have hi := congrFun h i
    dsimp only [vSmul, vZero] at hi ⊢
    rw [zero_mul] at hi
    rcases mul_eq_zero' hi with hq2 | he
    · exfalso; exact pow_ne_zero' (q_sub_inv_ne_zero hq) 2 hq2
    · exact he
  have hKw : M.opK w = vSmul (qPow q (-((N + 2 : Nat) : Int))) w := by
    have h := iterF_K M hq.1 v (N : Int) hK (N + 1)
    have he : (N : Int) - 2 * ((N + 1 : Nat) : Int) = -((N + 2 : Nat) : Int) := by omega
    rw [he] at h; exact h
  have hKiw : M.opKinv w = vSmul (qPow q (-(-((N + 2 : Nat) : Int)))) w := by
    have h := iterF_Kinv M hq.1 v (N : Int) hKi (N + 1)
    have he : 2 * ((N + 1 : Nat) : Int) - (N : Int) = -(-((N + 2 : Nat) : Int)) := by omega
    rw [he] at h; exact h
  -- Backward induction from r = Mnil down to 0: iterF M r w = vZero
  suffices hback : ∀ t : Nat, t ≤ Mnil → iterF M (Mnil - t) w = vZero by
    have h0 := hback Mnil (Nat.le_refl Mnil)
    rw [Nat.sub_self] at h0; exact h0
  intro t
  induction t with
  | zero => intro _; rw [Nat.sub_zero]; exact hnil w
  | succ t ih =>
    intro hle
    have hnext : iterF M (Mnil - t) w = vZero := ih (by omega)
    let r := Mnil - (t + 1)
    have hr1 : r + 1 = Mnil - t := by dsimp only [r]; omega
    have hEstep := iterF_E hq M w (-((N + 2 : Nat) : Int)) hEw hKw hKiw r
    rw [hr1, hnext, lin_zero M.linE] at hEstep
    -- Scalar is (q^{r+1} - q^{-(r+1)}) * (q^{-(N+2+r)} - q^{N+2+r}) ≠ 0
    have hsc1 : qPow q ((r + 1 : Nat) : Int) - qPow q (-((r + 1 : Nat) : Int)) ≠ 0 := by
      rw [qPow_ofNat, qPow_neg_ofNat, ← qInt_mul_sub hq]
      intro h0
      rcases mul_eq_zero' h0 with h1 | h2
      · exact q_sub_inv_ne_zero hq h1
      · exact qInt_ne_zero hq (by omega) h2
    have hsc2 : qPow q (-((N + 2 : Nat) : Int) - (r : Int)) -
        qPow q ((r : Int) - -((N + 2 : Nat) : Int)) ≠ 0 := by
      have e1 : -((N + 2 : Nat) : Int) - (r : Int) = -((N + 2 + r : Nat) : Int) := by omega
      have e2 : (r : Int) - -((N + 2 : Nat) : Int) = ((N + 2 + r : Nat) : Int) := by omega
      rw [e1, e2, qPow_ofNat, qPow_neg_ofNat]
      intro h0
      have heq := sub_eq_zero' h0
      have hsub : q ^ (N + 2 + r) - q⁻¹ ^ (N + 2 + r) = 0 := by rw [heq, sub_self]
      rw [← qInt_mul_sub hq] at hsub
      rcases mul_eq_zero' hsub with h1 | h2
      · exact q_sub_inv_ne_zero hq h1
      · exact qInt_ne_zero hq (by omega) h2
    funext i
    have hi := congrFun hEstep i
    dsimp only [vSmul, vZero] at hi ⊢
    rw [mul_zero] at hi
    rcases mul_eq_zero' hi.symm with hsc | hv
    · exfalso; rcases mul_eq_zero' hsc with h1 | h2
      · rw [← hr1] at h1; exact hsc1 h1
      · exact hsc2 h2
    · exact hv

private def hwCoeff (q : k) (d m : Nat) : Nat → k
  | 0 => 1
  | r + 1 =>
    -(qPow q (2 * ((m - r - 1 : Nat) : Int) - (d : Int)) *
      (qInt q (m - r) * qInt q (d - m + r + 1)) *
      (qInt q (r + 1) * qInt q (d - r))⁻¹) *
    hwCoeff q d m r

private def hwVec (q : k) (d : Nat) (j : Fin (d + 1)) : Fin ((d + 1) * (d + 1)) → k :=
  fun p =>
    let r := p.val / (d + 1)
    let s := p.val % (d + 1)
    if r + s = d - j.val then hwCoeff q d (d - j.val) r else 0

private lemma hwVec_flatIdx (q : k) (d : Nat) (j : Fin (d + 1)) (r s : Fin (d + 1)) :
    hwVec q d j (flatIdx r s) =
    if r.val + s.val = d - j.val then hwCoeff q d (d - j.val) r.val else 0 := by
  dsimp only [hwVec]
  obtain ⟨hd, hm⟩ := flatIdx_div_mod r s
  rw [hd, hm]

private lemma hwVec_E {q : k} (hq : IsGenericQ q) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (j : Fin (d + 1)) :
    L2.opE (hwVec q d j) = vZero := by
  funext p
  have hd : 0 < d + 1 := Nat.succ_pos d
  rw [← flatIdx_div_mod_eq p hd]
  let r : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
  let s : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd⟩
  rw [hL2.1]
  dsimp only [tensorE, vAdd, tensorOp, vZero]
  rw [actLeft_flatIdx, actRight_flatIdx, hLd.1]
  dsimp only [irrepE]
  let m := d - j.val
  by_cases hsum : r.val + s.val + 1 = m
  · have hr1 : r.val + 1 < d + 1 := by omega
    have hs1 : s.val + 1 < d + 1 := by omega
    rw [dif_pos hr1, dif_pos hs1]
    rw [actRight_flatIdx, hLd.2.2.1]
    dsimp only [irrepK]
    rw [hwVec_flatIdx, hwVec_flatIdx]
    have h1 : (⟨r.val + 1, hr1⟩ : Fin (d + 1)).val + s.val = d - j.val := by dsimp only; omega
    have h2 : r.val + (⟨s.val + 1, hs1⟩ : Fin (d + 1)).val = d - j.val := by dsimp only; omega
    rw [if_pos h1, if_pos h2]
    dsimp only [hwCoeff]
    have hs_eq : s.val = m - r.val - 1 := by omega
    have hs1_eq : s.val + 1 = m - r.val := by omega
    have hds_eq : d - s.val = d - m + r.val + 1 := by omega
    have hqcancel : qPow q ((d : Int) - 2 * (s.val : Int)) *
        qPow q (2 * ((m - r.val - 1 : Nat) : Int) - (d : Int)) = 1 := by
      rw [← qPow_add hq.1]
      have hz : ((d : Int) - 2 * (s.val : Int)) + (2 * ((m - r.val - 1 : Nat) : Int) - (d : Int)) = 0 := by omega
      rw [hz, qPow_zero]
    have hqicancel : (qInt q (r.val + 1) * qInt q (d - r.val)) *
        (qInt q (r.val + 1) * qInt q (d - r.val))⁻¹ = 1 := by
      apply mul_inv_cancel₀
      intro h0
      rcases mul_eq_zero' h0 with ha | hb
      · exact qInt_ne_zero hq (by omega) ha
      · exact qInt_ne_zero hq (by omega) hb
    have hterm1 : qInt q (r.val + 1) * qInt q (d - r.val) *
        (qPow q ((d : Int) - 2 * (s.val : Int)) *
          (-(qPow q (2 * ((m - r.val - 1 : Nat) : Int) - (d : Int)) *
            (qInt q (m - r.val) * qInt q (d - m + r.val + 1)) *
            (qInt q (r.val + 1) * qInt q (d - r.val))⁻¹) * hwCoeff q d m r.val)) =
        -(qInt q (m - r.val) * qInt q (d - m + r.val + 1) * hwCoeff q d m r.val) := by
      rw [neg_mul, mul_neg, mul_neg]
      congr 1
      calc qInt q (r.val + 1) * qInt q (d - r.val) *
            (qPow q ((d : Int) - 2 * (s.val : Int)) *
              (qPow q (2 * ((m - r.val - 1 : Nat) : Int) - (d : Int)) *
                (qInt q (m - r.val) * qInt q (d - m + r.val + 1)) *
                (qInt q (r.val + 1) * qInt q (d - r.val))⁻¹ * hwCoeff q d m r.val))
          = (qPow q ((d : Int) - 2 * (s.val : Int)) *
              qPow q (2 * ((m - r.val - 1 : Nat) : Int) - (d : Int))) *
            ((qInt q (r.val + 1) * qInt q (d - r.val)) *
              (qInt q (r.val + 1) * qInt q (d - r.val))⁻¹) *
            (qInt q (m - r.val) * qInt q (d - m + r.val + 1) * hwCoeff q d m r.val) := by ac_rfl
        _ = 1 * 1 * (qInt q (m - r.val) * qInt q (d - m + r.val + 1) * hwCoeff q d m r.val) := by
            rw [hqcancel, hqicancel]
        _ = qInt q (m - r.val) * qInt q (d - m + r.val + 1) * hwCoeff q d m r.val := by
            rw [mul_one, one_mul]
    rw [hterm1, hs1_eq, hds_eq, neg_add_cancel]
  · have h1 : (if h : r.val + 1 < d + 1 then
        qInt q (r.val + 1) * qInt q (d - r.val) *
          actRight Ld.opK (hwVec q d j) (flatIdx ⟨r.val + 1, h⟩ s) else 0) = 0 := by
      by_cases hr1 : r.val + 1 < d + 1
      · rw [dif_pos hr1, actRight_flatIdx, hLd.2.2.1]
        dsimp only [irrepK]
        rw [hwVec_flatIdx]
        have hne : ¬ ((⟨r.val + 1, hr1⟩ : Fin (d + 1)).val + s.val = d - j.val) := by
          dsimp only; omega
        rw [if_neg hne, mul_zero, mul_zero]
      · rw [dif_neg hr1]
    have h2 : (if h : s.val + 1 < d + 1 then
        qInt q (s.val + 1) * qInt q (d - s.val) *
          hwVec q d j (flatIdx r ⟨s.val + 1, h⟩) else 0) = 0 := by
      by_cases hs1 : s.val + 1 < d + 1
      · rw [dif_pos hs1, hwVec_flatIdx]
        have hne : ¬ (r.val + (⟨s.val + 1, hs1⟩ : Fin (d + 1)).val = d - j.val) := by
          dsimp only; omega
        rw [if_neg hne, mul_zero]
      · rw [dif_neg hs1]
    rw [h1, h2, add_zero]

private lemma hwVec_K {q : k} (hq : q ≠ 0) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (j : Fin (d + 1)) :
    L2.opK (hwVec q d j) = vSmul (qPow q ((2 * j.val : Nat) : Int)) (hwVec q d j) := by
  funext p
  have hd : 0 < d + 1 := Nat.succ_pos d
  rw [← flatIdx_div_mod_eq p hd]
  let r : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
  let s : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd⟩
  rw [hL2.2.2.1]
  dsimp only [tensorK, tensorOp, vSmul]
  rw [actLeft_flatIdx, hLd.2.2.1]
  dsimp only [irrepK]
  rw [actRight_flatIdx]
  dsimp only [irrepK]
  rw [hwVec_flatIdx]
  by_cases hsum : r.val + s.val = d - j.val
  · rw [if_pos hsum, ← mul_assoc, ← qPow_add hq]
    have he : ((d : Int) - 2 * (r.val : Int)) + ((d : Int) - 2 * (s.val : Int)) = ((2 * j.val : Nat) : Int) := by omega
    rw [he]
  · rw [if_neg hsum, mul_zero, mul_zero, mul_zero]

private lemma hwVec_Kinv {q : k} (hq : q ≠ 0) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (j : Fin (d + 1)) :
    L2.opKinv (hwVec q d j) = vSmul (qPow q (-((2 * j.val : Nat) : Int))) (hwVec q d j) := by
  have hK := congrArg L2.opKinv (hwVec_K hq hLd hL2 j)
  rw [L2.rel_KinvK, L2.linKinv.2] at hK
  have h1 := congrArg (vSmul (qPow q (-((2 * j.val : Nat) : Int)))) hK
  rw [vSmul_smul, ← qPow_add hq] at h1
  have hz : -((2 * j.val : Nat) : Int) + ((2 * j.val : Nat) : Int) = 0 := by omega
  rw [hz, qPow_zero, vSmul_one] at h1
  exact h1.symm

private def cgEmb {q : k} (hq : IsGenericQ q) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (j : Fin (d + 1)) :
    UqHom (mkIrrepMod hq (2 * j.val)) L2 :=
  let toF : (Fin (2 * j.val + 1) → k) → (Fin ((d + 1) * (d + 1)) → k) :=
    fun v => vFinSum (fun r : Fin (2 * j.val + 1) => vSmul (v r) (iterF L2 r.val (hwVec q d j)))
  have hlin : IsKLinear toF := by
    refine ⟨fun u v => ?_, fun c v => ?_⟩
    · funext p; dsimp only [toF, vFinSum, vAdd, vSmul]
      rw [← finSum_add]; apply finSum_congr; intro r; exact add_mul _ _ _
    · funext p; dsimp only [toF, vFinSum, vSmul]
      rw [← finSum_mul_left]; apply finSum_congr; intro r; ac_rfl
  have hbasis : ∀ r : Fin (2 * j.val + 1), toF (vBasis r) = iterF L2 r.val (hwVec q d j) := by
    intro r; funext p; dsimp only [toF, vFinSum, vSmul, vBasis]
    rw [finSum_congr (g := fun s : Fin (2 * j.val + 1) =>
      if r = s then iterF L2 r.val (hwVec q d j) p else 0)]
    · exact finSum_ite_eq r _
    · intro s; by_cases hs : r = s
      · subst hs; simp only [↓reduceIte, one_mul]
      · have hs' : s ≠ r := fun h => hs h.symm
        simp only [hs, hs', ↓reduceIte, zero_mul]
  have hE0 := hwVec_E hq hLd hL2 j
  have hK0 := hwVec_K hq.1 hLd hL2 j
  have hKi0 := hwVec_Kinv hq.1 hLd hL2 j
  { toFun := toF
    lin := hlin
    commE := lin_eq_of_basis (comp_lin (irrepE_lin q (2 * j.val)) hlin) (comp_lin hlin L2.linE) (by
      intro r
      rw [hbasis r]
      cases hr : r.val with
      | zero =>
        have hr0 : r = 0 := Fin.ext hr
        dsimp only [mkIrrepMod]; rw [hr0, irrepE_basis_zero, lin_zero hlin]
        exact hE0.symm
      | succ r' =>
        have hr_lt : r' < 2 * j.val + 1 := by omega
        have hEr : irrepE q (2 * j.val) (vBasis r) =
            vSmul (qInt q (r' + 1) * qInt q (2 * j.val - r')) (vBasis ⟨r', hr_lt⟩) := by
          funext s; dsimp only [irrepE, vSmul, vBasis]
          by_cases hs : s.val + 1 < 2 * j.val + 1
          · rw [dif_pos hs]
            by_cases heq : (⟨s.val + 1, hs⟩ : Fin (2 * j.val + 1)) = r
            · have hs' : s = ⟨r', hr_lt⟩ := by
                apply Fin.ext; have hv := congrArg Fin.val heq; dsimp only at hv ⊢; omega
              rw [if_pos heq, if_pos hs', mul_one, mul_one]
              have hsv : s.val = r' := by have := congrArg Fin.val hs'; exact this
              rw [hsv]
            · have hs' : s ≠ ⟨r', hr_lt⟩ := by
                intro h; apply heq; apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
              rw [if_neg heq, if_neg hs', mul_zero, mul_zero]
          · rw [dif_neg hs]
            have hs' : s ≠ ⟨r', hr_lt⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
            rw [if_neg hs', mul_zero]
        dsimp only [mkIrrepMod]; rw [hEr, hlin.2, hbasis ⟨r', hr_lt⟩]
        dsimp only
        have hEstep := iterF_E hq L2 (hwVec q d j) ((2 * j.val : Nat) : Int) hE0 hK0 hKi0 r'
        have hqmul : (qPow q ((r' + 1 : Nat) : Int) - qPow q (-((r' + 1 : Nat) : Int))) *
            (qPow q (((2 * j.val : Nat) : Int) - (r' : Int)) -
             qPow q ((r' : Int) - ((2 * j.val : Nat) : Int))) =
            (q - q⁻¹) ^ 2 * (qInt q (r' + 1) * qInt q (2 * j.val - r')) := by
          have e1 : ((2 * j.val : Nat) : Int) - (r' : Int) = ((2 * j.val - r' : Nat) : Int) := by omega
          have e2 : (r' : Int) - ((2 * j.val : Nat) : Int) = -((2 * j.val - r' : Nat) : Int) := by omega
          rw [e1, e2, qPow_ofNat, qPow_neg_ofNat, qPow_ofNat, qPow_neg_ofNat,
              ← qInt_mul_sub hq, ← qInt_mul_sub hq, pow_succ, pow_one]
          ac_rfl
        rw [hqmul] at hEstep
        funext p
        have hp := congrFun hEstep p
        dsimp only [vSmul] at hp ⊢
        apply mul_left_cancel₀' (pow_ne_zero' (q_sub_inv_ne_zero hq) 2)
        rw [← mul_assoc, ← hp] )
    commF := lin_eq_of_basis (comp_lin (irrepF_lin (2 * j.val)) hlin) (comp_lin hlin L2.linF) (by
      intro r
      rw [hbasis r]
      by_cases hr : r.val + 1 < 2 * j.val + 1
      · dsimp only [mkIrrepMod]; rw [irrepF_basis r hr, hbasis ⟨r.val + 1, hr⟩]; rfl
      · have hreq : r.val = 2 * j.val := by omega
        have hFr0 : irrepF (k := k) (2 * j.val) (vBasis r) = vZero := by
          funext s; dsimp only [irrepF, vBasis, vZero]
          by_cases hs : 0 < s.val
          · rw [dif_pos hs]
            have hne : (⟨s.val - 1, by omega⟩ : Fin (2 * j.val + 1)) ≠ r := by
              intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
            rw [if_neg hne]
          · rw [dif_neg hs]
        dsimp only [mkIrrepMod]; rw [hFr0, lin_zero hlin]
        have hvan := iterF_vanish_of_hw hq L2 (hwVec q d j) (2 * j.val) (2 * d + 1)
          hE0 hK0 hKi0 (iterF_nilpotent_tensor hLd hL2)
        have hstep : L2.opF (iterF L2 r.val (hwVec q d j)) = iterF L2 (2 * j.val + 1) (hwVec q d j) := by
          rw [hreq]; rfl
        rw [hstep, hvan] )
    commK := lin_eq_of_basis (comp_lin (irrepK_lin q (2 * j.val)) hlin) (comp_lin hlin L2.linK) (by
      intro r
      dsimp only [mkIrrepMod]; rw [irrepK_basis, hlin.2, hbasis r, iterF_K L2 hq.1 _ _ hK0 r.val] )
    commKinv := lin_eq_of_basis (comp_lin (irrepKinv_lin q (2 * j.val)) hlin) (comp_lin hlin L2.linKinv) (by
      intro r
      have hKib : irrepKinv q (2 * j.val) (vBasis r) =
          vSmul (qPow q (2 * (r.val : Int) - ((2 * j.val : Nat) : Int))) (vBasis r) := by
        funext s; dsimp only [irrepKinv, vSmul, vBasis]
        by_cases h : s = r
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, mul_zero]
      dsimp only [mkIrrepMod]; rw [hKib, hlin.2, hbasis r, iterF_Kinv L2 hq.1 _ _ hKi0 r.val] ) }


private lemma cgEmb_basis {q : k} (hq : IsGenericQ q) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) (j : Fin (d + 1))
    (r : Fin (2 * j.val + 1)) :
    (cgEmb hq hLd hL2 j).toFun (vBasis r) = iterF L2 r.val (hwVec q d j) := by
  funext p
  dsimp only [cgEmb, vFinSum, vSmul, vBasis]
  rw [finSum_congr (g := fun s : Fin (2 * j.val + 1) =>
    if r = s then iterF L2 r.val (hwVec q d j) p else 0)]
  · exact finSum_ite_eq r _
  · intro s; by_cases hs : r = s
    · subst hs; simp only [↓reduceIte, one_mul]
    · have hs' : s ≠ r := fun h => hs h.symm
      simp only [hs, hs', ↓reduceIte, zero_mul]

private lemma hwVec_ne_zero (q : k) (d : Nat) (j : Fin (d + 1)) :
    hwVec q d j (flatIdx (0 : Fin (d + 1)) ⟨d - j.val, by omega⟩) = 1 := by
  rw [hwVec_flatIdx]
  have hsum : (0 : Fin (d + 1)).val + (⟨d - j.val, by omega⟩ : Fin (d + 1)).val = d - j.val := by
    simp only [Fin.val_zero, Nat.zero_add]
  rw [if_pos hsum]
  rfl

private def iterE {q : k} {m : Nat} (M : UqMod k q m) : Nat → (Fin m → k) → (Fin m → k)
  | 0, v => v
  | r + 1, v => M.opE (iterE M r v)

private lemma hom_iterE {q : k} {m n : Nat} {M : UqMod k q m} {N : UqMod k q n}
    (f : UqHom M N) : ∀ (r : Nat) (v : Fin m → k),
      f.toFun (iterE M r v) = iterE N r (f.toFun v)
  | 0, _ => rfl
  | r + 1, v => by dsimp only [iterE]; rw [f.commE, hom_iterE f r v]

private lemma iterE_zero {q : k} {m : Nat} (M : UqMod k q m) :
    ∀ r : Nat, iterE M r vZero = vZero
  | 0 => rfl
  | r + 1 => by dsimp only [iterE]; rw [iterE_zero M r, lin_zero M.linE]

private lemma irrep_iterE_coeff {q : k} (hq : IsGenericQ q) (m : Nat) :
    ∀ (t : Nat) (v : Fin (m + 1) → k) (r : Fin (m + 1)) (hlt : r.val + t < m + 1),
      ∃ c : k, c ≠ 0 ∧
        iterE (mkIrrepMod hq m) t v r = c * v ⟨r.val + t, hlt⟩
  | 0, v, r, hlt => ⟨1, one_ne_zero', by
      dsimp only [iterE]
      have hfin : (⟨r.val + 0, hlt⟩ : Fin (m + 1)) = r := Fin.ext (Nat.add_zero r.val)
      rw [hfin, one_mul]⟩
  | t + 1, v, r, hlt => by
    have hr1 : r.val + 1 < m + 1 := by omega
    obtain ⟨c, hc, hih⟩ := irrep_iterE_coeff hq m t v ⟨r.val + 1, hr1⟩ (by dsimp only; omega)
    refine ⟨qInt q (r.val + 1) * qInt q (m - r.val) * c, ?_, ?_⟩
    · intro h0
      rcases mul_eq_zero' h0 with h12 | h3
      · rcases mul_eq_zero' h12 with h1 | h2
        · exact qInt_ne_zero hq (by omega) h1
        · exact qInt_ne_zero hq (by omega) h2
      · exact hc h3
    · change irrepE q m (iterE (mkIrrepMod hq m) t v) r = _
      dsimp only [irrepE]
      rw [dif_pos hr1, hih, ← mul_assoc]
      congr 1; exact congrArg v (Fin.ext (by dsimp only; omega))

private lemma irrep_hom_inj {q : k} (hq : IsGenericQ q) {m n : Nat}
    {N : UqMod k q n} (f : UqHom (mkIrrepMod hq m) N)
    (h0ne : f.toFun (vBasis 0) ≠ vZero) :
    ∀ v : Fin (m + 1) → k, f.toFun v = vZero → v = vZero := by
  intro v hv
  -- Backward induction: prove ∀ t ≤ m, v ⟨m - t, _⟩ = 0
  suffices hback : ∀ (t : Nat) (ht : t ≤ m), v ⟨m - t, by omega⟩ = 0 by
    funext r
    have h := hback (m - r.val) (by omega)
    have hr : (⟨m - (m - r.val), by omega⟩ : Fin (m + 1)) = r := by
      apply Fin.ext; dsimp only; omega
    rw [hr] at h; exact h
  -- Strong induction: prove ∀ t, t ≤ m → v ⟨m - t, _⟩ = 0
  have hstrong : ∀ t : Nat, (∀ t' : Nat, t' < t → t' ≤ m → v ⟨m - t', by omega⟩ = 0) →
      t ≤ m → v ⟨m - t, by omega⟩ = 0 := by
    intro t ih ht
    let k0 := m - t
    have hE : iterE (mkIrrepMod hq m) k0 v = vSmul (iterE (mkIrrepMod hq m) k0 v 0) (vBasis 0) := by
      funext r
      dsimp only [vSmul, vBasis]
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, mul_one]
      · simp only [hr, ↓reduceIte, mul_zero]
        have hrpos : 0 < r.val := by
          cases h : r.val with
          | zero => exfalso; exact hr (Fin.ext h)
          | succ _ => exact Nat.succ_pos _
        by_cases hlt : r.val + k0 < m + 1
        · obtain ⟨c, _, hc⟩ := irrep_iterE_coeff hq m k0 v r hlt
          rw [hc]
          have ht' : m - (r.val + k0) < t := by dsimp only [k0]; omega
          have hv0 := ih (m - (r.val + k0)) ht' (by omega)
          have hfin : (⟨m - (m - (r.val + k0)), by omega⟩ : Fin (m + 1)) = ⟨r.val + k0, hlt⟩ := by
            apply Fin.ext; dsimp only; omega
          rw [hfin] at hv0
          rw [hv0, mul_zero]
        · have hzero : ∀ (s : Nat) (w : Fin (m + 1) → k) (idx : Fin (m + 1)),
              m + 1 ≤ idx.val + s → iterE (mkIrrepMod hq m) s w idx = 0 := by
            intro s; induction s with
            | zero => intro w idx h; omega
            | succ s ihs =>
              intro w idx h
              change irrepE q m (iterE (mkIrrepMod hq m) s w) idx = 0
              dsimp only [irrepE]
              by_cases h1 : idx.val + 1 < m + 1
              · rw [dif_pos h1, ihs w ⟨idx.val + 1, h1⟩ (by dsimp only; omega), mul_zero]
              · rw [dif_neg h1]
          exact hzero k0 v r (by omega)
    have hfE : f.toFun (iterE (mkIrrepMod hq m) k0 v) = vZero := by
      rw [hom_iterE f k0 v, hv, iterE_zero]
    rw [hE, f.lin.2] at hfE
    obtain ⟨c, hc, hcoeff⟩ := irrep_iterE_coeff hq m k0 v 0 (by simp only [Fin.val_zero]; dsimp only [k0]; omega)
    have hsc0 : iterE (mkIrrepMod hq m) k0 v 0 = 0 := by
      by_cases hs : iterE (mkIrrepMod hq m) k0 v 0 = 0
      · exact hs
      · exfalso; apply h0ne; funext i
        have hi := congrFun hfE i
        dsimp only [vSmul, vZero] at hi ⊢
        rcases mul_eq_zero' hi with h1 | h2
        · exact absurd h1 hs
        · exact h2
    rw [hsc0] at hcoeff
    rcases mul_eq_zero' hcoeff.symm with h1 | h2
    · exact absurd h1 hc
    · have hfin : (⟨(0 : Fin (m + 1)).val + k0, by simp only [Fin.val_zero]; dsimp only [k0]; omega⟩ : Fin (m + 1)) =
          ⟨m - t, by omega⟩ := by apply Fin.ext; simp only [Fin.val_zero, Nat.zero_add]; rfl
      rw [hfin] at h2; exact h2
  exact fun t => Nat.strongRecOn t hstrong

private lemma uqFinSum_apply {q : k} {m n r : Nat} {M : UqMod k q m} {N : UqMod k q n}
    (f : Fin r → UqHom M N) (v : Fin m → k) :
    (uqFinSum f).toFun v = vFinSum (fun i => (f i).toFun v) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    dsimp only [uqFinSum, uqAdd, vAdd, vFinSum, finSum]
    rw [ih (fun i => f i.succ)]
    rfl

private def finProdK : ∀ {t : Nat}, (Fin t → k) → k
  | 0, _ => 1
  | t + 1, g => g 0 * finProdK (fun i : Fin t => g i.succ)

private lemma finProdK_one {t : Nat} (g : Fin t → k) (hg : ∀ i, g i = 1) :
    finProdK g = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [finProdK]
    rw [hg 0, one_mul]
    exact ih (fun i => g i.succ) (fun i => hg i.succ)

private lemma finProdK_zero {t : Nat} (g : Fin t → k) (i0 : Fin t) (hi0 : g i0 = 0) :
    finProdK g = 0 := by
  induction t with
  | zero => exact Fin.elim0 i0
  | succ t ih =>
    dsimp only [finProdK]
    cases i0 using Fin.cases with
    | zero => rw [hi0, zero_mul]
    | succ i' => rw [ih (fun i => g i.succ) i' hi0, mul_zero]

private lemma uqFinProd_eigen {q : k} {m r : Nat} {M : UqMod k q m}
    (f : Fin r → UqEnd M) (sc : Fin r → k) (v : Fin m → k)
    (heig : ∀ i : Fin r, (f i).toFun v = vSmul (sc i) v) :
    (uqFinProd f).toFun v = vSmul (finProdK sc) v := by
  induction r with
  | zero =>
    dsimp only [uqFinProd, uqId, finProdK]; exact (vSmul_one v).symm
  | succ r ih =>
    dsimp only [uqFinProd, uqComp, finProdK]
    rw [ih (fun i => f i.succ) (fun i => sc i.succ) (fun i => heig i.succ)]
    rw [(f 0).lin.2, heig 0, vSmul_smul, mul_comm]

private def lagrangeProj {q : k} (hq : IsGenericQ q) {d : Nat}
    {L2 : UqMod k q ((d + 1) * (d + 1))} (j : Fin (d + 1)) : UqEnd L2 :=
  let C := casimirEnd hq.1 L2
  uqFinProd (fun i : Fin (d + 1) =>
    if i = j then
      uqId L2
    else
      uqSmul (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹
        (uqAdd C (uqSmul (- casimirVal q (2 * i.val)) (uqId L2))))

private lemma lagrangeProj_on_cg {q : k} (hq : IsGenericQ q) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2)
    (j r : Fin (d + 1)) (v : Fin (2 * r.val + 1) → k) :
    (lagrangeProj hq (L2 := L2) j).toFun ((cgEmb hq hLd hL2 r).toFun v) =
    if j = r then (cgEmb hq hLd hL2 r).toFun v else vZero := by
  let w := (cgEmb hq hLd hL2 r).toFun v
  have hCw : (casimirEnd hq.1 L2).toFun w = vSmul (casimirVal q (2 * r.val)) w := by
    dsimp only [casimirEnd, w]
    rw [← casimir_comm_hom (cgEmb hq hLd hL2 r) v]
    have hL : IsIrrepMod (2 * r.val) (mkIrrepMod hq (2 * r.val)) := ⟨rfl, rfl, rfl, rfl⟩
    rw [casimir_irrep hq (mkIrrepMod hq (2 * r.val)) hL v, (cgEmb hq hLd hL2 r).lin.2]
  have heig : ∀ i : Fin (d + 1),
      (if i = j then uqId L2
       else uqSmul (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹
         (uqAdd (casimirEnd hq.1 L2) (uqSmul (- casimirVal q (2 * i.val)) (uqId L2)))).toFun w =
      vSmul (if i = j then 1
             else (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹ *
                  (casimirVal q (2 * r.val) - casimirVal q (2 * i.val))) w := by
    intro i
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]; dsimp only [uqId]; exact (vSmul_one w).symm
    · rw [if_neg hij, if_neg hij]
      dsimp only [uqSmul, uqAdd, uqId]
      rw [hCw]
      funext p; dsimp only [vSmul, vAdd]
      rw [← add_mul, ← sub_eq_add_neg, mul_assoc]
  dsimp only [lagrangeProj]
  rw [uqFinProd_eigen _ _ w heig]
  -- Evaluate the scalar product
  let sc : Fin (d + 1) → k := fun i =>
    if i = j then 1
    else (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹ *
         (casimirVal q (2 * r.val) - casimirVal q (2 * i.val))
  by_cases hjr : j = r
  · rw [if_pos hjr]
    have hall1 : ∀ i : Fin (d + 1), sc i = 1 := by
      intro i; dsimp only [sc]
      by_cases hij : i = j
      · rw [if_pos hij]
      · rw [if_neg hij, ← hjr]
        have hne : casimirVal q (2 * j.val) - casimirVal q (2 * i.val) ≠ 0 := by
          intro h0
          have heq := sub_eq_zero' h0
          exact casimirVal_ne hq (fun h => hij (Fin.ext (by omega))) heq
        exact inv_mul_cancel₀' hne
    rw [finProdK_one sc hall1, vSmul_one]
  · rw [if_neg hjr]
    have hzr : sc r = 0 := by
      dsimp only [sc]
      have hrj : r ≠ j := fun h => hjr h.symm
      rw [if_neg hrj, sub_self, mul_zero]
    rw [finProdK_zero sc r hzr]
    funext p; dsimp only [vSmul, vZero]; exact zero_mul _

private def sqSplitGo (d : Nat) (t : Fin ((d + 1) * (d + 1))) :
    ∀ (fuel j : Nat), j + fuel = d → j * j ≤ t.val →
      Σ j' : Fin (d + 1), Fin (2 * j'.val + 1)
  | 0, j, hjd, hle =>
    ⟨⟨j, by omega⟩, ⟨t.val - j * j, by
      have hlt : t.val < (j + 1) * (j + 1) := by
        have hjeq : j = d := by omega
        rw [hjeq]; exact t.isLt
      have hexp : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      dsimp only; omega⟩⟩
  | fuel + 1, j, hjd, hle =>
    if hlt : t.val < (j + 1) * (j + 1) then
      ⟨⟨j, by omega⟩, ⟨t.val - j * j, by
        have hexp : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        dsimp only; omega⟩⟩
    else
      sqSplitGo d t fuel (j + 1) (by omega) (by omega)

private def sqSplit (d : Nat) (t : Fin ((d + 1) * (d + 1))) :
    Σ j : Fin (d + 1), Fin (2 * j.val + 1) :=
  sqSplitGo d t d 0 (Nat.zero_add d) (Nat.zero_le t.val)

private lemma sqSplit_spec (d : Nat) (t : Fin ((d + 1) * (d + 1))) :
    (sqSplit d t).1.val * (sqSplit d t).1.val + (sqSplit d t).2.val = t.val := by
  dsimp only [sqSplit]
  suffices h : ∀ (fuel j : Nat) (hjd : j + fuel = d) (hle : j * j ≤ t.val),
      (sqSplitGo d t fuel j hjd hle).1.val * (sqSplitGo d t fuel j hjd hle).1.val +
      (sqSplitGo d t fuel j hjd hle).2.val = t.val from
    h d 0 (Nat.zero_add d) (Nat.zero_le t.val)
  intro fuel
  induction fuel with
  | zero =>
    intro j hjd hle
    dsimp only [sqSplitGo]; omega
  | succ fuel ih =>
    intro j hjd hle
    dsimp only [sqSplitGo]
    by_cases hlt : t.val < (j + 1) * (j + 1)
    · rw [dif_pos hlt]; dsimp only; omega
    · rw [dif_neg hlt]; exact ih (j + 1) (by omega) (by omega)

private lemma cgBasis_span {q : k} (hq : IsGenericQ q) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2)
    (v : Fin ((d + 1) * (d + 1)) → k) :
    ∃ (u : ∀ j : Fin (d + 1), Fin (2 * j.val + 1) → k),
      v = vFinSum (fun j : Fin (d + 1) => (cgEmb hq hLd hL2 j).toFun (u j)) := by
  let w : Fin ((d + 1) * (d + 1)) → (Fin ((d + 1) * (d + 1)) → k) := fun t =>
    let p := sqSplit d t
    (cgEmb hq hLd hL2 p.1).toFun (vBasis p.2)
  have hind : ∀ c : Fin ((d + 1) * (d + 1)) → k,
      vFinSum (fun t => vSmul (c t) (w t)) = vZero → ∀ t, c t = 0 := by
    intro c hsum t0
    let j0 := (sqSplit d t0).1
    -- Apply lagrangeProj j0 to hsum
    have hproj := congrArg (lagrangeProj hq (L2 := L2) j0).toFun hsum
    rw [lin_zero (lagrangeProj hq (L2 := L2) j0).lin,
        lin_vFinSum (lagrangeProj hq (L2 := L2) j0).lin] at hproj
    -- Build the vector u0 : Fin (2*j0 + 1) → k with u0 r = c (j0*j0 + r)
    let u0 : Fin (2 * j0.val + 1) → k := fun r =>
      c ⟨j0.val * j0.val + r.val, by
        have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega⟩
    have heq_cg : (cgEmb hq hLd hL2 j0).toFun u0 = vZero := by
      rw [← hproj]
      -- Both equal ∑_{t with (sqSplit d t).1 = j0} c t • cgEmb j0 (vBasis (sqSplit d t).2)
      have hL : (cgEmb hq hLd hL2 j0).toFun u0 =
          vFinSum (fun r : Fin (2 * j0.val + 1) =>
            vSmul (u0 r) ((cgEmb hq hLd hL2 j0).toFun (vBasis r))) := by
        calc (cgEmb hq hLd hL2 j0).toFun u0
            = (cgEmb hq hLd hL2 j0).toFun (vFinSum (fun r => vSmul (u0 r) (vBasis r))) := by
                rw [← vec_eq_sum_basis u0]
          _ = vFinSum (fun r => (cgEmb hq hLd hL2 j0).toFun (vSmul (u0 r) (vBasis r))) :=
                lin_vFinSum (cgEmb hq hLd hL2 j0).lin _
          _ = _ := by congr 1; funext r; exact (cgEmb hq hLd hL2 j0).lin.2 _ _
      rw [hL]
      funext p
      dsimp only [vFinSum, vSmul]
      -- On RHS, only terms with (sqSplit d t).1 = j0 survive
      have hR : finSum (fun t : Fin ((d + 1) * (d + 1)) =>
            (lagrangeProj hq (L2 := L2) j0).toFun (vSmul (c t) (w t)) p) =
          finSum (fun t : Fin ((d + 1) * (d + 1)) =>
            if h : (sqSplit d t).1 = j0 then
              c t * (cgEmb hq hLd hL2 (sqSplit d t).1).toFun (vBasis (sqSplit d t).2) p
            else 0) := by
        apply finSum_congr; intro t
        rw [(lagrangeProj hq (L2 := L2) j0).lin.2]
        dsimp only [vSmul, w]
        rw [lagrangeProj_on_cg hq hLd hL2 j0 (sqSplit d t).1 (vBasis (sqSplit d t).2)]
        by_cases h : (sqSplit d t).1 = j0
        · rw [dif_pos h, if_pos h.symm]
        · have h' : j0 ≠ (sqSplit d t).1 := fun e => h e.symm
          rw [dif_neg h, if_neg h']; dsimp only [vZero]; exact mul_zero _
      rw [hR]
      -- Match sum over r : Fin (2*j0 + 1) with sum over t via t = j0*j0 + r
      have hbij : ∀ r : Fin (2 * j0.val + 1),
          let t : Fin ((d + 1) * (d + 1)) := ⟨j0.val * j0.val + r.val, by
            have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            omega⟩
          sqSplit d t = ⟨j0, r⟩ := by
        intro r
        let t : Fin ((d + 1) * (d + 1)) := ⟨j0.val * j0.val + r.val, by
          have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          omega⟩
        have hsp := sqSplit_spec d t
        have hj_eq : (sqSplit d t).1 = j0 := by
          apply Fin.ext
          have hlt1 : t.val < (j0.val + 1) * (j0.val + 1) := by
            dsimp only [t]
            have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            omega
          have hlt2 : t.val < ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) := by
            have h2 : ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) =
                (sqSplit d t).1.val * (sqSplit d t).1.val + (2 * (sqSplit d t).1.val + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have hrlt := (sqSplit d t).2.isLt
            omega
          by_cases hltj : (sqSplit d t).1.val < j0.val
          · exfalso
            have hle : ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) ≤ j0.val * j0.val :=
              Nat.mul_le_mul (by omega) (by omega)
            have htval : t.val = j0.val * j0.val + r.val := rfl
            omega
          · by_cases hgtj : j0.val < (sqSplit d t).1.val
            · exfalso
              have hle : (j0.val + 1) * (j0.val + 1) ≤ (sqSplit d t).1.val * (sqSplit d t).1.val :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
            · omega
        cases hpair : sqSplit d t with
        | mk j' r' =>
          rw [hpair] at hj_eq hsp
          dsimp only at hj_eq hsp
          subst hj_eq
          change sqSplit d t = ⟨j0, r⟩
          rw [hpair]
          congr 1
          apply Fin.ext; dsimp only [t] at hsp; omega
      -- Now swap double sum!
      have hdouble : finSum (fun t : Fin ((d + 1) * (d + 1)) =>
            if h : (sqSplit d t).1 = j0 then
              c t * (cgEmb hq hLd hL2 (sqSplit d t).1).toFun (vBasis (sqSplit d t).2) p
            else 0) =
          finSum (fun t : Fin ((d + 1) * (d + 1)) =>
            finSum (fun r : Fin (2 * j0.val + 1) =>
              if t.val = j0.val * j0.val + r.val then
                u0 r * (cgEmb hq hLd hL2 j0).toFun (vBasis r) p
              else 0)) := by
        apply finSum_congr; intro t
        by_cases h : (sqSplit d t).1 = j0
        · rw [dif_pos h]
          cases hpair : sqSplit d t with
          | mk j' r' =>
            rw [hpair] at h; dsimp only at h
            subst h
            have hsp := sqSplit_spec d t
            rw [hpair] at hsp; dsimp only at hsp
            rw [finSum_congr (g := fun r : Fin (2 * j0.val + 1) =>
              if r' = r then c t * (cgEmb hq hLd hL2 j0).toFun (vBasis r') p else 0)]
            · exact (finSum_ite_eq r' _).symm
            · intro r
              by_cases hrr : r' = r
              · subst hrr
                have htval : t.val = j0.val * j0.val + r'.val := hsp.symm
                rw [if_pos rfl, if_pos htval]
                have hct : u0 r' = c t := by dsimp only [u0]; congr 1; exact Fin.ext htval.symm
                rw [hct]
              · have htne : t.val ≠ j0.val * j0.val + r.val := by
                  intro heq; apply hrr; apply Fin.ext; omega
                rw [if_neg hrr, if_neg htne]
        · rw [dif_neg h]
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero.symm
          · intro r
            have htne : t.val ≠ j0.val * j0.val + r.val := by
              intro heq
              have hsp := hbij r
              have hteq : t = ⟨j0.val * j0.val + r.val, by
                have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
                omega⟩ := Fin.ext heq
              rw [hteq, hsp] at h; exact h rfl
            rw [if_neg htne]
      rw [hdouble, finSum_comm]
      apply finSum_congr; intro r
      let tr : Fin ((d + 1) * (d + 1)) := ⟨j0.val * j0.val + r.val, by
        have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega⟩
      rw [finSum_congr (g := fun t : Fin ((d + 1) * (d + 1)) =>
        if tr = t then u0 r * (cgEmb hq hLd hL2 j0).toFun (vBasis r) p else 0)]
      · exact (finSum_ite_eq tr _).symm
      · intro t
        by_cases htr : tr = t
        · subst htr; rw [if_pos rfl, if_pos rfl]
        · have hne : t.val ≠ j0.val * j0.val + r.val := fun heq => htr (Fin.ext heq.symm)
          rw [if_neg htr, if_neg hne]
    have h0ne : (cgEmb hq hLd hL2 j0).toFun (vBasis 0) ≠ vZero := by
      intro h0
      rw [cgEmb_basis hq hLd hL2 j0 0] at h0
      have h1 := congrFun h0 (flatIdx (0 : Fin (d + 1)) ⟨d - j0.val, by omega⟩)
      simp only [Fin.val_zero] at h1
      dsimp only [iterF, vZero] at h1
      rw [hwVec_ne_zero] at h1
      exact one_ne_zero' h1
    have hu0 : u0 = vZero := irrep_hom_inj hq (cgEmb hq hLd hL2 j0) h0ne u0 heq_cg
    have hct0 : u0 (sqSplit d t0).2 = 0 := congrFun hu0 (sqSplit d t0).2
    have ht0eq : (⟨j0.val * j0.val + (sqSplit d t0).2.val, by
      have h1 : (j0.val + 1) * (j0.val + 1) ≤ (d + 1) * (d + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (j0.val + 1) * (j0.val + 1) = j0.val * j0.val + (2 * j0.val + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega⟩ : Fin ((d + 1) * (d + 1))) = t0 := Fin.ext (sqSplit_spec d t0)
    dsimp only [u0] at hct0
    rw [ht0eq] at hct0
    exact hct0
  obtain ⟨c, hc⟩ := linIndep_span w hind v
  -- Group terms by j : Fin (d + 1)
  refine ⟨fun j r => c ⟨j.val * j.val + r.val, by
    have h1 : (j.val + 1) * (j.val + 1) ≤ (d + 1) * (d + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (j.val + 1) * (j.val + 1) = j.val * j.val + (2 * j.val + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega⟩, ?_⟩
  rw [hc]
  funext p
  dsimp only [vFinSum, vSmul]
  -- Expand each cgEmb j (u j) as sum over r : Fin (2*j + 1)
  have hexp : ∀ j : Fin (d + 1),
      (cgEmb hq hLd hL2 j).toFun (fun r => c ⟨j.val * j.val + r.val, by
        have h1 : (j.val + 1) * (j.val + 1) ≤ (d + 1) * (d + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (j.val + 1) * (j.val + 1) = j.val * j.val + (2 * j.val + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega⟩) p =
      finSum (fun t : Fin ((d + 1) * (d + 1)) =>
        if (sqSplit d t).1 = j then c t * w t p else 0) := by
    intro j
    let uj : Fin (2 * j.val + 1) → k := fun r => c ⟨j.val * j.val + r.val, by
      have h1 : (j.val + 1) * (j.val + 1) ≤ (d + 1) * (d + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (j.val + 1) * (j.val + 1) = j.val * j.val + (2 * j.val + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega⟩
    have hL : (cgEmb hq hLd hL2 j).toFun uj p =
        finSum (fun r : Fin (2 * j.val + 1) =>
          uj r * (cgEmb hq hLd hL2 j).toFun (vBasis r) p) := by
      calc (cgEmb hq hLd hL2 j).toFun uj p
          = (cgEmb hq hLd hL2 j).toFun (vFinSum (fun r => vSmul (uj r) (vBasis r))) p := by
              rw [← vec_eq_sum_basis uj]
        _ = vFinSum (fun r => (cgEmb hq hLd hL2 j).toFun (vSmul (uj r) (vBasis r))) p := by
              rw [lin_vFinSum (cgEmb hq hLd hL2 j).lin]
        _ = _ := by
              dsimp only [vFinSum]; apply finSum_congr; intro r
              rw [(cgEmb hq hLd hL2 j).lin.2]; rfl
    rw [hL]
    have hdouble : finSum (fun t : Fin ((d + 1) * (d + 1)) =>
          if (sqSplit d t).1 = j then c t * w t p else 0) =
        finSum (fun t : Fin ((d + 1) * (d + 1)) =>
          finSum (fun r : Fin (2 * j.val + 1) =>
            if t.val = j.val * j.val + r.val then
              uj r * (cgEmb hq hLd hL2 j).toFun (vBasis r) p
            else 0)) := by
      apply finSum_congr; intro t
      by_cases h : (sqSplit d t).1 = j
      · rw [if_pos h]
        cases hpair : sqSplit d t with
        | mk j' r' =>
          rw [hpair] at h; dsimp only at h; subst h
          have hsp := sqSplit_spec d t
          rw [hpair] at hsp; dsimp only at hsp
          have hwt : w t p = (cgEmb hq hLd hL2 j').toFun (vBasis r') p := by
            dsimp only [w]; rw [hpair]
          rw [hwt]
          rw [finSum_congr (g := fun r : Fin (2 * j'.val + 1) =>
            if r' = r then c t * (cgEmb hq hLd hL2 j').toFun (vBasis r') p else 0)]
          · exact (finSum_ite_eq r' _).symm
          · intro r
            by_cases hrr : r' = r
            · subst hrr
              have htval : t.val = j'.val * j'.val + r'.val := hsp.symm
              rw [if_pos rfl, if_pos htval]
              have hct : uj r' = c t := by dsimp only [uj]; congr 1; exact Fin.ext htval.symm
              rw [hct]
            · have htne : t.val ≠ j'.val * j'.val + r.val := by
                intro heq; apply hrr; apply Fin.ext; omega
              rw [if_neg hrr, if_neg htne]
      · rw [if_neg h]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero.symm
        · intro r
          have htne : t.val ≠ j.val * j.val + r.val := by
            intro heq
            have hsp := sqSplit_spec d t
            have hlt1 : t.val < (j.val + 1) * (j.val + 1) := by
              rw [heq]
              have h2 : (j.val + 1) * (j.val + 1) = j.val * j.val + (2 * j.val + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
              omega
            have hlt2 : t.val < ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) := by
              have h2 : ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) =
                  (sqSplit d t).1.val * (sqSplit d t).1.val + (2 * (sqSplit d t).1.val + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
              have hrlt := (sqSplit d t).2.isLt; omega
            apply h; apply Fin.ext
            by_cases h1 : (sqSplit d t).1.val < j.val
            · exfalso
              have hle : ((sqSplit d t).1.val + 1) * ((sqSplit d t).1.val + 1) ≤ j.val * j.val :=
                Nat.mul_le_mul (by omega) (by omega)
              omega
            · by_cases h2 : j.val < (sqSplit d t).1.val
              · exfalso
                have hle : (j.val + 1) * (j.val + 1) ≤ (sqSplit d t).1.val * (sqSplit d t).1.val :=
                  Nat.mul_le_mul (by omega) (by omega)
                omega
              · omega
          rw [if_neg htne]
    rw [hdouble, finSum_comm]
    apply finSum_congr; intro r
    let tr : Fin ((d + 1) * (d + 1)) := ⟨j.val * j.val + r.val, by
      have h1 : (j.val + 1) * (j.val + 1) ≤ (d + 1) * (d + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (j.val + 1) * (j.val + 1) = j.val * j.val + (2 * j.val + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega⟩
    rw [finSum_congr (g := fun t : Fin ((d + 1) * (d + 1)) =>
      if tr = t then uj r * (cgEmb hq hLd hL2 j).toFun (vBasis r) p else 0)]
    · exact (finSum_ite_eq tr _).symm
    · intro t
      by_cases htr : tr = t
      · subst htr; rw [if_pos rfl, if_pos rfl]
      · have hne : t.val ≠ j.val * j.val + r.val := fun heq => htr (Fin.ext heq.symm)
        rw [if_neg htr, if_neg hne]
  rw [finSum_congr hexp, finSum_comm]
  apply finSum_congr; intro t
  exact (finSum_ite_eq (sqSplit d t).1 (c t * w t p)).symm


private lemma uqEndPow_eigen {q : k} {m : Nat} {M : UqMod k q m}
    (T : UqEnd M) (sc : k) (v : Fin m → k) (hT : T.toFun v = vSmul sc v) :
    ∀ r : Nat, (uqEndPow T r).toFun v = vSmul (sc ^ r) v
  | 0 => by dsimp only [uqEndPow, uqId]; rw [pow_zero, vSmul_one]
  | r + 1 => by
    dsimp only [uqEndPow, uqComp]
    rw [uqEndPow_eigen T sc v hT r, T.lin.2, hT, vSmul_smul, pow_succ, mul_comm]

private lemma uqEvalPoly_eigen {q : k} {m deg : Nat} {M : UqMod k q m}
    (coeffs : Fin (deg + 1) → k) (T : UqEnd M) (sc : k) (v : Fin m → k)
    (hT : T.toFun v = vSmul sc v) :
    (uqEvalPoly coeffs T).toFun v =
    vSmul (finSum (fun r : Fin (deg + 1) => coeffs r * sc ^ r.val)) v := by
  dsimp only [uqEvalPoly]
  rw [uqFinSum_apply]
  funext p
  dsimp only [vFinSum, vSmul, uqSmul]
  rw [← finSum_mul_right]
  apply finSum_congr; intro r
  rw [uqEndPow_eigen T sc v hT r.val]
  dsimp only [vSmul]; rw [mul_assoc]

private lemma poly_eval_zero_of_roots :
    ∀ {d : Nat} (xs : Fin (d + 1) → k), (∀ i j : Fin (d + 1), i ≠ j → xs i ≠ xs j) →
      ∀ (a : Fin (d + 1) → k),
      (∀ j : Fin (d + 1), finSum (fun r : Fin (d + 1) => a r * (xs j) ^ r.val) = 0) →
      ∀ r : Fin (d + 1), a r = 0
  | 0, xs, _, a, hval => by
      intro r
      have h0 := hval 0
      dsimp only [finSum] at h0
      rw [Fin.val_zero, pow_zero, mul_one, add_zero] at h0
      have hr : r = 0 := Fin.ext (by omega)
      rw [hr]; exact h0
  | d + 1, xs, hinj, a, hval => by
      -- Synthetic division by (X - x_last) where x_last = xs ⟨d+1, _⟩
      let xL := xs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
      -- Define quotient coefficients b : Fin (d + 1) → k with
      -- ∑_{r=0}^{d+1} a_r X^r - ∑_{r=0}^{d+1} a_r xL^r = (X - xL) * ∑_{s=0}^d b_s X^s
      -- Explicitly: b_s = ∑_{r = s+1}^{d+1} a_r * xL^{r - 1 - s}
      let b : Fin (d + 1) → k := fun s =>
        finSum (fun r : Fin (d + 2) =>
          if s.val < r.val then a r * xL ^ (r.val - 1 - s.val) else 0)
      have hdiv : ∀ x : k,
          finSum (fun r : Fin (d + 2) => a r * x ^ r.val) -
          finSum (fun r : Fin (d + 2) => a r * xL ^ r.val) =
          (x - xL) * finSum (fun s : Fin (d + 1) => b s * x ^ s.val) := by
        intro x
        -- Prove for each r : Fin (d + 2):
        -- (x - xL) * ∑_{s : Fin (d + 1)} (if s < r then xL^{r-1-s} * x^s else 0) = x^r - xL^r
        have hgeom : ∀ (r : Nat) (hr : r ≤ d + 1),
            (x - xL) * finSum (fun s : Fin (d + 1) =>
              if s.val < r then xL ^ (r - 1 - s.val) * x ^ s.val else 0) =
            x ^ r - xL ^ r := by
          intro r
          induction r with
          | zero =>
            intro _
            rw [pow_zero, pow_zero, sub_self]
            rw [finSum_congr (g := fun _ => 0) (fun s => by
              have hnot : ¬ (s.val < 0) := by omega
              rw [if_neg hnot]), finSum_zero, mul_zero]
          | succ r ihr =>
            intro hr
            have hsplit : finSum (fun s : Fin (d + 1) =>
                  if s.val < r + 1 then xL ^ (r + 1 - 1 - s.val) * x ^ s.val else 0) =
                x ^ r + xL * finSum (fun s : Fin (d + 1) =>
                  if s.val < r then xL ^ (r - 1 - s.val) * x ^ s.val else 0) := by
              rw [← finSum_mul_left]
              have hterm : x ^ r = finSum (fun s : Fin (d + 1) =>
                  if (⟨r, by omega⟩ : Fin (d + 1)) = s then x ^ r else 0) :=
                (finSum_ite_eq ⟨r, by omega⟩ (x ^ r)).symm
              rw [hterm, ← finSum_add]
              apply finSum_congr; intro s
              by_cases hsr : s.val < r
              · have hsr1 : s.val < r + 1 := by omega
                have hne : (⟨r, by omega⟩ : Fin (d + 1)) ≠ s := by
                  intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
                rw [if_pos hsr1, if_neg hne, if_pos hsr, zero_add]
                have hexp : r + 1 - 1 - s.val = (r - 1 - s.val) + 1 := by omega
                rw [hexp, pow_succ]; ac_rfl
              · by_cases heq : s.val = r
                · have hsr1 : s.val < r + 1 := by omega
                  have hfeq : (⟨r, by omega⟩ : Fin (d + 1)) = s := Fin.ext heq.symm
                  rw [if_pos hsr1, if_pos hfeq, if_neg hsr, mul_zero, add_zero]
                  have hz : r + 1 - 1 - s.val = 0 := by omega
                  rw [hz, pow_zero, one_mul, heq]
                · have hsr1 : ¬ (s.val < r + 1) := by omega
                  have hne : (⟨r, by omega⟩ : Fin (d + 1)) ≠ s := by
                    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
                  rw [if_neg hsr1, if_neg hne, if_neg hsr, mul_zero, add_zero]
            rw [hsplit, mul_add, ← mul_assoc, mul_comm (x - xL) xL, mul_assoc, ihr (by omega)]
            rw [sub_mul, mul_sub, pow_succ, pow_succ]
            simp only [sub_eq_add_neg]
            rw [mul_comm x (x ^ r), mul_comm xL (xL ^ r)]
            let P1 := x ^ r * x
            let P2 := xL * x ^ r
            let P3 := xL ^ r * xL
            change P1 + -P2 + (P2 + -P3) = P1 + -P3
            calc P1 + -P2 + (P2 + -P3) = (-P2 + P2) + (P1 + -P3) := by ac_rfl
              _ = P1 + -P3 := by rw [neg_add_cancel, zero_add]
        -- Now assemble using finSum_comm
        have hR : (x - xL) * finSum (fun s : Fin (d + 1) => b s * x ^ s.val) =
            finSum (fun r : Fin (d + 2) => a r * (x ^ r.val - xL ^ r.val)) := by
          rw [← finSum_mul_left]
          have h1 : finSum (fun s : Fin (d + 1) => (x - xL) * (b s * x ^ s.val)) =
              finSum (fun s : Fin (d + 1) => finSum (fun r : Fin (d + 2) =>
                if s.val < r.val then (x - xL) * (a r * (xL ^ (r.val - 1 - s.val) * x ^ s.val)) else 0)) := by
            apply finSum_congr; intro s
            dsimp only [b]
            rw [← finSum_mul_right, ← finSum_mul_left]
            apply finSum_congr; intro r
            by_cases hsr : s.val < r.val
            · rw [if_pos hsr, if_pos hsr]; ac_rfl
            · rw [if_neg hsr, if_neg hsr, zero_mul, mul_zero]
          rw [h1, finSum_comm]
          apply finSum_congr; intro r
          rw [← hgeom r.val (by omega)]
          have h2 : finSum (fun s : Fin (d + 1) =>
                if s.val < r.val then (x - xL) * (a r * (xL ^ (r.val - 1 - s.val) * x ^ s.val)) else 0) =
              a r * ((x - xL) * finSum (fun s : Fin (d + 1) =>
                if s.val < r.val then xL ^ (r.val - 1 - s.val) * x ^ s.val else 0)) := by
            rw [← finSum_mul_left, ← finSum_mul_left]
            apply finSum_congr; intro s
            by_cases hsr : s.val < r.val
            · rw [if_pos hsr, if_pos hsr]; ac_rfl
            · rw [if_neg hsr, if_neg hsr, mul_zero, mul_zero]
          exact h2
        rw [hR]
        -- finSum (a r * x^r) - finSum (a r * xL^r) = finSum (a r * (x^r - xL^r))
        have hsub : ∀ {n : Nat} (f g : Fin n → k), finSum f - finSum g = finSum (fun i => f i - g i) := by
          intro n; induction n with
          | zero => intro _ _; dsimp only [finSum]; exact sub_self 0
          | succ n ihn =>
            intro f g; dsimp only [finSum]
            rw [← ihn (fun i => f i.succ) (fun i => g i.succ)]
            simp only [sub_eq_add_neg, neg_add']; ac_rfl
        rw [hsub]
        apply finSum_congr; intro r; exact (mul_sub _ _ _).symm
      -- Now b vanishes at xs 0, ..., xs d
      have hb_roots : ∀ j : Fin (d + 1),
          finSum (fun s : Fin (d + 1) => b s * (xs ⟨j.val, by omega⟩) ^ s.val) = 0 := by
        intro j
        have hd := hdiv (xs ⟨j.val, by omega⟩)
        rw [hval ⟨j.val, by omega⟩, hval ⟨d + 1, Nat.lt_succ_self (d + 1)⟩, sub_self] at hd
        have hne : xs ⟨j.val, by omega⟩ - xL ≠ 0 := by
          intro h0
          exact hinj ⟨j.val, by omega⟩ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
            (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (sub_eq_zero' h0)
        rcases mul_eq_zero' hd.symm with h1 | h2
        · exact absurd h1 hne
        · exact h2
      have hb0 : ∀ s : Fin (d + 1), b s = 0 :=
        poly_eval_zero_of_roots (fun j : Fin (d + 1) => xs ⟨j.val, by omega⟩)
          (fun i j hij => hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))))
          b hb_roots
      -- Deduce a r = 0 for r = d+1 down to 1 from b s = 0, then a 0 = 0 from hval
      have ha_pos : ∀ (t : Nat) (ht : t ≤ d), a ⟨d + 1 - t, by omega⟩ = 0 := by
        intro t
        have hstrong : ∀ t : Nat,
            (∀ t' : Nat, t' < t → t' ≤ d → a ⟨d + 1 - t', by omega⟩ = 0) →
            t ≤ d → a ⟨d + 1 - t, by omega⟩ = 0 := by
          intro t ih ht
          let s : Fin (d + 1) := ⟨d - t, by omega⟩
          have hbs := hb0 s
          dsimp only [b] at hbs
          have hsingle : finSum (fun r : Fin (d + 2) =>
                if s.val < r.val then a r * xL ^ (r.val - 1 - s.val) else 0) =
              a ⟨d + 1 - t, by omega⟩ := by
            rw [finSum_congr (g := fun r : Fin (d + 2) =>
              if (⟨d + 1 - t, by omega⟩ : Fin (d + 2)) = r then a ⟨d + 1 - t, by omega⟩ else 0)]
            · exact finSum_ite_eq ⟨d + 1 - t, by omega⟩ _
            · intro r
              by_cases hr : (⟨d + 1 - t, by omega⟩ : Fin (d + 2)) = r
              · subst hr
                have hlt : s.val < (⟨d + 1 - t, by omega⟩ : Fin (d + 2)).val := by dsimp only [s]; omega
                have hz : (⟨d + 1 - t, by omega⟩ : Fin (d + 2)).val - 1 - s.val = 0 := by dsimp only [s]; omega
                rw [if_pos hlt, if_pos rfl, hz, pow_zero, mul_one]
              · rw [if_neg hr]
                by_cases hlt : s.val < r.val
                · rw [if_pos hlt]
                  have hgt : d + 1 - t < r.val := by
                    have hne : r.val ≠ d + 1 - t := fun hv => hr (Fin.ext hv.symm)
                    dsimp only [s] at hlt; omega
                  have har0 := ih (d + 1 - r.val) (by omega) (by omega)
                  have hfin : (⟨d + 1 - (d + 1 - r.val), by omega⟩ : Fin (d + 2)) = r := by
                    apply Fin.ext; dsimp only; omega
                  rw [hfin] at har0
                  rw [har0, zero_mul]
                · rw [if_neg hlt]
          rw [hsingle] at hbs; exact hbs
        exact Nat.strongRecOn t hstrong
      intro r
      by_cases hr0 : r.val = 0
      · have h0 := hval ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
        have hr_eq : r = 0 := Fin.ext hr0
        rw [hr_eq]
        have htail : finSum (fun i : Fin (d + 1) => a i.succ * xL ^ i.succ.val) = 0 := by
          rw [finSum_congr (g := fun _ => 0)]
          · exact finSum_zero
          · intro i
            have ha := ha_pos (d - i.val) (by omega)
            have hfin : (⟨d + 1 - (d - i.val), by omega⟩ : Fin (d + 2)) = i.succ := by
              apply Fin.ext; simp only [Fin.val_succ]; omega
            rw [hfin] at ha; rw [ha, zero_mul]
        change a 0 * xL ^ (0 : Fin (d + 2)).val + finSum (fun i : Fin (d + 1) => a i.succ * xL ^ i.succ.val) = 0 at h0
        rw [htail, Fin.val_zero, pow_zero, mul_one, add_zero] at h0
        exact h0
      · have ha := ha_pos (d + 1 - r.val) (by omega)
        have hfin : (⟨d + 1 - (d + 1 - r.val), by omega⟩ : Fin (d + 2)) = r := by
          apply Fin.ext; dsimp only; omega
        rw [hfin] at ha; exact ha

private lemma uqEvalPoly_mul_linear {q : k} {m deg : Nat} {M : UqMod k q m}
    (C : UqEnd M) (α β : k) (coeffs : Fin (deg + 1) → k) :
    ∃ coeffs' : Fin (deg + 2) → k,
      UqHomEq
        (uqComp (uqAdd (uqSmul α C) (uqSmul β (uqId M))) (uqEvalPoly coeffs C))
        (uqEvalPoly coeffs' C) := by
  let coeffs' : Fin (deg + 2) → k := fun r =>
    (if h : r.val < deg + 1 then β * coeffs ⟨r.val, h⟩ else 0) +
    (if h : 0 < r.val then α * coeffs ⟨r.val - 1, by omega⟩ else 0)
  refine ⟨coeffs', fun v => ?_⟩
  dsimp only [uqComp, uqAdd, uqSmul, uqId, uqEvalPoly]
  rw [uqFinSum_apply, uqFinSum_apply]
  rw [lin_vFinSum C.lin]
  funext p
  dsimp only [vAdd, vSmul, vFinSum, uqSmul]
  rw [← finSum_mul_left α, ← finSum_mul_left β]
  have h1 : finSum (fun r : Fin (deg + 1) => α * C.toFun (vSmul (coeffs r) ((uqEndPow C r.val).toFun v)) p) =
      finSum (fun r : Fin (deg + 2) =>
        (if h : 0 < r.val then α * coeffs ⟨r.val - 1, by omega⟩ else 0) *
          (uqEndPow C r.val).toFun v p) := by
    change _ = (if h : 0 < (0 : Fin (deg + 2)).val then α * coeffs ⟨(0 : Fin (deg + 2)).val - 1, by omega⟩ else 0) * (uqEndPow C (0 : Fin (deg + 2)).val).toFun v p +
      finSum (fun r : Fin (deg + 1) => (if h : 0 < r.succ.val then α * coeffs ⟨r.succ.val - 1, by omega⟩ else 0) * (uqEndPow C r.succ.val).toFun v p)
    simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, zero_mul, zero_add]
    apply finSum_congr; intro r
    rw [C.lin.2]
    dsimp only [vSmul]
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    have hpow : (uqEndPow C (r.val + 1)).toFun v p = C.toFun ((uqEndPow C r.val).toFun v) p := rfl
    rw [hpow, mul_assoc]
  have h2 : finSum (fun r : Fin (deg + 1) => β * (coeffs r * (uqEndPow C r.val).toFun v p)) =
      finSum (fun r : Fin (deg + 2) =>
        (if h : r.val < deg + 1 then β * coeffs ⟨r.val, h⟩ else 0) *
          (uqEndPow C r.val).toFun v p) := by
    -- Split off the last term r = deg + 1 (which is 0)
    have hsplit : ∀ {n : Nat} (f : Fin (n + 1) → k),
        finSum f = finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
      intro n; induction n with
      | zero => intro f; dsimp only [finSum]; rw [zero_add, add_zero]; rfl
      | succ n ihn =>
        intro f
        change f 0 + finSum (fun i : Fin (n + 1) => f i.succ) =
          (f ⟨(0 : Fin (n + 1)).val, by omega⟩ + finSum (fun i : Fin n => f ⟨i.succ.val, by omega⟩)) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
        rw [ihn (fun i => f i.succ), ← add_assoc]
        rfl
    symm
    rw [hsplit]
    have hlast : ¬ ((⟨deg + 1, Nat.lt_succ_self (deg + 1)⟩ : Fin (deg + 2)).val < deg + 1) := by
      dsimp only; omega
    rw [dif_neg hlast, zero_mul, add_zero]
    apply finSum_congr; intro r
    rw [dif_pos r.isLt, mul_assoc]
  rw [h1, h2, ← finSum_add]
  apply finSum_congr; intro r
  dsimp only [coeffs']
  rw [add_mul, add_comm]

private lemma lagrangeProj_is_poly {q : k} (hq : IsGenericQ q) {d : Nat}
    {L2 : UqMod k q ((d + 1) * (d + 1))} (j : Fin (d + 1)) :
    ∃ coeffs : Fin (d + 1) → k,
      UqHomEq (lagrangeProj hq (L2 := L2) j) (uqEvalPoly coeffs (casimirEnd hq.1 L2)) := by
  let C := casimirEnd hq.1 L2
  -- Prove more generally for any list of n factors among which at least 1 is id (or all linear):
  -- For any r and f : Fin r → k × k, uqFinProd (i ↦ f i .1 • C + f i .2 • id) is a poly of deg ≤ r
  -- Specifically, removing the i = j factor leaves d linear factors!
  have hprod_poly : ∀ (r : Nat) (α β : Fin r → k),
      ∃ coeffs : Fin (r + 1) → k,
        UqHomEq (uqFinProd (fun i : Fin r => uqAdd (uqSmul (α i) C) (uqSmul (β i) (uqId L2))))
          (uqEvalPoly coeffs C) := by
    intro r; induction r with
    | zero =>
      intro _ _
      refine ⟨fun _ => 1, fun v => ?_⟩
      dsimp only [uqFinProd, uqEvalPoly, uqFinSum, uqAdd, uqSmul, uqEndPow, uqId, uqZero]
      funext p; dsimp only [vAdd, vSmul]; rw [one_mul, add_zero]
    | succ r ihr =>
      intro α β
      obtain ⟨c, hc⟩ := ihr (fun i => α i.succ) (fun i => β i.succ)
      obtain ⟨c', hc'⟩ := uqEvalPoly_mul_linear C (α 0) (β 0) c
      refine ⟨c', fun v => ?_⟩
      dsimp only [uqFinProd, uqComp]
      rw [hc v]
      exact hc' v
  -- Express lagrangeProj j as product of d linear factors (skipping index j)
  let skipJ (i : Fin d) : Fin (d + 1) :=
    if h : i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hskip_ne : ∀ i : Fin d, skipJ i ≠ j := by
    intro i h; dsimp only [skipJ] at h
    by_cases hi : i.val < j.val
    · rw [dif_pos hi] at h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    · rw [dif_neg hi] at h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  let α : Fin d → k := fun i => (casimirVal q (2 * j.val) - casimirVal q (2 * (skipJ i).val))⁻¹
  let β : Fin d → k := fun i =>
    (casimirVal q (2 * j.val) - casimirVal q (2 * (skipJ i).val))⁻¹ * (- casimirVal q (2 * (skipJ i).val))
  obtain ⟨coeffs, hcoeffs⟩ := hprod_poly d α β
  -- Both lagrangeProj j and the skipped product are polynomials in C that agree on every eigenvector of C,
  -- Wait: even simpler! They agree directly on EVERY v : Fin ((d+1)*(d+1)) → k because
  -- uqFinProd over Fin (d+1) with factor j = uqId equals uqFinProd over Fin d skipping j!
  have hdrop : ∀ {r : Nat} (f : Fin (r + 1) → UqEnd L2) (j0 : Fin (r + 1)),
      f j0 = uqId L2 →
      (∀ a b : Fin (r + 1), UqHomEq (uqComp (f a) (f b)) (uqComp (f b) (f a))) →
      UqHomEq (uqFinProd f)
        (uqFinProd (fun i : Fin r =>
          f (if h : i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩))) := by
    intro r; induction r with
    | zero =>
      intro f j0 hj0 _ v
      have hj : j0 = 0 := Fin.ext (by omega)
      subst hj
      dsimp only [uqFinProd, uqComp]
      rw [hj0]; rfl
    | succ r ihr =>
      intro f j0 hj0 hcomm v
      cases j0 using Fin.cases with
      | zero =>
        change (f 0).toFun ((uqFinProd (fun i : Fin (r + 1) => f i.succ)).toFun v) =
          (uqFinProd (fun i : Fin (r + 1) => f (if h : i.val < (0 : Fin (r + 2)).val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩))).toFun v
        rw [hj0]
        dsimp only [uqId]
        have heq : (fun i : Fin (r + 1) => f i.succ) =
            (fun i : Fin (r + 1) => f (if h : i.val < (0 : Fin (r + 2)).val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)) := by
          funext i
          have hnot : ¬ (i.val < (0 : Fin (r + 2)).val) := by simp only [Fin.val_zero]; omega
          rw [dif_neg hnot]; rfl
        rw [heq]
      | succ j' =>
        change (f 0).toFun ((uqFinProd (fun i : Fin (r + 1) => f i.succ)).toFun v) =
          (f (if h : (0 : Fin (r + 1)).val < j'.succ.val then ⟨(0 : Fin (r + 1)).val, by omega⟩ else ⟨(0 : Fin (r + 1)).val + 1, by omega⟩)).toFun
            ((uqFinProd (fun i : Fin r => f (if h : i.succ.val < j'.succ.val then ⟨i.succ.val, by omega⟩ else ⟨i.succ.val + 1, by omega⟩))).toFun v)
        have h0lt : (0 : Fin (r + 1)).val < j'.succ.val := by
          simp only [Fin.val_zero, Fin.val_succ]; omega
        rw [dif_pos h0lt]
        have h0eq : (⟨(0 : Fin (r + 1)).val, by omega⟩ : Fin (r + 2)) = 0 := Fin.ext rfl
        rw [h0eq]
        congr 1
        rw [ihr (fun i => f i.succ) j' hj0 (fun a b => hcomm a.succ b.succ) v]
        have heq : (fun i : Fin r => f (if h : i.val < j'.val then (⟨i.val, by omega⟩ : Fin (r + 1)) else (⟨i.val + 1, by omega⟩ : Fin (r + 1))).succ) =
            (fun i : Fin r => f (if h : i.succ.val < j'.succ.val then ⟨i.succ.val, by omega⟩ else ⟨i.succ.val + 1, by omega⟩)) := by
          funext i
          by_cases hi : i.val < j'.val
          · have hi' : i.succ.val < j'.succ.val := by simp only [Fin.val_succ]; omega
            rw [dif_pos hi, dif_pos hi']; rfl
          · have hi' : ¬ (i.succ.val < j'.succ.val) := by simp only [Fin.val_succ]; omega
            rw [dif_neg hi, dif_neg hi']; rfl
        rw [heq]
  -- Check that the factors of lagrangeProj commute and factor j is uqId L2
  let fac : Fin (d + 1) → UqEnd L2 := fun i =>
    if i = j then uqId L2
    else uqSmul (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹
      (uqAdd C (uqSmul (- casimirVal q (2 * i.val)) (uqId L2)))
  have hfac_comm : ∀ a b : Fin (d + 1), UqHomEq (uqComp (fac a) (fac b)) (uqComp (fac b) (fac a)) := by
    intro a b v
    -- Every fac i is a linear combination of C and id, which commute!
    have hlin_fac : ∀ i : Fin (d + 1), ∃ s t : k,
        ∀ w, (fac i).toFun w = vAdd (vSmul s (C.toFun w)) (vSmul t w) := by
      intro i; dsimp only [fac]
      by_cases hi : i = j
      · rw [if_pos hi]; refine ⟨0, 1, fun w => ?_⟩
        funext p; dsimp only [uqId, vAdd, vSmul]; rw [zero_mul, one_mul, zero_add]
      · rw [if_neg hi]
        refine ⟨(casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹,
                (casimirVal q (2 * j.val) - casimirVal q (2 * i.val))⁻¹ * (- casimirVal q (2 * i.val)),
                fun w => ?_⟩
        funext p; dsimp only [uqSmul, uqAdd, uqId, vAdd, vSmul]
        rw [mul_add, mul_assoc]
    obtain ⟨s1, t1, h1⟩ := hlin_fac a
    obtain ⟨s2, t2, h2⟩ := hlin_fac b
    dsimp only [uqComp]
    rw [h1, h2, h2, h1, C.lin.1, C.lin.1, C.lin.2, C.lin.2, C.lin.2, C.lin.2]
    funext p; dsimp only [vAdd, vSmul]
    simp only [mul_add]
    let A := s1 * (s2 * C.toFun (C.toFun v) p)
    let B := s1 * (t2 * C.toFun v p)
    let D := t1 * (s2 * C.toFun v p)
    let E := t1 * (t2 * v p)
    have e1 : s2 * (s1 * C.toFun (C.toFun v) p) = A := by dsimp only [A]; ac_rfl
    have e2 : s2 * (t1 * C.toFun v p) = D := by dsimp only [D]; ac_rfl
    have e3 : t2 * (s1 * C.toFun v p) = B := by dsimp only [B]; ac_rfl
    have e4 : t2 * (t1 * v p) = E := by dsimp only [E]; ac_rfl
    rw [e1, e2, e3, e4]; ac_rfl
  refine ⟨coeffs, fun v => ?_⟩
  change (uqFinProd fac).toFun v = (uqEvalPoly coeffs C).toFun v
  rw [hdrop fac j (by dsimp only [fac]; rw [if_pos rfl]) hfac_comm v]
  rw [← hcoeffs v]
  -- Now show the two Fin d products are pointwise equal because their factors are pointwise equal!
  have hprod_eq : ∀ {r : Nat} (f g : Fin r → UqEnd L2),
      (∀ i, UqHomEq (f i) (g i)) → UqHomEq (uqFinProd f) (uqFinProd g) := by
    intro r; induction r with
    | zero => intro _ _ _ _; rfl
    | succ r ihr =>
      intro f g hfg w
      dsimp only [uqFinProd, uqComp]
      rw [ihr (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ) w, hfg 0]
  apply hprod_eq
  intro i w
  dsimp only [fac, α, β, skipJ]
  have hne := hskip_ne i
  dsimp only [skipJ] at hne
  rw [if_neg hne]
  funext p; dsimp only [uqSmul, uqAdd, uqId, vAdd, vSmul]
  rw [mul_add, mul_assoc]

private lemma part2_structure {q : k} (hq : IsGenericQ q) (d : Nat)
    (Ld : UqMod k q (d + 1)) (L2 : UqMod k q ((d + 1) * (d + 1)))
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) :
    ∃ (C : UqEnd L2) (p : Fin (d + 1) → UqEnd L2),
      (∀ v, C.toFun v = casimirFun L2 v) ∧
      (∀ i j : Fin (d + 1),
        UqHomEq (uqComp (p i) (p j)) (if i = j then p i else uqZero L2 L2)) ∧
      (UqHomEq (uqFinSum p) (uqId L2)) ∧
      (∀ i : Fin (d + 1), ¬ UqHomEq (p i) (uqZero L2 L2)) ∧
      (∀ T : UqEnd L2, ∃ lam : Fin (d + 1) → k,
        UqHomEq T (uqFinSum (fun i => uqSmul (lam i) (p i))) ∧
        (∀ lam' : Fin (d + 1) → k,
          UqHomEq T (uqFinSum (fun i => uqSmul (lam' i) (p i))) → lam' = lam)) ∧
      (∀ S T : UqEnd L2, UqHomEq (uqComp S T) (uqComp T S)) ∧
      (∀ T : UqEnd L2, ∃ coeffs : Fin (d + 1) → k,
        UqHomEq T (uqEvalPoly coeffs C)) ∧
      (UqHomEq
        (uqFinProd (fun j : Fin (d + 1) =>
          uqAdd C (uqSmul (- casimirVal q (2 * j.val)) (uqId L2))))
        (uqZero L2 L2)) ∧
      (∀ coeffs : Fin (d + 1) → k,
        UqHomEq (uqEvalPoly coeffs C) (uqZero L2 L2) → ∀ r, coeffs r = 0) := by
  let C := casimirEnd hq.1 L2
  let p : Fin (d + 1) → UqEnd L2 := fun j => lagrangeProj hq (L2 := L2) j
  have hp_orth : ∀ i j : Fin (d + 1),
      UqHomEq (uqComp (p i) (p j)) (if i = j then p i else uqZero L2 L2) := by
    intro i j v
    obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 v
    rw [hu]
    dsimp only [uqComp]
    rw [lin_vFinSum (p j).lin, lin_vFinSum (p i).lin]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, lin_vFinSum (p i).lin]
      congr 1; funext r
      rw [lagrangeProj_on_cg hq hLd hL2 i r (u r)]
      by_cases hir : i = r
      · rw [if_pos hir, lagrangeProj_on_cg hq hLd hL2 i r (u r), if_pos hir]
      · rw [if_neg hir, lin_zero (p i).lin]
    · rw [if_neg hij]
      have hz : vFinSum (fun r : Fin (d + 1) =>
          (p i).toFun ((p j).toFun ((cgEmb hq hLd hL2 r).toFun (u r)))) = vZero := by
        funext idx; dsimp only [vFinSum, vZero]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro r
          rw [lagrangeProj_on_cg hq hLd hL2 j r (u r)]
          by_cases hjr : j = r
          · rw [if_pos hjr, lagrangeProj_on_cg hq hLd hL2 i r (u r)]
            have hir : i ≠ r := fun h => hij (h.trans hjr.symm)
            rw [if_neg hir]; rfl
          · rw [if_neg hjr, lin_zero (p i).lin]; rfl
      exact hz
  have hp_sum : UqHomEq (uqFinSum p) (uqId L2) := by
    intro v
    obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 v
    rw [hu, uqFinSum_apply]
    dsimp only [uqId]
    funext idx; dsimp only [vFinSum]
    have h1 : finSum (fun j : Fin (d + 1) =>
          (p j).toFun (vFinSum (fun r : Fin (d + 1) => (cgEmb hq hLd hL2 r).toFun (u r))) idx) =
        finSum (fun j : Fin (d + 1) => finSum (fun r : Fin (d + 1) =>
          if j = r then (cgEmb hq hLd hL2 r).toFun (u r) idx else 0)) := by
      apply finSum_congr; intro j
      rw [lin_vFinSum (p j).lin]
      dsimp only [vFinSum]
      apply finSum_congr; intro r
      rw [lagrangeProj_on_cg hq hLd hL2 j r (u r)]
      by_cases hjr : j = r
      · rw [if_pos hjr, if_pos hjr]
      · rw [if_neg hjr, if_neg hjr]; rfl
    change finSum (fun j : Fin (d + 1) => (p j).toFun (vFinSum (fun r : Fin (d + 1) => (cgEmb hq hLd hL2 r).toFun (u r))) idx) = _
    rw [h1, finSum_comm]
    apply finSum_congr; intro r
    rw [finSum_congr (g := fun j : Fin (d + 1) =>
      if r = j then (cgEmb hq hLd hL2 r).toFun (u r) idx else 0)]
    · exact finSum_ite_eq r _
    · intro j; by_cases h : j = r
      · subst h; rw [if_pos rfl]
      · have h' : r ≠ j := fun e => h e.symm
        rw [if_neg h, if_neg h']
  have hp_ne : ∀ i : Fin (d + 1), ¬ UqHomEq (p i) (uqZero L2 L2) := by
    intro i h0
    have h1 := h0 (hwVec q d i)
    have hhw : hwVec q d i = (cgEmb hq hLd hL2 i).toFun (vBasis 0) := by
      rw [cgEmb_basis hq hLd hL2 i 0]; rfl
    rw [hhw, lagrangeProj_on_cg hq hLd hL2 i i (vBasis 0), if_pos rfl, ← hhw] at h1
    have hcoord := congrFun h1 (flatIdx (0 : Fin (d + 1)) ⟨d - i.val, by omega⟩)
    rw [hwVec_ne_zero] at hcoord
    exact one_ne_zero' hcoord
  -- Every T : UqEnd L2 commutes with C, hence with p j
  have hT_comm_p : ∀ (T : UqEnd L2) (j : Fin (d + 1)) (v : Fin ((d + 1) * (d + 1)) → k),
      T.toFun ((p j).toFun v) = (p j).toFun (T.toFun v) := by
    intro T j v
    have hTC : ∀ w, T.toFun (C.toFun w) = C.toFun (T.toFun w) := casimir_comm_hom T
    have hcomm_prod : ∀ {r : Nat} (f : Fin r → UqEnd L2),
        (∀ i w, T.toFun ((f i).toFun w) = (f i).toFun (T.toFun w)) →
        ∀ w, T.toFun ((uqFinProd f).toFun w) = (uqFinProd f).toFun (T.toFun w) := by
      intro r; induction r with
      | zero => intro _ _ _; rfl
      | succ r ihr =>
        intro f hf w; dsimp only [uqFinProd, uqComp]
        rw [hf 0, ihr (fun i => f i.succ) (fun i => hf i.succ) w]
    apply hcomm_prod
    intro i w
    by_cases hij : i = j
    · rw [if_pos hij]; rfl
    · rw [if_neg hij]
      dsimp only [uqSmul, uqAdd, uqId]
      rw [T.lin.2, T.lin.1, T.lin.2, hTC w]
  -- Key decomposition of every T : UqEnd L2
  have hT_decomp : ∀ T : UqEnd L2, ∃ lam : Fin (d + 1) → k,
      UqHomEq T (uqFinSum (fun i => uqSmul (lam i) (p i))) ∧
      (∀ lam' : Fin (d + 1) → k,
        UqHomEq T (uqFinSum (fun i => uqSmul (lam' i) (p i))) → lam' = lam) := by
    intro T
    -- For each j, T (hwVec j) = lam j • hwVec j
    have heig_j : ∀ j : Fin (d + 1), ∃ c : k,
        ∀ w : Fin (2 * j.val + 1) → k,
          T.toFun ((cgEmb hq hLd hL2 j).toFun w) = vSmul c ((cgEmb hq hLd hL2 j).toFun w) := by
      intro j
      obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 (T.toFun (hwVec q d j))
      have hhw : hwVec q d j = (cgEmb hq hLd hL2 j).toFun (vBasis 0) := by
        rw [cgEmb_basis hq hLd hL2 j 0]; rfl
      -- Apply p j to T (hwVec j)
      have hfix : (p j).toFun (T.toFun (hwVec q d j)) = T.toFun (hwVec q d j) := by
        rw [← hT_comm_p T j (hwVec q d j), hhw,
            lagrangeProj_on_cg hq hLd hL2 j j (vBasis 0), if_pos rfl]
      have hproj : T.toFun (hwVec q d j) = (cgEmb hq hLd hL2 j).toFun (u j) := by
        rw [← hfix, hu, lin_vFinSum (p j).lin]
        funext idx; dsimp only [vFinSum]
        rw [finSum_congr (g := fun r : Fin (d + 1) =>
          if j = r then (cgEmb hq hLd hL2 j).toFun (u j) idx else 0)]
        · exact finSum_ite_eq j _
        · intro r
          rw [lagrangeProj_on_cg hq hLd hL2 j r (u r)]
          by_cases hjr : j = r
          · subst hjr; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hjr, if_neg hjr]; rfl
      -- E (u j) = 0 since E (T (hwVec j)) = T (E (hwVec j)) = 0
      have hEuj : irrepE q (2 * j.val) (u j) = vZero := by
        have h0ne : (cgEmb hq hLd hL2 j).toFun (vBasis 0) ≠ vZero := by
          intro h0; rw [← hhw] at h0
          have hc := congrFun h0 (flatIdx (0 : Fin (d + 1)) ⟨d - j.val, by omega⟩)
          rw [hwVec_ne_zero] at hc; exact one_ne_zero' hc
        apply irrep_hom_inj hq (cgEmb hq hLd hL2 j) h0ne
        change (cgEmb hq hLd hL2 j).toFun ((mkIrrepMod hq (2 * j.val)).opE (u j)) = vZero
        rw [(cgEmb hq hLd hL2 j).commE, ← hproj, ← T.commE, hwVec_E hq hLd hL2 j, lin_zero T.lin]
      have huj_eq := irrep_hw_unique hq (u j) hEuj
      refine ⟨u j 0, fun w => ?_⟩
      apply lin_eq_of_basis (comp_lin (cgEmb hq hLd hL2 j).lin T.lin)
        (comp_lin (cgEmb hq hLd hL2 j).lin ⟨fun x y => by funext i; dsimp only [vSmul, vAdd]; exact mul_add _ _ _,
          fun a x => by funext i; dsimp only [vSmul]; ac_rfl⟩) _ w
      intro r
      suffices hall : ∀ (m : Nat) (hm : m < 2 * j.val + 1),
          T.toFun ((cgEmb hq hLd hL2 j).toFun (vBasis ⟨m, hm⟩)) =
          vSmul (u j 0) ((cgEmb hq hLd hL2 j).toFun (vBasis ⟨m, hm⟩)) from hall r.val r.isLt
      intro m
      induction m with
      | zero =>
        intro hm
        have hz : (⟨0, hm⟩ : Fin (2 * j.val + 1)) = 0 := Fin.ext rfl
        rw [hz, cgEmb_basis hq hLd hL2 j 0]
        change T.toFun (hwVec q d j) = vSmul (u j 0) (hwVec q d j)
        calc T.toFun (hwVec q d j) = (cgEmb hq hLd hL2 j).toFun (u j) := hproj
          _ = (cgEmb hq hLd hL2 j).toFun (vSmul (u j 0) (vBasis 0)) := congrArg (cgEmb hq hLd hL2 j).toFun huj_eq
          _ = vSmul (u j 0) (hwVec q d j) := by rw [(cgEmb hq hLd hL2 j).lin.2, ← hhw]
      | succ m ihm =>
        intro hm
        have hm' : m < 2 * j.val + 1 := by omega
        rw [cgEmb_basis hq hLd hL2 j ⟨m + 1, hm⟩]
        have hstep : iterF L2 (m + 1) (hwVec q d j) =
            L2.opF ((cgEmb hq hLd hL2 j).toFun (vBasis ⟨m, hm'⟩)) := by
          rw [cgEmb_basis hq hLd hL2 j ⟨m, hm'⟩]; rfl
        rw [hstep, T.commF, ihm hm', L2.linF.2]
    let lam : Fin (d + 1) → k := fun j => Classical.choose (heig_j j)
    have hlam : ∀ (j : Fin (d + 1)) (w : Fin (2 * j.val + 1) → k),
        T.toFun ((cgEmb hq hLd hL2 j).toFun w) = vSmul (lam j) ((cgEmb hq hLd hL2 j).toFun w) :=
      fun j => Classical.choose_spec (heig_j j)
    have hTeq : UqHomEq T (uqFinSum (fun i => uqSmul (lam i) (p i))) := by
      intro v
      obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 v
      rw [hu, lin_vFinSum T.lin, uqFinSum_apply]
      funext idx; dsimp only [vFinSum, uqSmul, vSmul]
      have hR : finSum (fun i : Fin (d + 1) =>
            lam i * (p i).toFun (vFinSum (fun r : Fin (d + 1) => (cgEmb hq hLd hL2 r).toFun (u r))) idx) =
          finSum (fun i : Fin (d + 1) => finSum (fun r : Fin (d + 1) =>
            if i = r then lam i * (cgEmb hq hLd hL2 r).toFun (u r) idx else 0)) := by
        apply finSum_congr; intro i
        rw [lin_vFinSum (p i).lin]
        dsimp only [vFinSum]
        rw [← finSum_mul_left]
        apply finSum_congr; intro r
        rw [lagrangeProj_on_cg hq hLd hL2 i r (u r)]
        by_cases hir : i = r
        · rw [if_pos hir, if_pos hir]
        · rw [if_neg hir, if_neg hir]; dsimp only [vZero]; exact mul_zero _
      change _ = finSum (fun i : Fin (d + 1) => lam i * (p i).toFun (vFinSum (fun r : Fin (d + 1) => (cgEmb hq hLd hL2 r).toFun (u r))) idx)
      rw [hR, finSum_comm]
      apply finSum_congr; intro r
      rw [hlam r (u r)]
      dsimp only [vSmul]
      rw [finSum_congr (g := fun i : Fin (d + 1) =>
        if r = i then lam r * (cgEmb hq hLd hL2 r).toFun (u r) idx else 0)]
      · exact (finSum_ite_eq r _).symm
      · intro i; by_cases h : i = r
        · subst h; rw [if_pos rfl]
        · have h' : r ≠ i := fun e => h e.symm
          rw [if_neg h, if_neg h']
    refine ⟨lam, hTeq, fun lam' hT' => ?_⟩
    funext j
    have heval := (hT' (hwVec q d j)).symm.trans (hTeq (hwVec q d j))
    rw [uqFinSum_apply, uqFinSum_apply] at heval
    have hhw : hwVec q d j = (cgEmb hq hLd hL2 j).toFun (vBasis 0) := by
      rw [cgEmb_basis hq hLd hL2 j 0]; rfl
    have hcoord := congrFun heval (flatIdx (0 : Fin (d + 1)) ⟨d - j.val, by omega⟩)
    dsimp only [vFinSum, uqSmul, vSmul] at hcoord
    have hev : ∀ (f : Fin (d + 1) → k),
        finSum (fun i : Fin (d + 1) =>
          f i * (p i).toFun (hwVec q d j) (flatIdx (0 : Fin (d + 1)) ⟨d - j.val, by omega⟩)) = f j := by
      intro f
      rw [finSum_congr (g := fun i : Fin (d + 1) => if j = i then f j else 0)]
      · exact finSum_ite_eq j (f j)
      · intro i
        rw [hhw, lagrangeProj_on_cg hq hLd hL2 i j (vBasis 0), ← hhw]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl, hwVec_ne_zero, mul_one]
        · have hji : j ≠ i := fun e => hij e.symm
          rw [if_neg hij, if_neg hji]; dsimp only [vZero]; exact mul_zero _
    rw [hev lam', hev lam] at hcoord
    exact hcoord
  refine ⟨C, p, fun _ => rfl, hp_orth, hp_sum, hp_ne, hT_decomp, ?_, ?_, ?_, ?_⟩
  · -- Commutativity of A_{d,2}
    intro S T v
    obtain ⟨lamS, hS, _⟩ := hT_decomp S
    obtain ⟨lamT, hT, _⟩ := hT_decomp T
    obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 v
    have hact : ∀ (U : UqEnd L2) (lam : Fin (d + 1) → k),
        UqHomEq U (uqFinSum (fun i => uqSmul (lam i) (p i))) →
        ∀ r w, U.toFun ((cgEmb hq hLd hL2 r).toFun w) =
          vSmul (lam r) ((cgEmb hq hLd hL2 r).toFun w) := by
      intro U lam hU r w
      rw [hU, uqFinSum_apply]
      funext idx; dsimp only [vFinSum, uqSmul, vSmul]
      rw [finSum_congr (g := fun i : Fin (d + 1) =>
        if r = i then lam r * (cgEmb hq hLd hL2 r).toFun w idx else 0)]
      · exact finSum_ite_eq r _
      · intro i
        rw [lagrangeProj_on_cg hq hLd hL2 i r w]
        by_cases hir : i = r
        · subst hir; rw [if_pos rfl, if_pos rfl]
        · have hri : r ≠ i := fun e => hir e.symm
          rw [if_neg hir, if_neg hri]; dsimp only [vZero]; exact mul_zero _
    dsimp only [uqComp]
    rw [hu, lin_vFinSum T.lin, lin_vFinSum S.lin, lin_vFinSum S.lin, lin_vFinSum T.lin]
    congr 1; funext r
    rw [hact T lamT hT r (u r), S.lin.2, hact S lamS hS r (u r),
        T.lin.2, hact T lamT hT r (u r), vSmul_smul, vSmul_smul, mul_comm]
  · -- Single-generator presentation: every T = uqEvalPoly coeffs C
    intro T
    obtain ⟨lam, hT, _⟩ := hT_decomp T
    let lpC : Fin (d + 1) → Fin (d + 1) → k := fun j => Classical.choose (lagrangeProj_is_poly hq (L2 := L2) j)
    have hlpC : ∀ j, UqHomEq (p j) (uqEvalPoly (lpC j) C) :=
      fun j => Classical.choose_spec (lagrangeProj_is_poly hq (L2 := L2) j)
    refine ⟨fun r => finSum (fun j : Fin (d + 1) => lam j * lpC j r), fun v => ?_⟩
    rw [hT v, uqFinSum_apply]
    dsimp only [uqEvalPoly]
    rw [uqFinSum_apply]
    funext idx; dsimp only [vFinSum, uqSmul, vSmul]
    have hL : finSum (fun i : Fin (d + 1) => lam i * (p i).toFun v idx) =
        finSum (fun i : Fin (d + 1) => finSum (fun r : Fin (d + 1) =>
          lam i * (lpC i r * (uqEndPow C r.val).toFun v idx))) := by
      apply finSum_congr; intro i
      rw [hlpC i v]
      dsimp only [uqEvalPoly]
      rw [uqFinSum_apply]
      dsimp only [vFinSum, uqSmul, vSmul]
      rw [← finSum_mul_left]
    rw [hL, finSum_comm]
    apply finSum_congr; intro r
    rw [← finSum_mul_right]
    apply finSum_congr; intro i; rw [mul_assoc]
  · -- Minimal polynomial vanishes: ∏ (C - c_{2j} id) = 0
    intro v
    obtain ⟨u, hu⟩ := cgBasis_span hq hLd hL2 v
    rw [hu, lin_vFinSum (uqFinProd _).lin]
    funext idx; dsimp only [vFinSum, uqZero]
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero
    · intro r
      have hCw : C.toFun ((cgEmb hq hLd hL2 r).toFun (u r)) =
          vSmul (casimirVal q (2 * r.val)) ((cgEmb hq hLd hL2 r).toFun (u r)) := by
        dsimp only [C, casimirEnd]
        rw [← casimir_comm_hom (cgEmb hq hLd hL2 r) (u r)]
        have hL : IsIrrepMod (2 * r.val) (mkIrrepMod hq (2 * r.val)) := ⟨rfl, rfl, rfl, rfl⟩
        rw [casimir_irrep hq (mkIrrepMod hq (2 * r.val)) hL (u r), (cgEmb hq hLd hL2 r).lin.2]
      have heig : ∀ j : Fin (d + 1),
          (uqAdd C (uqSmul (- casimirVal q (2 * j.val)) (uqId L2))).toFun ((cgEmb hq hLd hL2 r).toFun (u r)) =
          vSmul (casimirVal q (2 * r.val) - casimirVal q (2 * j.val)) ((cgEmb hq hLd hL2 r).toFun (u r)) := by
        intro j; dsimp only [uqAdd, uqSmul, uqId]; rw [hCw]
        funext p'; dsimp only [vAdd, vSmul]; rw [← add_mul, sub_eq_add_neg]
      rw [uqFinProd_eigen _ _ _ heig, finProdK_zero _ r (sub_self _)]
      dsimp only [vSmul]; exact zero_mul _
  · -- No lower-degree polynomial in C vanishes
    intro coeffs hzero
    apply poly_eval_zero_of_roots (fun j : Fin (d + 1) => casimirVal q (2 * j.val))
      (fun i j hij => casimirVal_ne hq (fun h => hij (Fin.ext (by omega)))) coeffs
    intro j
    have hhw : hwVec q d j = (cgEmb hq hLd hL2 j).toFun (vBasis 0) := by
      rw [cgEmb_basis hq hLd hL2 j 0]; rfl
    have hC : C.toFun (hwVec q d j) = vSmul (casimirVal q (2 * j.val)) (hwVec q d j) := by
      rw [hhw]
      dsimp only [C, casimirEnd]
      rw [← casimir_comm_hom (cgEmb hq hLd hL2 j) (vBasis 0)]
      have hL : IsIrrepMod (2 * j.val) (mkIrrepMod hq (2 * j.val)) := ⟨rfl, rfl, rfl, rfl⟩
      rw [casimir_irrep hq (mkIrrepMod hq (2 * j.val)) hL (vBasis 0), (cgEmb hq hLd hL2 j).lin.2]
    have heval := hzero (hwVec q d j)
    rw [uqEvalPoly_eigen coeffs C (casimirVal q (2 * j.val)) (hwVec q d j) hC] at heval
    have hc := congrFun heval (flatIdx (0 : Fin (d + 1)) ⟨d - j.val, by omega⟩)
    dsimp only [vSmul, uqZero] at hc
    rw [hwVec_ne_zero, mul_one] at hc
    exact hc

end Part2

/-! ## Section 4: Generalized Temperley–Lieb Subalgebra `TL_n([d + 1]_q) → A_{d,n}` (Part 3) -/

section
variable {k : Type} [Field k]

private lemma vBasis_decomp {m : Nat} (v : Fin m → k) :
    v = vFinSum (fun r : Fin m => vSmul (v r) (vBasis r)) := by
  funext i
  dsimp only [vFinSum, vSmul, vBasis]
  rw [finSum_congr (g := fun r : Fin m => if i = r then v i else 0)]
  · exact (finSum_ite_eq i (v i)).symm
  · intro r; by_cases h : i = r
    · subst h; rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]

private lemma dimPow_pos (d : Nat) : ∀ n : Nat, 0 < dimPow d n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (dimPow_pos d n) (Nat.succ_pos d)

private lemma neg_one_pow_mul_self (r : Nat) : ((-1 : k) ^ r) * ((-1 : k) ^ r) = 1 := by
  induction r with
  | zero => rw [pow_zero, mul_one]
  | succ r ih =>
    rw [pow_succ]
    calc (-1 : k) ^ r * -1 * ((-1 : k) ^ r * -1)
        = ((-1 : k) ^ r * (-1 : k) ^ r) * ((-1 : k) * -1) := by ac_rfl
      _ = 1 * 1 := by rw [ih, neg_mul_neg, one_mul]
      _ = 1 := mul_one 1

private lemma cupCoeff_mul_capCoeff {q : k} (hq : q ≠ 0) (d r : Nat) :
    cupCoeff q d r * capCoeff q d r = qPow q ((d : Int) - 2 * (r : Int)) := by
  dsimp only [cupCoeff, capCoeff]
  have hexp : (r : Int) * ((d : Int) - (r : Int) - 1) +
      ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))) = (d : Int) - 2 * (r : Int) := by
    have h1 : (r : Int) * ((d : Int) - (r : Int) - 1) + (r : Int) * ((r : Int) - 1 - (d : Int)) =
        (r : Int) * (((d : Int) - (r : Int) - 1) + ((r : Int) - 1 - (d : Int))) :=
      (Int.mul_add _ _ _).symm
    have h2 : ((d : Int) - (r : Int) - 1) + ((r : Int) - 1 - (d : Int)) = -2 := by omega
    rw [h2] at h1
    omega
  calc ((-1 : k) ^ r * qPow q ((r : Int) * ((d : Int) - (r : Int) - 1))) *
       ((-1 : k) ^ r * qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))))
      = ((-1 : k) ^ r * (-1 : k) ^ r) *
        (qPow q ((r : Int) * ((d : Int) - (r : Int) - 1)) *
         qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int)))) := by ac_rfl
    _ = 1 * qPow q ((r : Int) * ((d : Int) - (r : Int) - 1) +
                    ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int)))) := by
        rw [neg_one_pow_mul_self, ← qPow_add hq]
    _ = qPow q ((d : Int) - 2 * (r : Int)) := by
        rw [one_mul, hexp]

private lemma q_mul_qPow {q : k} (hq : q ≠ 0) (e : Int) :
    q * qPow q e = qPow q (1 + e) := by
  have h1 : q = qPow q 1 := by dsimp only [qPow]; exact (pow_one q).symm
  calc q * qPow q e = qPow q 1 * qPow q e := congrArg (· * qPow q e) h1
    _ = qPow q (1 + e) := (qPow_add hq 1 e).symm

private lemma qInv_mul_qPow {q : k} (hq : q ≠ 0) (e : Int) :
    q⁻¹ * qPow q e = qPow q (-1 + e) := by
  have h1 : q⁻¹ = qPow q (-1) := by dsimp only [qPow]; exact (pow_one q⁻¹).symm
  calc q⁻¹ * qPow q e = qPow q (-1) * qPow q e := congrArg (· * qPow q e) h1
    _ = qPow q (-1 + e) := (qPow_add hq (-1) e).symm

private lemma finSum_qPow_eq_qInt {q : k} (hq : IsGenericQ q) (d : Nat) :
    finSum (fun r : Fin (d + 1) => qPow q ((d : Int) - 2 * (r.val : Int))) = qInt q (d + 1) := by
  have hq0 : q ≠ 0 := hq.1
  have hdiff : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq
  have htele : (q - q⁻¹) * finSum (fun r : Fin (d + 1) => qPow q ((d : Int) - 2 * (r.val : Int))) =
      qPow q ((d + 1 : Nat) : Int) - qPow q (-((d + 1 : Nat) : Int)) := by
    rw [← finSum_mul_left]
    have hstep : ∀ (m : Nat),
        finSum (fun r : Fin (m + 1) => (q - q⁻¹) * qPow q ((d : Int) - 2 * (r.val : Int))) =
        qPow q ((d : Int) + 1) - qPow q ((d : Int) - 2 * (m : Int) - 1) := by
      intro m; induction m with
      | zero =>
        dsimp only [finSum]
        rw [add_zero, Fin.val_zero, sub_mul, q_mul_qPow hq0, qInv_mul_qPow hq0]
        congr 1 <;> congr 1 <;> omega
      | succ m ihm =>
        have hsplit : ∀ {n : Nat} (f : Fin (n + 1) → k),
            finSum f = finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
          intro n; induction n with
          | zero => intro f; dsimp only [finSum]; rw [zero_add, add_zero]; rfl
          | succ n ihn =>
            intro f
            change f 0 + finSum (fun i : Fin (n + 1) => f i.succ) =
              (f ⟨(0 : Fin (n + 1)).val, by omega⟩ + finSum (fun i : Fin n => f ⟨i.succ.val, by omega⟩)) +
              f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
            rw [ihn (fun i => f i.succ), ← add_assoc]; rfl
        rw [hsplit]
        dsimp only
        rw [ihm, sub_mul, q_mul_qPow hq0, qInv_mul_qPow hq0]
        have he1 : 1 + ((d : Int) - 2 * ((m + 1 : Nat) : Int)) = (d : Int) - 2 * (m : Int) - 1 := by omega
        have he2 : -1 + ((d : Int) - 2 * ((m + 1 : Nat) : Int)) = (d : Int) - 2 * ((m + 1 : Nat) : Int) - 1 := by omega
        rw [he1, he2]
        simp only [sub_eq_add_neg]
        let A := qPow q ((d : Int) + 1)
        let B := qPow q ((d : Int) - 2 * (m : Int) - 1)
        let C := qPow q ((d : Int) - 2 * ((m + 1 : Nat) : Int) - 1)
        change (A + -B) + (B + -C) = A + -C
        calc (A + -B) + (B + -C) = (-B + B) + (A + -C) := by ac_rfl
          _ = A + -C := by rw [neg_add_cancel, zero_add]
    rw [hstep d]
    have he1 : (d : Int) + 1 = ((d + 1 : Nat) : Int) := by omega
    have he2 : (d : Int) - 2 * (d : Int) - 1 = -((d + 1 : Nat) : Int) := by omega
    rw [he1, he2]
  have hrhs : (q - q⁻¹) * qInt q (d + 1) =
      qPow q ((d + 1 : Nat) : Int) - qPow q (-((d + 1 : Nat) : Int)) := by
    have hneg : -((d + 1 : Nat) : Int) = Int.negSucc d := by omega
    rw [hneg]
    dsimp only [qInt, qPow]
    rw [mul_comm (q ^ (d + 1) - q⁻¹ ^ (d + 1)) (q - q⁻¹)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
  have heq : (q - q⁻¹) * finSum (fun r : Fin (d + 1) => qPow q ((d : Int) - 2 * (r.val : Int))) =
      (q - q⁻¹) * qInt q (d + 1) := htele.trans hrhs.symm
  have hmul := congrArg (fun x => (q - q⁻¹)⁻¹ * x) heq
  rw [← mul_assoc, ← mul_assoc, mul_comm (q - q⁻¹)⁻¹ (q - q⁻¹), mul_inv_cancel₀ hdiff, one_mul, one_mul] at hmul
  exact hmul

private lemma finSum_cup_cap {q : k} (hq : IsGenericQ q) (d : Nat) :
    finSum (fun r : Fin (d + 1) => capCoeff q d r.val * cupCoeff q d r.val) = qInt q (d + 1) := by
  rw [finSum_congr (g := fun r : Fin (d + 1) => qPow q ((d : Int) - 2 * (r.val : Int)))]
  · exact finSum_qPow_eq_qInt hq d
  · intro r; rw [mul_comm, cupCoeff_mul_capCoeff hq.1 d r.val]

private lemma cupCoeff_capCoeff_snake {q : k} (hq : q ≠ 0) (d s : Nat) (hs : s ≤ d) :
    cupCoeff q d s * capCoeff q d (d - s) * (cupCoeff q d (d - s) * capCoeff q d s) = 1 := by
  calc cupCoeff q d s * capCoeff q d (d - s) * (cupCoeff q d (d - s) * capCoeff q d s)
      = (cupCoeff q d s * capCoeff q d s) * (cupCoeff q d (d - s) * capCoeff q d (d - s)) := by ac_rfl
    _ = qPow q ((d : Int) - 2 * (s : Int)) * qPow q ((d : Int) - 2 * ((d - s : Nat) : Int)) := by
        rw [cupCoeff_mul_capCoeff hq d s, cupCoeff_mul_capCoeff hq d (d - s)]
    _ = qPow q (((d : Int) - 2 * (s : Int)) + ((d : Int) - 2 * ((d - s : Nat) : Int))) :=
        (qPow_add hq _ _).symm
    _ = qPow q 0 := by congr 1; omega
    _ = 1 := qPow_zero q

private lemma cupCoeff_step_E {q : k} (hq : q ≠ 0) (d i : Nat) :
    qPow q (2 * (i : Int) - (d : Int) + 2) * cupCoeff q d (i + 1) + cupCoeff q d i = 0 := by
  dsimp only [cupCoeff]
  rw [pow_succ]
  have hexp_int : (2 * (i : Int) - (d : Int) + 2) +
      ((i + 1 : Nat) : Int) * ((d : Int) - ((i + 1 : Nat) : Int) - 1) =
      (i : Int) * ((d : Int) - (i : Int) - 1) := by
    have hcast : ((i + 1 : Nat) : Int) = (i : Int) + 1 := Int.natCast_succ i
    rw [hcast, Int.add_mul, Int.one_mul]
    have hsub : (i : Int) * ((d : Int) - ((i : Int) + 1) - 1) =
        (i : Int) * ((d : Int) - (i : Int) - 1) - (i : Int) := by
      have : (d : Int) - ((i : Int) + 1) - 1 = ((d : Int) - (i : Int) - 1) - 1 := by omega
      rw [this, Int.mul_sub, Int.mul_one]
    rw [hsub]; omega
  have hexp : qPow q (2 * (i : Int) - (d : Int) + 2) *
      qPow q (((i + 1 : Nat) : Int) * ((d : Int) - ((i + 1 : Nat) : Int) - 1)) =
      qPow q ((i : Int) * ((d : Int) - (i : Int) - 1)) := by
    rw [← qPow_add hq, hexp_int]
  calc qPow q (2 * (i : Int) - (d : Int) + 2) *
        ((-1 : k) ^ i * -1 * qPow q (((i + 1 : Nat) : Int) * ((d : Int) - ((i + 1 : Nat) : Int) - 1))) +
       (-1 : k) ^ i * qPow q ((i : Int) * ((d : Int) - (i : Int) - 1))
      = (-1 : k) * ((-1 : k) ^ i * (qPow q (2 * (i : Int) - (d : Int) + 2) *
          qPow q (((i + 1 : Nat) : Int) * ((d : Int) - ((i + 1 : Nat) : Int) - 1)))) +
        (-1 : k) ^ i * qPow q ((i : Int) * ((d : Int) - (i : Int) - 1)) := by ac_rfl
    _ = -((-1 : k) ^ i * qPow q ((i : Int) * ((d : Int) - (i : Int) - 1))) +
        (-1 : k) ^ i * qPow q ((i : Int) * ((d : Int) - (i : Int) - 1)) := by
        rw [hexp, neg_one_mul]
    _ = 0 := neg_add_cancel _

private lemma cupCoeff_step_F {q : k} (hq : q ≠ 0) (d i : Nat) (hi : 0 < i) :
    cupCoeff q d (i - 1) + qPow q (2 * (i : Int) - (d : Int)) * cupCoeff q d i = 0 := by
  cases i with
  | zero => exact absurd hi (Nat.lt_irrefl 0)
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hE := cupCoeff_step_E hq d r
    have he : 2 * ((r + 1 : Nat) : Int) - (d : Int) = 2 * (r : Int) - (d : Int) + 2 := by omega
    rw [he, add_comm]
    exact hE

private lemma capCoeff_step {q : k} (hq : q ≠ 0) (d r : Nat) :
    capCoeff q d r * qPow q (2 * (r : Int) - (d : Int)) + capCoeff q d (r + 1) = 0 := by
  dsimp only [capCoeff]
  rw [pow_succ]
  have hexp_int : ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))) + (2 * (r : Int) - (d : Int)) =
      (d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int)) := by
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
    rw [hcast, Int.add_mul, Int.one_mul]
    have hadd : (r : Int) * ((r : Int) + 1 - 1 - (d : Int)) =
        (r : Int) * ((r : Int) - 1 - (d : Int)) + (r : Int) := by
      have : (r : Int) + 1 - 1 - (d : Int) = ((r : Int) - 1 - (d : Int)) + 1 := by omega
      rw [this, Int.mul_add, Int.mul_one]
    rw [hadd]; omega
  have hexp : qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))) *
      qPow q (2 * (r : Int) - (d : Int)) =
      qPow q ((d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int))) := by
    rw [← qPow_add hq, hexp_int]
  calc (-1 : k) ^ r * qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))) *
         qPow q (2 * (r : Int) - (d : Int)) +
       (-1 : k) ^ r * -1 * qPow q ((d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int)))
      = (-1 : k) ^ r * (qPow q ((d : Int) + (r : Int) * ((r : Int) - 1 - (d : Int))) *
          qPow q (2 * (r : Int) - (d : Int))) +
        (-1 : k) * ((-1 : k) ^ r *
          qPow q ((d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int)))) := by ac_rfl
    _ = (-1 : k) ^ r * qPow q ((d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int))) +
        -((-1 : k) ^ r * qPow q ((d : Int) + ((r + 1 : Nat) : Int) * (((r + 1 : Nat) : Int) - 1 - (d : Int)))) := by
        rw [hexp, neg_one_mul]
    _ = 0 := add_neg_cancel _

private lemma tensorE_flatIdx {q : k} {m n : Nat} (M : UqMod k q m) (N : UqMod k q n)
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    tensorE M N v (flatIdx i j) =
      M.opE (fun a => N.opK (fun b => v (flatIdx a b)) j) i +
      N.opE (fun b => v (flatIdx i b)) j := by
  dsimp only [tensorE, tensorOp, vAdd]
  rw [actLeft_flatIdx, actRight_flatIdx]
  congr 1; congr 1; funext a; exact actRight_flatIdx N.opK v a j

private lemma tensorF_flatIdx {q : k} {m n : Nat} (M : UqMod k q m) (N : UqMod k q n)
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    tensorF M N v (flatIdx i j) =
      M.opF (fun a => v (flatIdx a j)) i +
      M.opKinv (fun a => N.opF (fun b => v (flatIdx a b)) j) i := by
  dsimp only [tensorF, tensorOp, vAdd]
  rw [actLeft_flatIdx, actLeft_flatIdx]
  congr 1; congr 1; funext a; exact actRight_flatIdx N.opF v a j

private lemma tensorK_flatIdx {q : k} {m n : Nat} (M : UqMod k q m) (N : UqMod k q n)
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    tensorK M N v (flatIdx i j) =
      M.opK (fun a => N.opK (fun b => v (flatIdx a b)) j) i := by
  dsimp only [tensorK, tensorOp]
  rw [actLeft_flatIdx]
  congr 1; funext a; exact actRight_flatIdx N.opK v a j

private lemma tensorKinv_flatIdx {q : k} {m n : Nat} (M : UqMod k q m) (N : UqMod k q n)
    (v : Fin (m * n) → k) (i : Fin m) (j : Fin n) :
    tensorKinv M N v (flatIdx i j) =
      M.opKinv (fun a => N.opKinv (fun b => v (flatIdx a b)) j) i := by
  dsimp only [tensorKinv, tensorOp]
  rw [actLeft_flatIdx]
  congr 1; funext a; exact actRight_flatIdx N.opKinv v a j

/-- Cup vector `u_d ∈ L(d) ⊗ L(d)`. -/
private def cupVec (q : k) (d : Nat) : Fin ((d + 1) * (d + 1)) → k :=
  fun p =>
    let i : Nat := p.val / (d + 1)
    let j : Nat := p.val % (d + 1)
    if i + j = d then cupCoeff q d i else 0

/-- Cap functional `φ_d : L(d) ⊗ L(d) → k`. -/
private def capFun (q : k) (d : Nat) (v : Fin ((d + 1) * (d + 1)) → k) : k :=
  finSum (fun r : Fin (d + 1) => capCoeff q d r.val * v (flatIdx r ⟨d - r.val, by omega⟩))

private lemma tlCapCupFun_eq_smul (q : k) (d : Nat) (v : Fin ((d + 1) * (d + 1)) → k) :
    tlCapCupFun q d v = vSmul (capFun q d v) (cupVec q d) := by
  funext p
  dsimp only [tlCapCupFun, vSmul, capFun, cupVec]
  split_ifs
  · rfl
  · exact (mul_zero _).symm

private lemma cupVec_flatIdx (q : k) (d : Nat) (i j : Fin (d + 1)) :
    cupVec q d (flatIdx i j) = if i.val + j.val = d then cupCoeff q d i.val else 0 := by
  dsimp only [cupVec, flatIdx]
  have hdiv : (i.val * (d + 1) + j.val) / (d + 1) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * (d + 1) + j.val) % (d + 1) = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [hdiv, hmod]

private lemma capFun_add (q : k) (d : Nat) (u v : Fin ((d + 1) * (d + 1)) → k) :
    capFun q d (vAdd u v) = capFun q d u + capFun q d v := by
  dsimp only [capFun, vAdd]
  rw [← finSum_add]
  apply finSum_congr; intro r; exact mul_add _ _ _

private lemma capFun_smul (q : k) (d : Nat) (a : k) (v : Fin ((d + 1) * (d + 1)) → k) :
    capFun q d (vSmul a v) = a * capFun q d v := by
  dsimp only [capFun, vSmul]
  rw [← finSum_mul_left]
  apply finSum_congr; intro r; ac_rfl

private lemma tlCapCupFun_lin (q : k) (d : Nat) : IsKLinear (tlCapCupFun q d) := by
  refine ⟨fun u v => ?_, fun a v => ?_⟩
  · rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, capFun_add]
    funext p; dsimp only [vSmul, vAdd]; exact add_mul _ _ _
  · rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, capFun_smul]
    funext p; dsimp only [vSmul]; exact mul_assoc _ _ _

private lemma tlCapCupFun_idemp {q : k} (hq : IsGenericQ q) (d : Nat)
    (v : Fin ((d + 1) * (d + 1)) → k) :
    tlCapCupFun q d (tlCapCupFun q d v) = vSmul (qInt q (d + 1)) (tlCapCupFun q d v) := by
  rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, capFun_smul]
  have hcc : capFun q d (cupVec q d) = qInt q (d + 1) := by
    dsimp only [capFun]
    rw [finSum_congr (g := fun r : Fin (d + 1) => capCoeff q d r.val * cupCoeff q d r.val)]
    · exact finSum_cup_cap hq d
    · intro r
      rw [cupVec_flatIdx]
      have hsum : r.val + (d - r.val) = d := by omega
      rw [if_pos hsum]
  rw [hcc]
  funext p; dsimp only [vSmul]; ac_rfl

/-- `tlCapCupFun q d` is a `U_q(sl_2)`-module endomorphism of `L(d) ⊗ L(d)`. -/
private def tlCapCupEnd {q : k} (hq : q ≠ 0) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) : UqEnd L2 where
  toFun := tlCapCupFun q d
  lin := tlCapCupFun_lin q d
  commE := fun v => by
    have hEu : L2.opE (cupVec q d) = vZero := by
      funext p
      let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val (Nat.succ_pos d)⟩
      have hp : p = flatIdx i j := by
        apply Fin.ext; dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm
      rw [hp, hL2.1, tensorE_flatIdx, hLd.1, hLd.2.2.1]
      dsimp only [irrepE, irrepK, vZero]
      by_cases hsum : i.val + j.val + 1 = d
      · have hi : i.val + 1 < d + 1 := by omega
        have hj : j.val + 1 < d + 1 := by omega
        rw [dif_pos hi, dif_pos hj, cupVec_flatIdx, cupVec_flatIdx]
        have h1 : (⟨i.val + 1, hi⟩ : Fin (d + 1)).val + j.val = d := by dsimp only; omega
        have h2 : i.val + (⟨j.val + 1, hj⟩ : Fin (d + 1)).val = d := by dsimp only; omega
        rw [if_pos h1, if_pos h2]
        have hdj : d - j.val = i.val + 1 := by omega
        have hj1 : j.val + 1 = d - i.val := by omega
        have hexp : (d : Int) - 2 * (j.val : Int) = 2 * (i.val : Int) - (d : Int) + 2 := by omega
        rw [hdj, hj1, hexp]
        calc qInt q (i.val + 1) * qInt q (d - i.val) * (qPow q (2 * (i.val : Int) - (d : Int) + 2) * cupCoeff q d (i.val + 1)) +
             qInt q (d - i.val) * qInt q (i.val + 1) * cupCoeff q d i.val
            = (qInt q (i.val + 1) * qInt q (d - i.val)) *
              (qPow q (2 * (i.val : Int) - (d : Int) + 2) * cupCoeff q d (i.val + 1) + cupCoeff q d i.val) := by
                rw [mul_add]; congr 1; ac_rfl
          _ = 0 := by rw [cupCoeff_step_E hq d i.val, mul_zero]
      · have ht1 : (if h : i.val + 1 < d + 1 then
            qInt q (i.val + 1) * qInt q (d - i.val) * (qPow q ((d : Int) - 2 * (j.val : Int)) * cupVec q d (flatIdx ⟨i.val + 1, h⟩ j))
            else 0) = 0 := by
          split_ifs with hi
          · rw [cupVec_flatIdx]
            have hne : ¬ ((⟨i.val + 1, hi⟩ : Fin (d + 1)).val + j.val = d) := by dsimp only; omega
            rw [if_neg hne, mul_zero, mul_zero]
          · rfl
        have ht2 : (if h : j.val + 1 < d + 1 then
            qInt q (j.val + 1) * qInt q (d - j.val) * cupVec q d (flatIdx i ⟨j.val + 1, h⟩)
            else 0) = 0 := by
          split_ifs with hj
          · rw [cupVec_flatIdx]
            have hne : ¬ (i.val + (⟨j.val + 1, hj⟩ : Fin (d + 1)).val = d) := by dsimp only; omega
            rw [if_neg hne, mul_zero]
          · rfl
        rw [ht1, ht2, add_zero]
    have hcapE : capFun q d (L2.opE v) = 0 := by
      dsimp only [capFun]
      rw [finSum_congr (g := fun r : Fin (d + 1) =>
        capCoeff q d r.val * (if h : r.val + 1 < d + 1 then
          qInt q (r.val + 1) * qInt q (d - r.val) *
            (qPow q ((d : Int) - 2 * ((d - r.val : Nat) : Int)) * v (flatIdx ⟨r.val + 1, h⟩ ⟨d - r.val, by omega⟩))
          else 0) +
        capCoeff q d r.val * (if h : d - r.val + 1 < d + 1 then
          qInt q (d - r.val + 1) * qInt q (d - (d - r.val)) * v (flatIdx r ⟨d - r.val + 1, h⟩)
          else 0))]
      · rw [finSum_add]
        have hsum1 : finSum (fun r : Fin (d + 1) =>
            capCoeff q d r.val * (if h : r.val + 1 < d + 1 then
              qInt q (r.val + 1) * qInt q (d - r.val) *
                (qPow q ((d : Int) - 2 * ((d - r.val : Nat) : Int)) * v (flatIdx ⟨r.val + 1, h⟩ ⟨d - r.val, by omega⟩))
              else 0)) =
            finSum (fun s : Fin d =>
              capCoeff q d s.val * qPow q (2 * (s.val : Int) - (d : Int)) *
                (qInt q (s.val + 1) * qInt q (d - s.val) * v (flatIdx ⟨s.val + 1, by omega⟩ ⟨d - s.val, by omega⟩))) := by
          have hsplit : ∀ {n : Nat} (f : Fin (n + 1) → k),
              finSum f = finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
            intro n; induction n with
            | zero => intro f; dsimp only [finSum]; rw [zero_add, add_zero]; rfl
            | succ n ihn =>
              intro f
              change f 0 + finSum (fun i : Fin (n + 1) => f i.succ) =
                (f ⟨(0 : Fin (n + 1)).val, by omega⟩ + finSum (fun i : Fin n => f ⟨i.succ.val, by omega⟩)) +
                f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
              rw [ihn (fun i => f i.succ), ← add_assoc]; rfl
          rw [hsplit]
          have hlast : ¬ ((⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val + 1 < d + 1) := by dsimp only; omega
          rw [dif_neg hlast, mul_zero, add_zero]
          apply finSum_congr; intro s
          have hslt : (⟨s.val, by omega⟩ : Fin (d + 1)).val + 1 < d + 1 := by dsimp only; omega
          rw [dif_pos hslt]
          have hexp : (d : Int) - 2 * ((d - s.val : Nat) : Int) = 2 * (s.val : Int) - (d : Int) := by omega
          dsimp only; rw [hexp]; ac_rfl
        have hsum2 : finSum (fun r : Fin (d + 1) =>
            capCoeff q d r.val * (if h : d - r.val + 1 < d + 1 then
              qInt q (d - r.val + 1) * qInt q (d - (d - r.val)) * v (flatIdx r ⟨d - r.val + 1, h⟩)
              else 0)) =
            finSum (fun s : Fin d =>
              capCoeff q d (s.val + 1) *
                (qInt q (s.val + 1) * qInt q (d - s.val) * v (flatIdx ⟨s.val + 1, by omega⟩ ⟨d - s.val, by omega⟩))) := by
          change capCoeff q d 0 * (if h : d - 0 + 1 < d + 1 then _ else 0) +
            finSum (fun s : Fin d => capCoeff q d s.succ.val * (if h : d - s.succ.val + 1 < d + 1 then
              qInt q (d - s.succ.val + 1) * qInt q (d - (d - s.succ.val)) * v (flatIdx s.succ ⟨d - s.succ.val + 1, h⟩)
              else 0)) = _
          have h0 : ¬ (d - 0 + 1 < d + 1) := by omega
          rw [dif_neg h0, mul_zero, zero_add]
          apply finSum_congr; intro s
          have hslt : d - s.succ.val + 1 < d + 1 := by simp only [Fin.val_succ]; omega
          rw [dif_pos hslt]
          have h1 : d - s.succ.val + 1 = d - s.val := by simp only [Fin.val_succ]; omega
          have h2 : d - (d - s.succ.val) = s.val + 1 := by simp only [Fin.val_succ]; omega
          have hidx : flatIdx s.succ ⟨d - s.succ.val + 1, hslt⟩ = flatIdx ⟨s.val + 1, by omega⟩ ⟨d - s.val, by omega⟩ := by
            apply Fin.ext; dsimp only [flatIdx]; simp only [Fin.val_succ]; exact congrArg ((s.val + 1) * (d + 1) + ·) (by omega)
          rw [hidx, h1, h2]
          simp only [Fin.val_succ]; ac_rfl
        rw [hsum1, hsum2, ← finSum_add]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro s
          rw [← add_mul, capCoeff_step hq d s.val, zero_mul]
      · intro r
        rw [hL2.1, tensorE_flatIdx, hLd.1, hLd.2.2.1, mul_add]
        rfl
    rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, hcapE, L2.linE.2, hEu]
    funext p; dsimp only [vSmul, vZero]; rw [mul_zero, zero_mul]
  commF := fun v => by
    have hFu : L2.opF (cupVec q d) = vZero := by
      funext p
      let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val (Nat.succ_pos d)⟩
      have hp : p = flatIdx i j := by
        apply Fin.ext; dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm
      rw [hp, hL2.2.1, tensorF_flatIdx, hLd.2.1, hLd.2.2.2]
      dsimp only [irrepF, irrepKinv, vZero]
      by_cases hsum : i.val + j.val = d + 1
      · have hi : 0 < i.val := by omega
        have hj : 0 < j.val := by omega
        rw [dif_pos hi, dif_pos hj, cupVec_flatIdx, cupVec_flatIdx]
        have h1 : (⟨i.val - 1, by omega⟩ : Fin (d + 1)).val + j.val = d := by dsimp only; omega
        have h2 : i.val + (⟨j.val - 1, by omega⟩ : Fin (d + 1)).val = d := by dsimp only; omega
        rw [if_pos h1, if_pos h2]
        exact cupCoeff_step_F hq d i.val hi
      · have ht1 : (if h : 0 < i.val then cupVec q d (flatIdx ⟨i.val - 1, by omega⟩ j) else 0) = 0 := by
          split_ifs with hi
          · rw [cupVec_flatIdx]
            have hne : ¬ ((⟨i.val - 1, by omega⟩ : Fin (d + 1)).val + j.val = d) := by dsimp only; omega
            rw [if_neg hne]
          · rfl
        have ht2 : (if h : 0 < j.val then cupVec q d (flatIdx i ⟨j.val - 1, by omega⟩) else 0) = 0 := by
          split_ifs with hj
          · rw [cupVec_flatIdx]
            have hne : ¬ (i.val + (⟨j.val - 1, by omega⟩ : Fin (d + 1)).val = d) := by dsimp only; omega
            rw [if_neg hne]
          · rfl
        rw [ht1, ht2, mul_zero, add_zero]
    have hcapF : capFun q d (L2.opF v) = 0 := by
      dsimp only [capFun]
      rw [finSum_congr (g := fun r : Fin (d + 1) =>
        capCoeff q d r.val * (if h : 0 < r.val then v (flatIdx ⟨r.val - 1, by omega⟩ ⟨d - r.val, by omega⟩) else 0) +
        capCoeff q d r.val * (qPow q (2 * (r.val : Int) - (d : Int)) *
          (if h : 0 < d - r.val then v (flatIdx r ⟨d - r.val - 1, by omega⟩) else 0)))]
      · rw [finSum_add]
        have hsum1 : finSum (fun r : Fin (d + 1) =>
            capCoeff q d r.val * (if h : 0 < r.val then v (flatIdx ⟨r.val - 1, by omega⟩ ⟨d - r.val, by omega⟩) else 0)) =
            finSum (fun s : Fin d =>
              capCoeff q d (s.val + 1) * v (flatIdx ⟨s.val, by omega⟩ ⟨d - s.val - 1, by omega⟩)) := by
          change capCoeff q d 0 * (if h : 0 < (0 : Fin (d + 1)).val then _ else 0) +
            finSum (fun s : Fin d => capCoeff q d s.succ.val *
              (if h : 0 < s.succ.val then v (flatIdx ⟨s.succ.val - 1, by omega⟩ ⟨d - s.succ.val, by omega⟩) else 0)) = _
          have h0 : ¬ (0 < (0 : Fin (d + 1)).val) := by simp only [Fin.val_zero]; omega
          rw [dif_neg h0, mul_zero, zero_add]
          apply finSum_congr; intro s
          have hpos : 0 < s.succ.val := by simp only [Fin.val_succ]; omega
          rw [dif_pos hpos]
          have hidx : flatIdx (⟨s.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (d + 1))
                (⟨d - s.succ.val, by simp only [Fin.val_succ]; omega⟩ : Fin (d + 1)) =
              flatIdx (⟨s.val, by omega⟩ : Fin (d + 1)) (⟨d - s.val - 1, by omega⟩ : Fin (d + 1)) := by
            apply Fin.ext; dsimp only [flatIdx]; simp only [Fin.val_succ, Nat.add_sub_cancel]; exact congrArg (s.val * (d + 1) + ·) (by omega)
          rw [hidx]; simp only [Fin.val_succ]
        have hsum2 : finSum (fun r : Fin (d + 1) =>
            capCoeff q d r.val * (qPow q (2 * (r.val : Int) - (d : Int)) *
              (if h : 0 < d - r.val then v (flatIdx r ⟨d - r.val - 1, by omega⟩) else 0))) =
            finSum (fun s : Fin d =>
              capCoeff q d s.val * qPow q (2 * (s.val : Int) - (d : Int)) *
                v (flatIdx ⟨s.val, by omega⟩ ⟨d - s.val - 1, by omega⟩)) := by
          have hsplit : ∀ {n : Nat} (f : Fin (n + 1) → k),
              finSum f = finSum (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
            intro n; induction n with
            | zero => intro f; dsimp only [finSum]; rw [zero_add, add_zero]; rfl
            | succ n ihn =>
              intro f
              change f 0 + finSum (fun i : Fin (n + 1) => f i.succ) =
                (f ⟨(0 : Fin (n + 1)).val, by omega⟩ + finSum (fun i : Fin n => f ⟨i.succ.val, by omega⟩)) +
                f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
              rw [ihn (fun i => f i.succ), ← add_assoc]; rfl
          rw [hsplit]
          have hlast : ¬ (0 < d - (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val) := by dsimp only; omega
          rw [dif_neg hlast, mul_zero, mul_zero, add_zero]
          apply finSum_congr; intro s
          have hpos : 0 < d - (⟨s.val, by omega⟩ : Fin (d + 1)).val := by dsimp only; omega
          rw [dif_pos hpos]; dsimp only; rw [← mul_assoc]
        rw [hsum1, hsum2, ← finSum_add]
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro s
          rw [← add_mul, add_comm, capCoeff_step hq d s.val, zero_mul]
      · intro r
        rw [hL2.2.1, tensorF_flatIdx, hLd.2.1, hLd.2.2.2, mul_add]
        rfl
    rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, hcapF, L2.linF.2, hFu]
    funext p; dsimp only [vSmul, vZero]; rw [mul_zero, zero_mul]
  commK := fun v => by
    have hKu : L2.opK (cupVec q d) = cupVec q d := by
      funext p
      let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val (Nat.succ_pos d)⟩
      have hp : p = flatIdx i j := by
        apply Fin.ext; dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm
      rw [hp, hL2.2.2.1, tensorK_flatIdx, hLd.2.2.1]
      dsimp only [irrepK]
      rw [cupVec_flatIdx]
      split_ifs with hsum
      · rw [← mul_assoc, ← qPow_add hq]
        have hz : ((d : Int) - 2 * (i.val : Int)) + ((d : Int) - 2 * (j.val : Int)) = 0 := by omega
        rw [hz, qPow_zero, one_mul]
      · rw [mul_zero, mul_zero]
    have hcapK : capFun q d (L2.opK v) = capFun q d v := by
      dsimp only [capFun]
      apply finSum_congr; intro r
      rw [hL2.2.2.1, tensorK_flatIdx, hLd.2.2.1]
      dsimp only [irrepK]
      rw [← mul_assoc (qPow q _), ← qPow_add hq]
      have hz : ((d : Int) - 2 * (r.val : Int)) + ((d : Int) - 2 * ((d - r.val : Nat) : Int)) = 0 := by omega
      rw [hz, qPow_zero, one_mul]
    rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, hcapK, L2.linK.2, hKu]
  commKinv := fun v => by
    have hKiu : L2.opKinv (cupVec q d) = cupVec q d := by
      funext p
      let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
      let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val (Nat.succ_pos d)⟩
      have hp : p = flatIdx i j := by
        apply Fin.ext; dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm
      rw [hp, hL2.2.2.2, tensorKinv_flatIdx, hLd.2.2.2]
      dsimp only [irrepKinv]
      rw [cupVec_flatIdx]
      split_ifs with hsum
      · rw [← mul_assoc, ← qPow_add hq]
        have hz : (2 * (i.val : Int) - (d : Int)) + (2 * (j.val : Int) - (d : Int)) = 0 := by omega
        rw [hz, qPow_zero, one_mul]
      · rw [mul_zero, mul_zero]
    have hcapKi : capFun q d (L2.opKinv v) = capFun q d v := by
      dsimp only [capFun]
      apply finSum_congr; intro r
      rw [hL2.2.2.2, tensorKinv_flatIdx, hLd.2.2.2]
      dsimp only [irrepKinv]
      rw [← mul_assoc (qPow q _), ← qPow_add hq]
      have hz : (2 * (r.val : Int) - (d : Int)) + (2 * ((d - r.val : Nat) : Int) - (d : Int)) = 0 := by omega
      rw [hz, qPow_zero, one_mul]
    rw [tlCapCupFun_eq_smul, tlCapCupFun_eq_smul, hcapKi, L2.linKinv.2, hKiu]

/-! ### Lifting `localAdjOp` to `UqEnd M` for `IsTensorPowMod d n M` -/

private lemma localAdjOp_lin {d n i : Nat}
    {A : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k)}
    (hA : IsKLinear A) :
    IsKLinear (localAdjOp d n i A) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext p
    dsimp only [localAdjOp, vAdd]
    split_ifs with hB hmid
    · have hslice : (fun qIdx : Fin ((d + 1) * (d + 1)) =>
          if hIdx : (p.val / dimPow d (n - i - 2) / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) *
              dimPow d (n - i - 2) + p.val % dimPow d (n - i - 2) < dimPow d n then
            u ⟨_, hIdx⟩ + v ⟨_, hIdx⟩
          else 0) =
          vAdd (fun qIdx : Fin ((d + 1) * (d + 1)) =>
            if hIdx : (p.val / dimPow d (n - i - 2) / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) *
                dimPow d (n - i - 2) + p.val % dimPow d (n - i - 2) < dimPow d n then
              u ⟨_, hIdx⟩ else 0)
            (fun qIdx : Fin ((d + 1) * (d + 1)) =>
            if hIdx : (p.val / dimPow d (n - i - 2) / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) *
                dimPow d (n - i - 2) + p.val % dimPow d (n - i - 2) < dimPow d n then
              v ⟨_, hIdx⟩ else 0) := by
        funext qIdx; dsimp only [vAdd]; split_ifs; rfl; exact (add_zero 0).symm
      rw [hslice, hA.1]; rfl
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
  · funext p
    dsimp only [localAdjOp, vSmul]
    split_ifs with hB hmid
    · have hslice : (fun qIdx : Fin ((d + 1) * (d + 1)) =>
          if hIdx : (p.val / dimPow d (n - i - 2) / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) *
              dimPow d (n - i - 2) + p.val % dimPow d (n - i - 2) < dimPow d n then
            c * v ⟨_, hIdx⟩
          else 0) =
          vSmul c (fun qIdx : Fin ((d + 1) * (d + 1)) =>
            if hIdx : (p.val / dimPow d (n - i - 2) / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) *
                dimPow d (n - i - 2) + p.val % dimPow d (n - i - 2) < dimPow d n then
              v ⟨_, hIdx⟩ else 0) := by
        funext qIdx; dsimp only [vSmul]; split_ifs; rfl; exact (mul_zero c).symm
      rw [hslice, hA.2]; rfl
    · exact (mul_zero c).symm
    · exact (mul_zero c).symm

/-- Key structural identity: when `i + 1 < n`, `localAdjOp d (n + 1) i A = actLeft (localAdjOp d n i A)`. -/
private lemma localAdjOp_succ_eq_actLeft {d n i : Nat} (hi : i + 1 < n)
    (A : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (v : Fin (dimPow d (n + 1)) → k) :
    localAdjOp d (n + 1) i A v = actLeft (localAdjOp d n i A) v := by
  have hd1 : 0 < d + 1 := Nat.succ_pos d
  have hB : 0 < dimPow d (n - i - 2) := dimPow_pos d _
  have hB' : dimPow d (n + 1 - i - 2) = dimPow d (n - i - 2) * (d + 1) := by
    have hsub : n + 1 - i - 2 = (n - i - 2) + 1 := by omega
    rw [hsub]; rfl
  have hB'pos : 0 < dimPow d (n + 1 - i - 2) := dimPow_pos d _
  funext p
  dsimp only [localAdjOp, actLeft]
  rw [if_pos hB'pos, dif_pos hd1, if_pos hB]
  let B := dimPow d (n - i - 2)
  let P := (d + 1) * (d + 1)
  have hdiv : p.val / dimPow d (n + 1 - i - 2) = (p.val / (d + 1)) / B := by
    rw [hB', Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hmod : p.val % dimPow d (n + 1 - i - 2) = ((p.val / (d + 1)) % B) * (d + 1) + p.val % (d + 1) := by
    rw [hB', Nat.mul_comm]
    have h1 := Nat.div_add_mod p.val (d + 1)
    have h2 := Nat.div_add_mod (p.val / (d + 1)) B
    have h3 := Nat.div_add_mod p.val ((d + 1) * B)
    have h4 : p.val / ((d + 1) * B) = (p.val / (d + 1)) / B := (Nat.div_div_eq_div_mul p.val (d + 1) B).symm
    rw [h4] at h3
    have h5 : (d + 1) * B * ((p.val / (d + 1)) / B) + (((p.val / (d + 1)) % B) * (d + 1) + p.val % (d + 1)) = p.val := by
      calc (d + 1) * B * ((p.val / (d + 1)) / B) + (((p.val / (d + 1)) % B) * (d + 1) + p.val % (d + 1))
          = ((d + 1) * (B * ((p.val / (d + 1)) / B)) + (d + 1) * ((p.val / (d + 1)) % B)) + p.val % (d + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm ((p.val / (d + 1)) % B) (d + 1), Nat.add_assoc]
        _ = (d + 1) * (B * ((p.val / (d + 1)) / B) + (p.val / (d + 1)) % B) + p.val % (d + 1) := by
              rw [← Nat.mul_add]
        _ = (d + 1) * (p.val / (d + 1)) + p.val % (d + 1) := by rw [h2]
        _ = p.val := h1
    dsimp only [B] at h3 h5 ⊢; omega
  have hmidlt : (p.val / (d + 1)) / B % P < P := Nat.mod_lt _ (Nat.mul_pos hd1 hd1)
  have hmidlt' : p.val / dimPow d (n + 1 - i - 2) % P < P := by rw [hdiv]; exact hmidlt
  rw [dif_pos hmidlt', dif_pos hmidlt]
  have hmid_eq : (⟨p.val / dimPow d (n + 1 - i - 2) % P, hmidlt'⟩ : Fin P) =
      ⟨(p.val / (d + 1)) / B % P, hmidlt⟩ := by
    apply Fin.ext; dsimp only; rw [hdiv]
  rw [hmid_eq]
  congr 1
  funext qIdx
  have hidx_eq : (p.val / dimPow d (n + 1 - i - 2) / P * P + qIdx.val) * dimPow d (n + 1 - i - 2) +
        p.val % dimPow d (n + 1 - i - 2) =
      (((p.val / (d + 1)) / B / P * P + qIdx.val) * B + (p.val / (d + 1)) % B) * (d + 1) + p.val % (d + 1) := by
    rw [hdiv, hmod, hB', ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul]
  have hlt_iff : ((p.val / dimPow d (n + 1 - i - 2) / P * P + qIdx.val) * dimPow d (n + 1 - i - 2) +
        p.val % dimPow d (n + 1 - i - 2) < dimPow d (n + 1)) ↔
      (((p.val / (d + 1)) / B / P * P + qIdx.val) * B + (p.val / (d + 1)) % B < dimPow d n) := by
    rw [hidx_eq]
    have hrem : p.val % (d + 1) < d + 1 := Nat.mod_lt p.val hd1
    change _ * (d + 1) + _ < dimPow d n * (d + 1) ↔ _
    constructor
    · intro h
      exact Nat.lt_of_not_le (fun hle => by
        have := Nat.mul_le_mul_right (d + 1) hle
        omega)
    · intro h
      have h1 : (((p.val / (d + 1)) / B / P * P + qIdx.val) * B + (p.val / (d + 1)) % B) + 1 ≤ dimPow d n := h
      have h2 := Nat.mul_le_mul_right (d + 1) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
  by_cases hcond : ((p.val / (d + 1)) / B / P * P + qIdx.val) * B + (p.val / (d + 1)) % B < dimPow d n
  · have hcond' := hlt_iff.mpr hcond
    rw [dif_pos hcond', dif_pos hcond]
    congr 1; apply Fin.ext; dsimp only [flatIdx]; exact hidx_eq
  · have hcond' : ¬ ((p.val / dimPow d (n + 1 - i - 2) / P * P + qIdx.val) * dimPow d (n + 1 - i - 2) +
        p.val % dimPow d (n + 1 - i - 2) < dimPow d (n + 1)) := fun h => hcond (hlt_iff.mp h)
    rw [dif_neg hcond', dif_neg hcond]

/-- `actLeft` of a `UqEnd Mprev` is a `UqEnd M` when `IsTensorMod Mprev N M`. -/
private def actLeftEnd {q : k} {m n : Nat} {Mprev : UqMod k q m} {N : UqMod k q n}
    {M : UqMod k q (m * n)} (hM : IsTensorMod Mprev N M) (f : UqEnd Mprev) : UqEnd M where
  toFun := actLeft f.toFun
  lin := actLeft_lin f.lin
  commE := fun v => by
    rw [hM.1]
    dsimp only [tensorE]
    rw [(actLeft_lin f.lin).1]
    congr 1
    · dsimp only [tensorOp]
      rw [← actLeft_actRight_comm f.lin N.linK, actLeft_comp, actLeft_comp]
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (f.commE _) _
      · rfl
    · exact actLeft_actRight_comm f.lin N.linE v
  commF := fun v => by
    rw [hM.2.1]
    dsimp only [tensorF]
    rw [(actLeft_lin f.lin).1]
    congr 1
    · rw [actLeft_comp, actLeft_comp]
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (f.commF _) _
      · rfl
    · dsimp only [tensorOp]
      rw [← actLeft_actRight_comm f.lin N.linF, actLeft_comp, actLeft_comp]
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (f.commKinv _) _
      · rfl
  commK := fun v => by
    rw [hM.2.2.1]
    dsimp only [tensorK, tensorOp]
    rw [← actLeft_actRight_comm f.lin N.linK, actLeft_comp, actLeft_comp]
    funext p; dsimp only [actLeft]; split_ifs
    · exact congrFun (f.commK _) _
    · rfl
  commKinv := fun v => by
    rw [hM.2.2.2]
    dsimp only [tensorKinv, tensorOp]
    rw [← actLeft_actRight_comm f.lin N.linKinv, actLeft_comp, actLeft_comp]
    funext p; dsimp only [actLeft]; split_ifs
    · exact congrFun (f.commKinv _) _
    · rfl

/-- Helper: `localAdjOp d (m + 2) m A` acts on the last two factors of `((M_m ⊗ L(d)) ⊗ L(d))`. -/
private lemma localAdjOp_last_apply {d m : Nat}
    (A : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (v : Fin (dimPow d (m + 2)) → k)
    (h : Fin (dimPow d m)) (a b : Fin (d + 1)) :
    localAdjOp d (m + 2) m A v (flatIdx (flatIdx h a) b) =
      A (fun qIdx : Fin ((d + 1) * (d + 1)) =>
        v (flatIdx (flatIdx h ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                   ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩))
        (flatIdx a b) := by
  have hd1 : 0 < d + 1 := Nat.succ_pos d
  have hP : 0 < (d + 1) * (d + 1) := Nat.mul_pos hd1 hd1
  have hB : dimPow d (m + 2 - m - 2) = 1 := by
    have : m + 2 - m - 2 = 0 := by omega
    rw [this]; rfl
  dsimp only [localAdjOp]
  rw [hB, if_pos Nat.zero_lt_one]
  have hval : (flatIdx (flatIdx h a) b).val = h.val * ((d + 1) * (d + 1)) + (flatIdx a b).val := by
    dsimp only [flatIdx]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hdiv : (flatIdx (flatIdx h a) b).val / 1 / ((d + 1) * (d + 1)) = h.val := by
    rw [Nat.div_one, hval, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (flatIdx a b).isLt, Nat.add_zero]
  have hmod : (flatIdx (flatIdx h a) b).val / 1 % ((d + 1) * (d + 1)) = (flatIdx a b).val := by
    rw [Nat.div_one, hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (flatIdx a b).isLt]
  split_ifs with hmidlt
  · have hmid_eq : (⟨(flatIdx (flatIdx h a) b).val / 1 % ((d + 1) * (d + 1)), hmidlt⟩ : Fin ((d + 1) * (d + 1))) =
        flatIdx a b := Fin.ext hmod
    refine (congrArg (A _) hmid_eq).trans ?_
    apply congrFun; apply congrArg A
    funext qIdx
    have hqeq : h.val * ((d + 1) * (d + 1)) + qIdx.val =
        (flatIdx (flatIdx h ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                 ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val hd1⟩).val := by
      dsimp only [flatIdx]
      calc h.val * ((d + 1) * (d + 1)) + qIdx.val
          = h.val * (d + 1) * (d + 1) + ((d + 1) * (qIdx.val / (d + 1)) + qIdx.val % (d + 1)) := by
              rw [← Nat.mul_assoc, Nat.div_add_mod]
        _ = (h.val * (d + 1) + qIdx.val / (d + 1)) * (d + 1) + qIdx.val % (d + 1) := by
              rw [Nat.mul_comm (d + 1) (qIdx.val / (d + 1)), ← Nat.add_assoc, ← Nat.add_mul]
    have hidx_eq : ((flatIdx (flatIdx h a) b).val / 1 / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) * 1 +
        (flatIdx (flatIdx h a) b).val % 1 =
        (flatIdx (flatIdx h ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                 ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val hd1⟩).val := by
      rw [hdiv, Nat.mod_one, Nat.mul_one, Nat.add_zero]; exact hqeq
    split_ifs with hlt
    · exact congrArg v (Fin.ext hidx_eq)
    · exfalso; exact hlt (hidx_eq.symm ▸ (flatIdx _ _).isLt)
  · exfalso; exact hmidlt (Nat.mod_lt _ hP)

private def localAdjOp_last_comm {q : k} (hq : q ≠ 0) {d m : Nat}
    {Mm : UqMod k q (dimPow d m)} {Md1 Md2 : UqMod k q (d + 1)}
    {M1 : UqMod k q (dimPow d m * (d + 1))}
    {M2 : UqMod k q (dimPow d (m + 2))}
    (hMd1 : IsIrrepMod d Md1) (hMd2 : IsIrrepMod d Md2)
    (hM1 : IsTensorMod Mm Md1 M1) (hM2 : IsTensorMod M1 Md2 M2) :
    UqEnd M2 := by
  let L2 := mkTensorMod hq Md1 Md2
  have hL2 : IsTensorMod Md1 Md2 L2 := ⟨rfl, rfl, rfl, rfl⟩
  have hMd12 : Md1 = Md2 := by
    cases Md1; cases Md2
    rcases hMd1 with ⟨e1, f1, k1, ki1⟩
    rcases hMd2 with ⟨e2, f2, k2, ki2⟩
    dsimp only at e1 f1 k1 ki1 e2 f2 k2 ki2
    subst e1; subst f1; subst k1; subst ki1
    subst e2; subst f2; subst k2; subst ki2
    rfl
  let A : UqEnd L2 := tlCapCupEnd hq hMd1 (hMd12 ▸ hL2)
  let sliceAt (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) : Fin ((d + 1) * (d + 1)) → k :=
    fun qIdx => v (flatIdx (flatIdx h ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                           ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩)
  have hslice_flat : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      sliceAt v h (flatIdx a b) = v (flatIdx (flatIdx h a) b) := by
    intro v h a b; dsimp only [sliceAt]
    have hdiv : (a.val * (d + 1) + b.val) / (d + 1) = a.val := by
      rw [Nat.mul_comm a.val (d + 1), Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmod : (a.val * (d + 1) + b.val) % (d + 1) = b.val := by
      rw [Nat.mul_comm a.val (d + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    congr 1; apply Fin.ext; dsimp only [flatIdx]; rw [hdiv, hmod]
  have hloc : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      localAdjOp d (m + 2) m A.toFun v (flatIdx (flatIdx h a) b) = A.toFun (sliceAt v h) (flatIdx a b) :=
    fun v h a b => localAdjOp_last_apply A.toFun v h a b
  have hslice_loc : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)),
      sliceAt (localAdjOp d (m + 2) m A.toFun v) h = A.toFun (sliceAt v h) := by
    intro v h; funext qIdx
    let a : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
    let b : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩
    have hqeq : qIdx = flatIdx a b := by
      apply Fin.ext; dsimp only [flatIdx, a, b]; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
    rw [hqeq, hslice_flat, hloc]
  have hlin_comm : ∀ (G : (Fin (dimPow d m) → k) → (Fin (dimPow d m) → k))
      (H : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k)),
      IsKLinear G → (∀ w, A.toFun (H w) = H (A.toFun w)) →
      ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
        A.toFun (fun qIdx => G (fun r => H (sliceAt v r) qIdx) h) (flatIdx a b) =
        G (fun r => H (A.toFun (sliceAt v r)) (flatIdx a b)) h := by
    intro G H hG hAH v h a b
    have hexp : (fun qIdx => G (fun r => H (sliceAt v r) qIdx) h) =
        vFinSum (fun r : Fin (dimPow d m) => vSmul (G (vBasis r) h) (H (sliceAt v r))) := by
      funext qIdx
      dsimp only [vFinSum, vSmul]
      have hvec : (fun r => H (sliceAt v r) qIdx) =
          vFinSum (fun r : Fin (dimPow d m) => vSmul (H (sliceAt v r) qIdx) (vBasis r)) :=
        vBasis_decomp _
      rw [hvec, lin_vFinSum hG]
      dsimp only [vFinSum]
      apply finSum_congr; intro r
      rw [hG.2]; dsimp only [vSmul]; exact mul_comm _ _
    rw [hexp, lin_vFinSum A.lin]
    dsimp only [vFinSum]
    have hvecR : (fun r => H (A.toFun (sliceAt v r)) (flatIdx a b)) =
        vFinSum (fun r : Fin (dimPow d m) => vSmul (H (A.toFun (sliceAt v r)) (flatIdx a b)) (vBasis r)) :=
      vBasis_decomp _
    rw [hvecR, lin_vFinSum hG]
    dsimp only [vFinSum]
    apply finSum_congr; intro r
    rw [A.lin.2, hG.2, hAH]
    dsimp only [vSmul]; exact mul_comm _ _
  have hM2_K : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      M2.opK v (flatIdx (flatIdx h a) b) =
      Mm.opK (fun r => L2.opK (sliceAt v r) (flatIdx a b)) h := by
    intro v h a b
    rw [hM2.2.2.1]
    refine (tensorK_flatIdx M1 Md2 v (flatIdx h a) b).trans ?_
    rw [hM1.2.2.1, tensorK_flatIdx]
    congr 1; funext r
    change Md1.opK (fun s => Md2.opK (fun t => v (flatIdx (flatIdx r s) t)) b) a =
      tensorK Md1 Md2 (sliceAt v r) (flatIdx a b)
    rw [tensorK_flatIdx]
    congr 1; funext s; congr 1; funext t; exact (hslice_flat v r s t).symm
  have hM2_Kinv : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      M2.opKinv v (flatIdx (flatIdx h a) b) =
      Mm.opKinv (fun r => L2.opKinv (sliceAt v r) (flatIdx a b)) h := by
    intro v h a b
    rw [hM2.2.2.2]
    refine (tensorKinv_flatIdx M1 Md2 v (flatIdx h a) b).trans ?_
    rw [hM1.2.2.2, tensorKinv_flatIdx]
    congr 1; funext r
    change Md1.opKinv (fun s => Md2.opKinv (fun t => v (flatIdx (flatIdx r s) t)) b) a =
      tensorKinv Md1 Md2 (sliceAt v r) (flatIdx a b)
    rw [tensorKinv_flatIdx]
    congr 1; funext s; congr 1; funext t; exact (hslice_flat v r s t).symm
  have hM2_E : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      M2.opE v (flatIdx (flatIdx h a) b) =
      Mm.opE (fun r => L2.opK (sliceAt v r) (flatIdx a b)) h +
      L2.opE (sliceAt v h) (flatIdx a b) := by
    intro v h a b
    rw [hM2.1]
    refine (tensorE_flatIdx M1 Md2 v (flatIdx h a) b).trans ?_
    rw [hM1.1, tensorE_flatIdx]
    rw [add_assoc]
    congr 1
    · congr 1; funext r
      change Md1.opK (fun s => Md2.opK (fun t => v (flatIdx (flatIdx r s) t)) b) a =
        tensorK Md1 Md2 (sliceAt v r) (flatIdx a b)
      rw [tensorK_flatIdx]
      congr 1; funext s; congr 1; funext t; exact (hslice_flat v r s t).symm
    · change Md1.opE (fun s => Md2.opK (fun t => v (flatIdx (flatIdx h s) t)) b) a +
        Md2.opE (fun t => v (flatIdx (flatIdx h a) t)) b =
        tensorE Md1 Md2 (sliceAt v h) (flatIdx a b)
      rw [tensorE_flatIdx]
      congr 1
      · congr 1; funext s; congr 1; funext t; exact (hslice_flat v h s t).symm
      · congr 1; funext t; exact (hslice_flat v h a t).symm
  have hM2_F : ∀ (v : Fin (dimPow d (m + 2)) → k) (h : Fin (dimPow d m)) (a b : Fin (d + 1)),
      M2.opF v (flatIdx (flatIdx h a) b) =
      Mm.opF (fun r => sliceAt v r (flatIdx a b)) h +
      Mm.opKinv (fun r => L2.opF (sliceAt v r) (flatIdx a b)) h := by
    intro v h a b
    rw [hM2.2.1]
    refine (tensorF_flatIdx M1 Md2 v (flatIdx h a) b).trans ?_
    rw [hM1.2.1, tensorF_flatIdx, hM1.2.2.2, tensorKinv_flatIdx]
    rw [add_assoc]
    congr 1
    · congr 1; funext r; exact (hslice_flat v r a b).symm
    · change Mm.opKinv (fun r => Md1.opF (fun s => v (flatIdx (flatIdx r s) b)) a) h +
        Mm.opKinv (fun r => Md1.opKinv (fun s => Md2.opF (fun t => v (flatIdx (flatIdx r s) t)) b) a) h = _
      have hadd := congrFun (Mm.linKinv.1
        (fun r => Md1.opF (fun s => v (flatIdx (flatIdx r s) b)) a)
        (fun r => Md1.opKinv (fun s => Md2.opF (fun t => v (flatIdx (flatIdx r s) t)) b) a)) h
      dsimp only [vAdd] at hadd
      rw [← hadd]
      congr 1; funext r; dsimp only [vAdd]
      change Md1.opF (fun s => v (flatIdx (flatIdx r s) b)) a +
        Md1.opKinv (fun s => Md2.opF (fun t => v (flatIdx (flatIdx r s) t)) b) a =
        tensorF Md1 Md2 (sliceAt v r) (flatIdx a b)
      rw [tensorF_flatIdx]
      congr 1
      · congr 1; funext s; exact (hslice_flat v r s b).symm
      · congr 1; funext s; congr 1; funext t; exact (hslice_flat v r s t).symm
  have hdecomp : ∀ p : Fin (dimPow d (m + 2)),
      ∃ (h : Fin (dimPow d m)) (a b : Fin (d + 1)), p = flatIdx (flatIdx h a) b := by
    intro p
    have hd1 : 0 < d + 1 := Nat.succ_pos d
    let q1 := p.val / (d + 1)
    have hq1 : q1 < dimPow d m * (d + 1) :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m * (d + 1)) (d + 1) ▸ p.isLt)
    let h : Fin (dimPow d m) := ⟨q1 / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m) (d + 1) ▸ hq1)⟩
    let a : Fin (d + 1) := ⟨q1 % (d + 1), Nat.mod_lt q1 hd1⟩
    let b : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
    refine ⟨h, a, b, Fin.ext ?_⟩
    dsimp only [flatIdx, h, a, b, q1]
    have h1 := Nat.div_add_mod (p.val / (d + 1)) (d + 1)
    have h2 := Nat.div_add_mod p.val (d + 1)
    rw [Nat.mul_comm (p.val / (d + 1) / (d + 1)) (d + 1), h1, Nat.mul_comm (p.val / (d + 1)) (d + 1), h2]
  exact
    { toFun := localAdjOp d (m + 2) m A.toFun
      lin := localAdjOp_lin A.lin
      commE := fun v => by
        funext p; obtain ⟨h, a, b, rfl⟩ := hdecomp p
        refine (hloc (M2.opE v) h a b).trans (Eq.trans ?_ (hM2_E (localAdjOp d (m + 2) m A.toFun v) h a b).symm)
        have hsliceE : sliceAt (M2.opE v) h =
            vAdd (fun qIdx => Mm.opE (fun r => L2.opK (sliceAt v r) qIdx) h) (L2.opE (sliceAt v h)) := by
          funext qIdx
          let a' : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
          let b' : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩
          have hqeq : qIdx = flatIdx a' b' := by
            apply Fin.ext; dsimp only [flatIdx, a', b']; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
          rw [hqeq, hslice_flat, hM2_E]; rfl
        rw [hsliceE, A.lin.1]; dsimp only [vAdd]
        rw [hlin_comm Mm.opE L2.opK Mm.linE A.commK v h a b, A.commE]
        congr 1
        · congr 1; funext r; rw [hslice_loc]
        · rw [hslice_loc]
      commF := fun v => by
        funext p; obtain ⟨h, a, b, rfl⟩ := hdecomp p
        refine (hloc (M2.opF v) h a b).trans (Eq.trans ?_ (hM2_F (localAdjOp d (m + 2) m A.toFun v) h a b).symm)
        have hsliceF : sliceAt (M2.opF v) h =
            vAdd (fun qIdx => Mm.opF (fun r => sliceAt v r qIdx) h)
                 (fun qIdx => Mm.opKinv (fun r => L2.opF (sliceAt v r) qIdx) h) := by
          funext qIdx
          let a' : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
          let b' : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩
          have hqeq : qIdx = flatIdx a' b' := by
            apply Fin.ext; dsimp only [flatIdx, a', b']; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
          rw [hqeq, hslice_flat, hM2_F]; rfl
        rw [hsliceF, A.lin.1]; dsimp only [vAdd]
        rw [hlin_comm Mm.opF (fun w => w) Mm.linF (fun _ => rfl) v h a b,
            hlin_comm Mm.opKinv L2.opF Mm.linKinv A.commF v h a b]
        congr 1
        · congr 1; funext r; rw [hslice_loc]
        · congr 1; funext r; rw [hslice_loc]
      commK := fun v => by
        funext p; obtain ⟨h, a, b, rfl⟩ := hdecomp p
        refine (hloc (M2.opK v) h a b).trans (Eq.trans ?_ (hM2_K (localAdjOp d (m + 2) m A.toFun v) h a b).symm)
        have hsliceK : sliceAt (M2.opK v) h = fun qIdx => Mm.opK (fun r => L2.opK (sliceAt v r) qIdx) h := by
          funext qIdx
          let a' : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
          let b' : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩
          have hqeq : qIdx = flatIdx a' b' := by
            apply Fin.ext; dsimp only [flatIdx, a', b']; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
          rw [hqeq, hslice_flat, hM2_K]
        rw [hsliceK, hlin_comm Mm.opK L2.opK Mm.linK A.commK v h a b]
        congr 1; funext r; rw [hslice_loc]
      commKinv := fun v => by
        funext p; obtain ⟨h, a, b, rfl⟩ := hdecomp p
        refine (hloc (M2.opKinv v) h a b).trans (Eq.trans ?_ (hM2_Kinv (localAdjOp d (m + 2) m A.toFun v) h a b).symm)
        have hsliceKi : sliceAt (M2.opKinv v) h = fun qIdx => Mm.opKinv (fun r => L2.opKinv (sliceAt v r) qIdx) h := by
          funext qIdx
          let a' : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
          let b' : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val (Nat.succ_pos d)⟩
          have hqeq : qIdx = flatIdx a' b' := by
            apply Fin.ext; dsimp only [flatIdx, a', b']; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
          rw [hqeq, hslice_flat, hM2_Kinv]
        rw [hsliceKi, hlin_comm Mm.opKinv L2.opKinv Mm.linKinv A.commKinv v h a b]
        congr 1; funext r; rw [hslice_loc] }

/-- Construct the `U_q(sl_2)`-endomorphism `e_i^(d)` on `L(d)^{⊗ n}` for all `d, n` and `i + 1 < n`. -/
private lemma exists_tlGen {q : k} (hq : q ≠ 0) (d : Nat) :
    ∀ (n : Nat) (M : UqMod k q (dimPow d n)), IsTensorPowMod d n M →
      ∀ (i : Nat), i + 1 < n →
        ∃ E : UqEnd M, ∀ v, E.toFun v = localAdjOp d n i (tlCapCupFun q d) v
  | 0, _, _, _, hi => absurd hi (by omega)
  | 1, _, _, _, hi => absurd hi (by omega)
  | m + 2, M, hM, i, _ => by
    rcases hM with ⟨M1, Md2, hM1, hMd2, hten2⟩
    by_cases hlt : i + 1 < m + 1
    · obtain ⟨Eprev, hEprev⟩ := exists_tlGen hq d (m + 1) M1 hM1 i hlt
      refine ⟨actLeftEnd hten2 Eprev, fun v => ?_⟩
      dsimp only [actLeftEnd]
      rw [localAdjOp_succ_eq_actLeft hlt]
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (hEprev _) _
      · rfl
    · have him : i = m := by omega
      subst him
      rcases hM1 with ⟨Mm, Md1, _, hMd1, hten1⟩
      exact ⟨localAdjOp_last_comm hq hMd1 hMd2 hten1 hten2, fun _ => rfl⟩

/-! ### Temperley–Lieb relations on `localAdjOp d n i (tlCapCupFun q d)` -/

private lemma localAdjOp_comp {d n i : Nat} (hi : i + 1 < n)
    (A B : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (v : Fin (dimPow d n) → k) :
    localAdjOp d n i A (localAdjOp d n i B v) = localAdjOp d n i (fun w => A (B w)) v := by
  induction n with
  | zero => exact absurd hi (by omega)
  | succ n ihn =>
    by_cases hlt : i + 1 < n
    · rw [localAdjOp_succ_eq_actLeft hlt, localAdjOp_succ_eq_actLeft hlt,
          localAdjOp_succ_eq_actLeft hlt]
      refine (actLeft_comp (m := dimPow d n) (n := d + 1) (localAdjOp d n i A) (localAdjOp d n i B) v).trans ?_
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (ihn hlt _) _
      · rfl
    · cases n with
      | zero => exact absurd hi (by omega)
      | succ m =>
        have him : i = m := by omega
        subst i
        funext p
        have hd1 : 0 < d + 1 := Nat.succ_pos d
        let q1 := p.val / (d + 1)
        have hq1 : q1 < dimPow d m * (d + 1) :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m * (d + 1)) (d + 1) ▸ p.isLt)
        let h : Fin (dimPow d m) := ⟨q1 / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m) (d + 1) ▸ hq1)⟩
        let a : Fin (d + 1) := ⟨q1 % (d + 1), Nat.mod_lt q1 hd1⟩
        let b : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
        have hp : p = flatIdx (flatIdx h a) b := by
          apply Fin.ext; dsimp only [flatIdx, h, a, b, q1]
          have h1 := Nat.div_add_mod (p.val / (d + 1)) (d + 1)
          have h2 := Nat.div_add_mod p.val (d + 1)
          rw [Nat.mul_comm (p.val / (d + 1) / (d + 1)) (d + 1), h1, Nat.mul_comm (p.val / (d + 1)) (d + 1), h2]
        rw [hp]
        change localAdjOp d (m + 2) m A (localAdjOp d (m + 2) m B v) (flatIdx (flatIdx h a) b) = localAdjOp d (m + 2) m (fun w => A (B w)) v (flatIdx (flatIdx h a) b)
        rw [localAdjOp_last_apply, localAdjOp_last_apply]
        congr 1; funext qIdx
        let a' : Fin (d + 1) := ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩
        let b' : Fin (d + 1) := ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val hd1⟩
        have hqeq : qIdx = flatIdx a' b' := by
          apply Fin.ext; dsimp only [flatIdx, a', b']; rw [Nat.mul_comm (qIdx.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod qIdx.val (d + 1)).symm
        rw [localAdjOp_last_apply, ← hqeq]

private lemma localAdjOp_idemp {q : k} (hq : IsGenericQ q) {d n i : Nat} (hi : i + 1 < n)
    (v : Fin (dimPow d n) → k) :
    localAdjOp d n i (tlCapCupFun q d) (localAdjOp d n i (tlCapCupFun q d) v) =
    vSmul (qInt q (d + 1)) (localAdjOp d n i (tlCapCupFun q d) v) := by
  rw [localAdjOp_comp hi]
  have hfn : (fun w => tlCapCupFun q d (tlCapCupFun q d w)) =
      (fun w => vSmul (qInt q (d + 1)) (tlCapCupFun q d w)) :=
    funext (tlCapCupFun_idemp hq d)
  rw [hfn]
  funext p; dsimp only [localAdjOp, vSmul]
  split_ifs; rfl; exact (mul_zero _).symm; exact (mul_zero _).symm

private lemma localAdjOp_far_comm {d n i j : Nat} (hi : i + 1 < n) (hj : j + 1 < n)
    (hfar : i + 2 ≤ j)
    (A B : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (hA : IsKLinear A) (hB : IsKLinear B)
    (v : Fin (dimPow d n) → k) :
    localAdjOp d n i A (localAdjOp d n j B v) = localAdjOp d n j B (localAdjOp d n i A v) := by
  induction n with
  | zero => exact absurd hj (by omega)
  | succ n ihn =>
    by_cases hlt : j + 1 < n
    · have hi' : i + 1 < n := by omega
      rw [localAdjOp_succ_eq_actLeft hi', localAdjOp_succ_eq_actLeft hlt,
          localAdjOp_succ_eq_actLeft hlt, localAdjOp_succ_eq_actLeft hi']
      refine (actLeft_comp (m := dimPow d n) (n := d + 1) (localAdjOp d n i A) (localAdjOp d n j B) v).trans ?_
      refine Eq.trans ?_ (actLeft_comp (m := dimPow d n) (n := d + 1) (localAdjOp d n j B) (localAdjOp d n i A) v).symm
      funext p; dsimp only [actLeft]; split_ifs
      · exact congrFun (ihn hi' hlt _) _
      · rfl
    · cases n with
      | zero => exact absurd hj (by omega)
      | succ m =>
        have hjm : j = m := by omega
        subst j
        have hi_m : i + 1 < m := by omega
        have hi_m1 : i + 1 < m + 1 := by omega
        rw [localAdjOp_succ_eq_actLeft hi_m1, localAdjOp_succ_eq_actLeft hi_m1]
        have hi_act2 : ∀ w : Fin (dimPow d (m + 2)) → k,
            actLeft (localAdjOp d (m + 1) i A) w =
            actLeft (actLeft (localAdjOp d m i A)) w := by
          intro w; congr 1; funext u; exact localAdjOp_succ_eq_actLeft hi_m A u
        rw [hi_act2, hi_act2]
        let G := localAdjOp d m i A
        have hG : IsKLinear G := localAdjOp_lin hA
        funext p
        have hd1 : 0 < d + 1 := Nat.succ_pos d
        let q1 := p.val / (d + 1)
        have hq1 : q1 < dimPow d m * (d + 1) :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m * (d + 1)) (d + 1) ▸ p.isLt)
        let h : Fin (dimPow d m) := ⟨q1 / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m) (d + 1) ▸ hq1)⟩
        let a : Fin (d + 1) := ⟨q1 % (d + 1), Nat.mod_lt q1 hd1⟩
        let b : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
        have hp : p = flatIdx (flatIdx h a) b := by
          apply Fin.ext; dsimp only [flatIdx, h, a, b, q1]
          have h1 := Nat.div_add_mod (p.val / (d + 1)) (d + 1)
          have h2 := Nat.div_add_mod p.val (d + 1)
          rw [Nat.mul_comm (p.val / (d + 1) / (d + 1)) (d + 1), h1, Nat.mul_comm (p.val / (d + 1)) (d + 1), h2]
        have hact2_flat : ∀ (w : Fin (dimPow d (m + 2)) → k) (h' : Fin (dimPow d m)) (a' b' : Fin (d + 1)),
            actLeft (actLeft G) w (flatIdx (flatIdx h' a') b') =
            G (fun r => w (flatIdx (flatIdx r a') b')) h' := by
          intro w h' a' b'
          have h1 := actLeft_flatIdx (m := dimPow d m * (d + 1)) (n := d + 1) (actLeft (m := dimPow d m) (n := d + 1) G) w (flatIdx h' a') b'
          have h2 := actLeft_flatIdx (m := dimPow d m) (n := d + 1) G (fun r => w (flatIdx r b')) h' a'
          exact h1.trans h2
        rw [hp, hact2_flat]
        refine Eq.trans ?_ (localAdjOp_last_apply B (actLeft (actLeft G) v) h a b).symm
        let sl (r : Fin (dimPow d m)) : Fin ((d + 1) * (d + 1)) → k :=
          fun qIdx => v (flatIdx (flatIdx r ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                                 ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val hd1⟩)
        have hL : (fun r : Fin (dimPow d m) => localAdjOp d (m + 2) m B v (flatIdx (flatIdx r a) b)) =
            (fun r => B (sl r) (flatIdx a b)) := by
          funext r; exact localAdjOp_last_apply B v r a b
        have hR : (fun qIdx : Fin ((d + 1) * (d + 1)) =>
            actLeft (actLeft G) v (flatIdx (flatIdx h ⟨qIdx.val / (d + 1), Nat.div_lt_of_lt_mul qIdx.isLt⟩)
                                           ⟨qIdx.val % (d + 1), Nat.mod_lt qIdx.val hd1⟩)) =
            vFinSum (fun r : Fin (dimPow d m) => vSmul (G (vBasis r) h) (sl r)) := by
          funext qIdx
          rw [hact2_flat]
          dsimp only [vFinSum, vSmul]
          have hvec : (fun r => sl r qIdx) = vFinSum (fun r : Fin (dimPow d m) => vSmul (sl r qIdx) (vBasis r)) :=
            vBasis_decomp _
          change G (fun r => sl r qIdx) h = _
          rw [hvec, lin_vFinSum hG]; dsimp only [vFinSum]
          apply finSum_congr; intro r; rw [hG.2]; dsimp only [vSmul]; exact mul_comm _ _
        have hL' := congrArg (fun f => G f h) hL
        have hR' := congrArg (fun f => B f (flatIdx a b)) hR
        refine hL'.trans (Eq.trans ?_ hR'.symm)
        rw [lin_vFinSum hB]
        have hvecL : (fun r => B (sl r) (flatIdx a b)) =
            vFinSum (fun r : Fin (dimPow d m) => vSmul (B (sl r) (flatIdx a b)) (vBasis r)) :=
          vBasis_decomp _
        rw [hvecL, lin_vFinSum hG]
        dsimp only [vFinSum]
        apply finSum_congr; intro r
        rw [hG.2, hB.2]; dsimp only [vSmul]; exact mul_comm _ _

private lemma localAdjOp_braid {q : k} (hq : q ≠ 0) {d n i : Nat}
    (hi : i + 1 < n) (hi1 : i + 2 < n) (v : Fin (dimPow d n) → k) :
    localAdjOp d n i (tlCapCupFun q d)
      (localAdjOp d n (i + 1) (tlCapCupFun q d)
        (localAdjOp d n i (tlCapCupFun q d) v)) =
      localAdjOp d n i (tlCapCupFun q d) v ∧
    localAdjOp d n (i + 1) (tlCapCupFun q d)
      (localAdjOp d n i (tlCapCupFun q d)
        (localAdjOp d n (i + 1) (tlCapCupFun q d) v)) =
      localAdjOp d n (i + 1) (tlCapCupFun q d) v := by
  induction n with
  | zero => exact absurd hi1 (by omega)
  | succ n ihn =>
    by_cases hlt : i + 2 < n
    · have hi' : i + 1 < n := by omega
      constructor
      · rw [localAdjOp_succ_eq_actLeft hi', localAdjOp_succ_eq_actLeft hlt,
            localAdjOp_succ_eq_actLeft hi']
        have h1 := actLeft_comp (m := dimPow d n) (n := d + 1)
          (localAdjOp d n i (tlCapCupFun q d)) (localAdjOp d n (i + 1) (tlCapCupFun q d))
          (actLeft (m := dimPow d n) (n := d + 1) (localAdjOp d n i (tlCapCupFun q d)) v)
        have h2 := actLeft_comp (m := dimPow d n) (n := d + 1)
          (fun x => localAdjOp d n i (tlCapCupFun q d) (localAdjOp d n (i + 1) (tlCapCupFun q d) x))
          (localAdjOp d n i (tlCapCupFun q d)) v
        refine (h1.trans h2).trans ?_
        funext p; dsimp only [actLeft]; split_ifs
        · exact congrFun (ihn hi' hlt _).1 _
        · rfl
      · rw [localAdjOp_succ_eq_actLeft hlt, localAdjOp_succ_eq_actLeft hi',
            localAdjOp_succ_eq_actLeft hlt]
        have h1 := actLeft_comp (m := dimPow d n) (n := d + 1)
          (localAdjOp d n (i + 1) (tlCapCupFun q d)) (localAdjOp d n i (tlCapCupFun q d))
          (actLeft (m := dimPow d n) (n := d + 1) (localAdjOp d n (i + 1) (tlCapCupFun q d)) v)
        have h2 := actLeft_comp (m := dimPow d n) (n := d + 1)
          (fun x => localAdjOp d n (i + 1) (tlCapCupFun q d) (localAdjOp d n i (tlCapCupFun q d) x))
          (localAdjOp d n (i + 1) (tlCapCupFun q d)) v
        refine (h1.trans h2).trans ?_
        funext p; dsimp only [actLeft]; split_ifs
        · exact congrFun (ihn hi' hlt _).2 _
        · rfl
    · cases n with
      | zero => exact absurd hi1 (by omega)
      | succ n1 =>
        cases n1 with
        | zero => exact absurd hi1 (by omega)
        | succ m =>
          have him : i = m := by omega
          subst i
          have hd1 : 0 < d + 1 := Nat.succ_pos d
          have hdecomp3 : ∀ p : Fin (dimPow d (m + 3)),
              ∃ (h : Fin (dimPow d m)) (a b c : Fin (d + 1)),
                p = flatIdx (flatIdx (flatIdx h a) b) c := by
            intro p
            let q1 := p.val / (d + 1)
            have hq1 : q1 < dimPow d (m + 2) :=
              Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d (m + 2)) (d + 1) ▸ p.isLt)
            let q2 := q1 / (d + 1)
            have hq2 : q2 < dimPow d (m + 1) :=
              Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d (m + 1)) (d + 1) ▸ hq1)
            let h : Fin (dimPow d m) := ⟨q2 / (d + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm (dimPow d m) (d + 1) ▸ hq2)⟩
            let a : Fin (d + 1) := ⟨q2 % (d + 1), Nat.mod_lt q2 hd1⟩
            let b : Fin (d + 1) := ⟨q1 % (d + 1), Nat.mod_lt q1 hd1⟩
            let c : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
            refine ⟨h, a, b, c, Fin.ext ?_⟩
            dsimp only [flatIdx, h, a, b, c, q2, q1]
            have h1 := Nat.div_add_mod (p.val / (d + 1) / (d + 1)) (d + 1)
            have h2 := Nat.div_add_mod (p.val / (d + 1)) (d + 1)
            have h3 := Nat.div_add_mod p.val (d + 1)
            rw [Nat.mul_comm (p.val / (d + 1) / (d + 1) / (d + 1)) (d + 1), h1,
                Nat.mul_comm (p.val / (d + 1) / (d + 1)) (d + 1), h2,
                Nat.mul_comm (p.val / (d + 1)) (d + 1), h3]
          have hem : ∀ (w : Fin (dimPow d (m + 3)) → k) (h : Fin (dimPow d m)) (a b c : Fin (d + 1)),
              localAdjOp d (m + 3) m (tlCapCupFun q d) w (flatIdx (flatIdx (flatIdx h a) b) c) =
              if a.val + b.val = d then
                finSum (fun r : Fin (d + 1) =>
                  capCoeff q d r.val * w (flatIdx (flatIdx (flatIdx h r) ⟨d - r.val, by omega⟩) c)) *
                cupCoeff q d a.val
              else 0 := by
            intro w h a b c
            rw [localAdjOp_succ_eq_actLeft (by omega)]
            have h1 := actLeft_flatIdx (m := dimPow d (m + 2)) (n := d + 1) (localAdjOp d (m + 2) m (tlCapCupFun q d)) w (flatIdx (flatIdx h a) b) c
            rw [h1, localAdjOp_last_apply]
            rw [tlCapCupFun_eq_smul]; dsimp only [vSmul, capFun]
            rw [cupVec_flatIdx]
            have hcap : finSum (fun r : Fin (d + 1) =>
                capCoeff q d r.val *
                  w (flatIdx (flatIdx (flatIdx h
                    ⟨(flatIdx r (⟨d - r.val, by omega⟩ : Fin (d + 1))).val / (d + 1),
                      Nat.div_lt_of_lt_mul (flatIdx r (⟨d - r.val, by omega⟩ : Fin (d + 1))).isLt⟩)
                    ⟨(flatIdx r (⟨d - r.val, by omega⟩ : Fin (d + 1))).val % (d + 1), Nat.mod_lt _ hd1⟩) c)) =
                finSum (fun r : Fin (d + 1) =>
                  capCoeff q d r.val * w (flatIdx (flatIdx (flatIdx h r) ⟨d - r.val, by omega⟩) c)) := by
              apply finSum_congr; intro r
              congr 2; apply Fin.ext; dsimp only [flatIdx]
              have hdiv : (r.val * (d + 1) + (d - r.val)) / (d + 1) = r.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hd1, Nat.div_eq_of_lt (by omega), Nat.add_zero]
              have hmod : (r.val * (d + 1) + (d - r.val)) % (d + 1) = d - r.val := by
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rw [hdiv, hmod]
            rw [hcap]
            split_ifs; rfl; exact mul_zero _
          have hem1 : ∀ (w : Fin (dimPow d (m + 3)) → k) (h : Fin (dimPow d m)) (a b c : Fin (d + 1)),
              localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) w (flatIdx (flatIdx (flatIdx h a) b) c) =
              if b.val + c.val = d then
                finSum (fun s : Fin (d + 1) =>
                  capCoeff q d s.val * w (flatIdx (flatIdx (flatIdx h a) s) ⟨d - s.val, by omega⟩)) *
                cupCoeff q d b.val
              else 0 := by
            intro w h a b c
            rw [localAdjOp_last_apply (m := m + 1) (h := flatIdx h a)]
            rw [tlCapCupFun_eq_smul]; dsimp only [vSmul, capFun]
            rw [cupVec_flatIdx]
            have hcap : finSum (fun s : Fin (d + 1) =>
                capCoeff q d s.val *
                  w (flatIdx (flatIdx (flatIdx h a)
                    ⟨(flatIdx s (⟨d - s.val, by omega⟩ : Fin (d + 1))).val / (d + 1),
                      Nat.div_lt_of_lt_mul (flatIdx s (⟨d - s.val, by omega⟩ : Fin (d + 1))).isLt⟩)
                    ⟨(flatIdx s (⟨d - s.val, by omega⟩ : Fin (d + 1))).val % (d + 1), Nat.mod_lt _ hd1⟩)) =
                finSum (fun s : Fin (d + 1) =>
                  capCoeff q d s.val * w (flatIdx (flatIdx (flatIdx h a) s) ⟨d - s.val, by omega⟩)) := by
              apply finSum_congr; intro s
              congr 2; apply Fin.ext; dsimp only [flatIdx]
              have hdiv : (s.val * (d + 1) + (d - s.val)) / (d + 1) = s.val := by
                rw [Nat.mul_comm s.val (d + 1), Nat.mul_add_div hd1, Nat.div_eq_of_lt (show d - s.val < d + 1 by omega), Nat.add_zero]
              have hmod : (s.val * (d + 1) + (d - s.val)) % (d + 1) = d - s.val := by
                rw [Nat.mul_comm s.val (d + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (show d - s.val < d + 1 by omega)]
              rw [hdiv, hmod]
            rw [hcap]
            split_ifs; rfl; exact mul_zero _
          constructor
          · funext p; obtain ⟨h, a, b, c, rfl⟩ := hdecomp3 p
            change localAdjOp d (m + 3) m (tlCapCupFun q d) (localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) (localAdjOp d (m + 3) m (tlCapCupFun q d) v)) (flatIdx (flatIdx (flatIdx h a) b) c) = localAdjOp d (m + 3) m (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h a) b) c)
            rw [hem, hem]
            by_cases hab : a.val + b.val = d
            · rw [if_pos hab, if_pos hab]
              congr 1
              rw [finSum_congr (g := fun r : Fin (d + 1) =>
                if c = r then
                  capCoeff q d c.val *
                    (finSum (fun s : Fin (d + 1) =>
                      capCoeff q d s.val *
                        localAdjOp d (m + 3) m (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h c) s) ⟨d - s.val, by omega⟩)) *
                     cupCoeff q d (d - c.val))
                else 0)]
              · rw [finSum_ite_eq c]
                let dc : Fin (d + 1) := ⟨d - c.val, by omega⟩
                have hs_sum : finSum (fun s : Fin (d + 1) =>
                    capCoeff q d s.val *
                      localAdjOp d (m + 3) m (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h c) s) ⟨d - s.val, by omega⟩)) =
                    capCoeff q d (d - c.val) *
                      (finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h t) ⟨d - t.val, by omega⟩) c)) *
                       cupCoeff q d c.val) := by
                  rw [finSum_congr (g := fun s : Fin (d + 1) =>
                    if dc = s then
                      capCoeff q d (d - c.val) *
                        (finSum (fun t : Fin (d + 1) =>
                          capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h t) ⟨d - t.val, by omega⟩) c)) *
                         cupCoeff q d c.val)
                    else 0)]
                  · exact finSum_ite_eq dc _
                  · intro s
                    rw [hem]
                    by_cases hsc : dc = s
                    · subst hsc
                      have hsum : c.val + dc.val = d := by dsimp only [dc]; omega
                      have hddc : (⟨d - dc.val, by omega⟩ : Fin (d + 1)) = c := by
                        apply Fin.ext; dsimp only [dc]; omega
                      rw [if_pos rfl, if_pos hsum, hddc]
                    · have hne : ¬ (c.val + s.val = d) := by
                        intro heq; apply hsc; apply Fin.ext; dsimp only [dc]; omega
                      rw [if_neg hsc, if_neg hne, mul_zero]
                rw [hs_sum]
                have hsnk := cupCoeff_capCoeff_snake hq d c.val (by omega)
                calc capCoeff q d c.val *
                      (capCoeff q d (d - c.val) *
                        (finSum (fun t : Fin (d + 1) =>
                          capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h t) ⟨d - t.val, by omega⟩) c)) *
                         cupCoeff q d c.val) *
                       cupCoeff q d (d - c.val))
                    = (cupCoeff q d c.val * capCoeff q d (d - c.val) * (cupCoeff q d (d - c.val) * capCoeff q d c.val)) *
                      finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h t) ⟨d - t.val, by omega⟩) c)) := by ac_rfl
                  _ = finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h t) ⟨d - t.val, by omega⟩) c)) := by
                      rw [hsnk, one_mul]
              · intro r
                rw [hem1]
                by_cases hrc : c = r
                · subst hrc
                  have hsum : (⟨d - c.val, by omega⟩ : Fin (d + 1)).val + c.val = d := by dsimp only; omega
                  rw [if_pos rfl, if_pos hsum]
                · have hne : ¬ ((⟨d - r.val, by omega⟩ : Fin (d + 1)).val + c.val = d) := by
                    intro heq; apply hrc; apply Fin.ext; dsimp only at heq; omega
                  rw [if_neg hrc, if_neg hne, mul_zero]
            · rw [if_neg hab, if_neg hab]
          · funext p; obtain ⟨h, a, b, c, rfl⟩ := hdecomp3 p
            change localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) (localAdjOp d (m + 3) m (tlCapCupFun q d) (localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) v)) (flatIdx (flatIdx (flatIdx h a) b) c) = localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h a) b) c)
            rw [hem1, hem1]
            by_cases hbc : b.val + c.val = d
            · rw [if_pos hbc, if_pos hbc]
              congr 1
              let da : Fin (d + 1) := ⟨d - a.val, by omega⟩
              rw [finSum_congr (g := fun s : Fin (d + 1) =>
                if da = s then
                  capCoeff q d (d - a.val) *
                    (finSum (fun r : Fin (d + 1) =>
                      capCoeff q d r.val *
                        localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h r) ⟨d - r.val, by omega⟩) a)) *
                     cupCoeff q d a.val)
                else 0)]
              · rw [finSum_ite_eq da]
                have hr_sum : finSum (fun r : Fin (d + 1) =>
                    capCoeff q d r.val *
                      localAdjOp d (m + 3) (m + 1) (tlCapCupFun q d) v (flatIdx (flatIdx (flatIdx h r) ⟨d - r.val, by omega⟩) a)) =
                    capCoeff q d a.val *
                      (finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h a) t) ⟨d - t.val, by omega⟩)) *
                       cupCoeff q d (d - a.val)) := by
                  rw [finSum_congr (g := fun r : Fin (d + 1) =>
                    if a = r then
                      capCoeff q d a.val *
                        (finSum (fun t : Fin (d + 1) =>
                          capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h a) t) ⟨d - t.val, by omega⟩)) *
                         cupCoeff q d (d - a.val))
                    else 0)]
                  · exact finSum_ite_eq a _
                  · intro r
                    rw [hem1]
                    by_cases hra : a = r
                    · subst hra
                      have hsum : (⟨d - a.val, by omega⟩ : Fin (d + 1)).val + a.val = d := by dsimp only; omega
                      rw [if_pos rfl, if_pos hsum]
                    · have hne : ¬ ((⟨d - r.val, by omega⟩ : Fin (d + 1)).val + a.val = d) := by
                        intro heq; apply hra; apply Fin.ext; dsimp only at heq; omega
                      rw [if_neg hra, if_neg hne, mul_zero]
                rw [hr_sum]
                have hsnk := cupCoeff_capCoeff_snake hq d a.val (by omega)
                calc capCoeff q d (d - a.val) *
                      (capCoeff q d a.val *
                        (finSum (fun t : Fin (d + 1) =>
                          capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h a) t) ⟨d - t.val, by omega⟩)) *
                         cupCoeff q d (d - a.val)) *
                       cupCoeff q d a.val)
                    = (cupCoeff q d a.val * capCoeff q d (d - a.val) * (cupCoeff q d (d - a.val) * capCoeff q d a.val)) *
                      finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h a) t) ⟨d - t.val, by omega⟩)) := by ac_rfl
                  _ = finSum (fun t : Fin (d + 1) =>
                        capCoeff q d t.val * v (flatIdx (flatIdx (flatIdx h a) t) ⟨d - t.val, by omega⟩)) := by
                      rw [hsnk, one_mul]
              · intro s
                rw [hem]
                by_cases hsa : da = s
                · subst hsa
                  have hsum : a.val + da.val = d := by dsimp only [da]; omega
                  have hdda : (⟨d - da.val, by omega⟩ : Fin (d + 1)) = a := by
                    apply Fin.ext; dsimp only [da]; omega
                  rw [if_pos rfl, if_pos hsum, hdda]
                · have hne : ¬ (a.val + s.val = d) := by
                    intro heq; apply hsa; apply Fin.ext; dsimp only [da]; omega
                  rw [if_neg hsa, if_neg hne, mul_zero]
            · rw [if_neg hbc, if_neg hbc]

private lemma part3_tl {q : k} (hq : IsGenericQ q) (d n : Nat)
    (M : UqMod k q (dimPow d n)) (hM : IsTensorPowMod d n M) :
    ∃ e : ∀ (i : Nat), i + 1 < n → UqEnd M,
      (∀ i hi v, (e i hi).toFun v = localAdjOp d n i (tlCapCupFun q d) v) ∧
      (∀ i hi, UqHomEq (uqComp (e i hi) (e i hi)) (uqSmul (qInt q (d + 1)) (e i hi))) ∧
      (∀ i (hi : i + 1 < n) (hi1 : i + 2 < n),
        UqHomEq (uqComp (e i hi) (uqComp (e (i + 1) hi1) (e i hi))) (e i hi) ∧
        UqHomEq (uqComp (e (i + 1) hi1) (uqComp (e i hi) (e (i + 1) hi1))) (e (i + 1) hi1)) ∧
      (∀ i j (hi : i + 1 < n) (hj : j + 1 < n),
        i + 2 ≤ j → UqHomEq (uqComp (e i hi) (e j hj)) (uqComp (e j hj) (e i hi))) := by
  let e : ∀ (i : Nat), i + 1 < n → UqEnd M :=
    fun i hi => Classical.choose (exists_tlGen hq.1 d n M hM i hi)
  have he : ∀ i hi v, (e i hi).toFun v = localAdjOp d n i (tlCapCupFun q d) v :=
    fun i hi => Classical.choose_spec (exists_tlGen hq.1 d n M hM i hi)
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro i hi v
    dsimp only [uqComp, uqSmul]
    rw [he i hi, he i hi]
    exact localAdjOp_idemp hq hi v
  · intro i hi hi1
    constructor
    · intro v; dsimp only [uqComp]
      rw [he i hi, he (i + 1) hi1, he i hi]
      exact (localAdjOp_braid hq.1 hi hi1 v).1
    · intro v; dsimp only [uqComp]
      rw [he (i + 1) hi1, he i hi, he (i + 1) hi1]
      exact (localAdjOp_braid hq.1 hi hi1 v).2
  · intro i j hi hj hfar v
    dsimp only [uqComp]
    rw [he i hi, he j hj, he j hj, he i hi]
    exact localAdjOp_far_comm hi hj hfar (tlCapCupFun q d) (tlCapCupFun q d)
      (tlCapCupFun_lin q d) (tlCapCupFun_lin q d) v

-- =============================================================================
-- Section 5: Part 4 — Explicit bases for `A_{1,2}`, `A_{1,3}`, and `A_{2,2}`
-- =============================================================================

private lemma trivial_tensor_irrep {q : k} {d : Nat}
    {M0 : UqMod k q 1} {Md : UqMod k q (d + 1)} {M1 : UqMod k q (1 * (d + 1))}
    (hM0 : IsTrivialMod M0) (hMd : IsIrrepMod d Md) (hM1 : IsTensorMod M0 Md M1) :
    ∀ (v : Fin (1 * (d + 1)) → k) (r : Fin (d + 1)),
      M1.opE v (flatIdx ⟨0, Nat.zero_lt_one⟩ r) = irrepE q d (fun s => v (flatIdx ⟨0, Nat.zero_lt_one⟩ s)) r ∧
      M1.opF v (flatIdx ⟨0, Nat.zero_lt_one⟩ r) = irrepF d (fun s => v (flatIdx ⟨0, Nat.zero_lt_one⟩ s)) r ∧
      M1.opK v (flatIdx ⟨0, Nat.zero_lt_one⟩ r) = irrepK q d (fun s => v (flatIdx ⟨0, Nat.zero_lt_one⟩ s)) r ∧
      M1.opKinv v (flatIdx ⟨0, Nat.zero_lt_one⟩ r) = irrepKinv q d (fun s => v (flatIdx ⟨0, Nat.zero_lt_one⟩ s)) r := by
  intro v r
  have hE0 : ∀ w : Fin 1 → k, M0.opE w ⟨0, Nat.zero_lt_one⟩ = 0 := by
    intro w; rw [hM0.1]; dsimp only [irrepE]; rw [dif_neg (by omega)]
  have hF0 : ∀ w : Fin 1 → k, M0.opF w ⟨0, Nat.zero_lt_one⟩ = 0 := by
    intro w; rw [hM0.2.1]; dsimp only [irrepF]; rw [dif_neg (by omega)]
  have hK0 : ∀ w : Fin 1 → k, M0.opK w ⟨0, Nat.zero_lt_one⟩ = w ⟨0, Nat.zero_lt_one⟩ := by
    intro w; rw [hM0.2.2.1]; dsimp only [irrepK]
    change qPow q 0 * w ⟨0, Nat.zero_lt_one⟩ = _; rw [qPow_zero, one_mul]
  have hKi0 : ∀ w : Fin 1 → k, M0.opKinv w ⟨0, Nat.zero_lt_one⟩ = w ⟨0, Nat.zero_lt_one⟩ := by
    intro w; rw [hM0.2.2.2]; dsimp only [irrepKinv]
    change qPow q 0 * w ⟨0, Nat.zero_lt_one⟩ = _; rw [qPow_zero, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM1.1, tensorE_flatIdx, hE0, zero_add, hMd.1]
  · rw [hM1.2.1, tensorF_flatIdx, hF0, zero_add, hKi0, hMd.2.1]
  · rw [hM1.2.2.1, tensorK_flatIdx, hK0, hMd.2.2.1]
  · rw [hM1.2.2.2, tensorKinv_flatIdx, hKi0, hMd.2.2.2]

private lemma isIrrep1_of_pow1 {q : k} {M1 : UqMod k q 2}
    (hM1 : IsTensorPowMod 1 1 M1) : IsIrrepMod 1 M1 := by
  rcases hM1 with ⟨M0, Md, hM0, hMd, hTen⟩
  have htriv := trivial_tensor_irrep hM0 hMd hTen
  have hflat : ∀ (r : Fin 2), flatIdx (⟨0, Nat.zero_lt_one⟩ : Fin 1) r = r := fun r => Fin.ext (by
    dsimp only [flatIdx]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v r; have h := (htriv v r).1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.2.1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.2.2; simpa only [hflat] using h

private lemma isIrrep2_of_pow1 {q : k} {M1 : UqMod k q 3}
    (hM1 : IsTensorPowMod 2 1 M1) : IsIrrepMod 2 M1 := by
  rcases hM1 with ⟨M0, Md, hM0, hMd, hTen⟩
  have htriv := trivial_tensor_irrep hM0 hMd hTen
  have hflat : ∀ (r : Fin 3), flatIdx (⟨0, Nat.zero_lt_one⟩ : Fin 1) r = r := fun r => Fin.ext (by
    dsimp only [flatIdx]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext v r; have h := (htriv v r).1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.2.1; simpa only [hflat] using h
  · funext v r; have h := (htriv v r).2.2.2; simpa only [hflat] using h

private lemma localAdjOp_d2_0 {d : Nat} (hd : dimPow d 2 = (d + 1) * (d + 1))
    (A : (Fin ((d + 1) * (d + 1)) → k) → (Fin ((d + 1) * (d + 1)) → k))
    (v : Fin ((d + 1) * (d + 1)) → k) :
    localAdjOp d 2 0 A (fun p => v ⟨p.val, hd ▸ p.isLt⟩) =
      fun p => A v ⟨p.val, hd ▸ p.isLt⟩ := by
  funext p
  dsimp only [localAdjOp]
  have hB : dimPow d (2 - 0 - 2) = 1 := rfl
  rw [hB, if_pos Nat.zero_lt_one]
  have hp : p.val < (d + 1) * (d + 1) := hd ▸ p.isLt
  have hP : 0 < (d + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d)
  have hmod : p.val / 1 % ((d + 1) * (d + 1)) = p.val := by
    rw [Nat.div_one, Nat.mod_eq_of_lt hp]
  have hdiv : p.val / 1 / ((d + 1) * (d + 1)) = 0 := by
    rw [Nat.div_one, Nat.div_eq_of_lt hp]
  have hmidlt : p.val / 1 % ((d + 1) * (d + 1)) < (d + 1) * (d + 1) := Nat.mod_lt _ hP
  rw [dif_pos hmidlt]
  have hmid : (⟨p.val / 1 % ((d + 1) * (d + 1)), hmidlt⟩ : Fin ((d + 1) * (d + 1))) = ⟨p.val, hp⟩ :=
    Fin.ext hmod
  rw [hmid]
  congr 1
  funext qIdx
  have hidx : (p.val / 1 / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) * 1 + p.val % 1 = qIdx.val := by
    rw [hdiv, Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.mod_one, Nat.add_zero]
  have hlt : (p.val / 1 / ((d + 1) * (d + 1)) * ((d + 1) * (d + 1)) + qIdx.val) * 1 + p.val % 1 < dimPow d 2 := by
    rw [hidx, hd]; exact qIdx.isLt
  rw [dif_pos hlt]
  exact congrArg v (Fin.ext hidx)

private lemma casimir_cupVec {q : k} (hq : q ≠ 0) {d : Nat}
    {Ld : UqMod k q (d + 1)} {L2 : UqMod k q ((d + 1) * (d + 1))}
    (hLd : IsIrrepMod d Ld) (hL2 : IsTensorMod Ld Ld L2) :
    casimirFun L2 (cupVec q d) = vSmul (casimirVal q 0) (cupVec q d) := by
  have hE : L2.opE (cupVec q d) = fun _ => 0 := by
    funext p
    have hd1 : 0 < d + 1 := Nat.succ_pos d
    let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
    let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
    have hp : p = flatIdx i j := Fin.ext (by
      dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm)
    rw [hp, hL2.1, tensorE_flatIdx, hLd.1, hLd.2.2.1]
    dsimp only [irrepE, irrepK]
    by_cases hi : i.val + 1 < d + 1
    · rw [dif_pos hi]
      by_cases hj : j.val + 1 < d + 1
      · rw [dif_pos hj, cupVec_flatIdx, cupVec_flatIdx]
        by_cases hsum : i.val + 1 + j.val = d
        · have hsum2 : i.val + (j.val + 1) = d := by omega
          rw [if_pos hsum, if_pos hsum2]
          have h1 : d - i.val = j.val + 1 := by omega
          have h2 : d - j.val = i.val + 1 := by omega
          rw [h1, h2]
          have hstep := cupCoeff_step_E hq d i.val
          have hpow : qPow q ((d : Int) - 2 * (j.val : Int)) = qPow q (2 * (i.val : Int) - (d : Int) + 2) := by
            congr 1; omega
          rw [hpow]
          calc qInt q (i.val + 1) * qInt q (j.val + 1) * (qPow q (2 * (i.val : Int) - (d : Int) + 2) * cupCoeff q d (i.val + 1)) +
               qInt q (j.val + 1) * qInt q (i.val + 1) * cupCoeff q d i.val
              = qInt q (i.val + 1) * qInt q (j.val + 1) *
                  (qPow q (2 * (i.val : Int) - (d : Int) + 2) * cupCoeff q d (i.val + 1) + cupCoeff q d i.val) := by
                rw [mul_comm (qInt q (j.val + 1)) (qInt q (i.val + 1)), mul_add]
            _ = qInt q (i.val + 1) * qInt q (j.val + 1) * 0 := by rw [hstep]
            _ = 0 := mul_zero _
        · have hsum2 : ¬ (i.val + (j.val + 1) = d) := by omega
          rw [if_neg hsum, if_neg hsum2, mul_zero, mul_zero, mul_zero, add_zero]
      · rw [dif_neg hj, add_zero, cupVec_flatIdx]
        have hne : ¬ (i.val + 1 + j.val = d) := by omega
        rw [if_neg hne, mul_zero, mul_zero]
    · rw [dif_neg hi, zero_add]
      by_cases hj : j.val + 1 < d + 1
      · rw [dif_pos hj, cupVec_flatIdx]
        have hne : ¬ (i.val + (j.val + 1) = d) := by omega
        rw [if_neg hne, mul_zero]
      · rw [dif_neg hj]
  have hK : L2.opK (cupVec q d) = cupVec q d := by
    funext p
    have hd1 : 0 < d + 1 := Nat.succ_pos d
    let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
    let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
    have hp : p = flatIdx i j := Fin.ext (by
      dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm)
    rw [hp, hL2.2.2.1, tensorK_flatIdx, hLd.2.2.1]
    dsimp only [irrepK]
    rw [cupVec_flatIdx]
    split_ifs with hsum
    · rw [← mul_assoc, ← qPow_add hq]
      have hexp : ((d : Int) - 2 * (i.val : Int)) + ((d : Int) - 2 * (j.val : Int)) = 0 := by omega
      rw [hexp, qPow_zero, one_mul]
    · rw [mul_zero, mul_zero]
  have hKi : L2.opKinv (cupVec q d) = cupVec q d := by
    funext p
    have hd1 : 0 < d + 1 := Nat.succ_pos d
    let i : Fin (d + 1) := ⟨p.val / (d + 1), Nat.div_lt_of_lt_mul p.isLt⟩
    let j : Fin (d + 1) := ⟨p.val % (d + 1), Nat.mod_lt p.val hd1⟩
    have hp : p = flatIdx i j := Fin.ext (by
      dsimp only [flatIdx, i, j]; rw [Nat.mul_comm (p.val / (d + 1)) (d + 1)]; exact (Nat.div_add_mod p.val (d + 1)).symm)
    rw [hp, hL2.2.2.2, tensorKinv_flatIdx, hLd.2.2.2]
    dsimp only [irrepKinv]
    rw [cupVec_flatIdx]
    split_ifs with hsum
    · rw [← mul_assoc, ← qPow_add hq]
      have hexp : (2 * (i.val : Int) - (d : Int)) + (2 * (j.val : Int) - (d : Int)) = 0 := by omega
      rw [hexp, qPow_zero, one_mul]
    · rw [mul_zero, mul_zero]
  have hF0 : L2.opF (fun _ => 0) = fun _ => 0 := by
    have h := L2.linF.2 0 (fun _ => 0)
    have hz : vSmul (0 : k) (fun _ : Fin ((d + 1) * (d + 1)) => (0 : k)) = fun _ => 0 :=
      funext (fun _ => zero_mul 0)
    rw [hz] at h; rw [h]; exact funext (fun _ => zero_mul _)
  funext p
  dsimp only [casimirFun, casimirVal, vAdd, vSmul]
  rw [hE, hF0, hK, hKi, pow_one, pow_one, mul_zero, zero_add, ← add_mul]

private lemma part4_A12 {q : k} (hq : IsGenericQ q) (M : UqMod k q 4)
    (hM : IsTensorPowMod 1 2 M) :
    ∃ e0 : UqEnd M,
      (∀ v, e0.toFun v = localAdjOp 1 2 0 (tlCapCupFun q 1) v) ∧
      UqHomEq (uqComp e0 e0) (uqSmul (q + q⁻¹) e0) ∧
      (∀ T : UqEnd M, ∃ a b : k,
        UqHomEq T (uqAdd (uqSmul a (uqId M)) (uqSmul b e0)) ∧
        (∀ a' b' : k, UqHomEq T (uqAdd (uqSmul a' (uqId M)) (uqSmul b' e0)) →
          a' = a ∧ b' = b)) := by
  have hMpow' : IsTensorPowMod 1 2 M := hM
  rcases hM with ⟨M1, Md2, hM1pow, hMd2, hMten⟩
  have hM1 : IsIrrepMod 1 M1 := isIrrep1_of_pow1 hM1pow
  have hMten' : IsTensorMod (M := (M1 : UqMod k q 2)) (N := (M1 : UqMod k q 2)) (MN := (M : UqMod k q (2 * 2))) := by
    have heqE : Md2.opE = M1.opE := hMd2.1.trans hM1.1.symm
    have heqF : Md2.opF = M1.opF := hMd2.2.1.trans hM1.2.1.symm
    have heqK : Md2.opK = M1.opK := hMd2.2.2.1.trans hM1.2.2.1.symm
    have heqKi : Md2.opKinv = M1.opKinv := hMd2.2.2.2.trans hM1.2.2.2.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMten.1]; funext v p; dsimp only [tensorE, vAdd, tensorOp, actLeft, actRight, dimPow]; rw [heqE, heqK]
    · rw [hMten.2.1]; funext v p; dsimp only [tensorF, vAdd, tensorOp, actLeft, actRight, dimPow]; rw [heqF]
    · rw [hMten.2.2.1]; funext v p; dsimp only [tensorK, tensorOp, actLeft, actRight, dimPow]; rw [heqK]
    · rw [hMten.2.2.2]; funext v p; dsimp only [tensorKinv, tensorOp, actLeft, actRight, dimPow]; rw [heqKi]
  obtain ⟨C, _, _, _, _, _, _, _, hPoly, _, hIndep⟩ := part2_structure hq 1 M1 M hM1 hMten'
  obtain ⟨e, he_fun, he_idemp, _, _⟩ := part3_tl hq 1 2 M hMpow'
  let e0 : UqEnd M := e 0 (by omega)
  have he0_fun : ∀ v, e0.toFun v = localAdjOp 1 2 0 (tlCapCupFun q 1) v := he_fun 0 (by omega)
  have he0_tl : ∀ v : Fin 4 → k, e0.toFun v = tlCapCupFun q 1 v := fun v =>
    (he0_fun v).trans (localAdjOp_d2_0 (d := 1) rfl (tlCapCupFun q 1) v)
  have he0_sq : UqHomEq (uqComp e0 e0) (uqSmul (q + q⁻¹) e0) := by
    intro v; rw [← qInt_two hq]; exact he_idemp 0 (by omega) v
  have hEval1 : ∀ (c0 c1 : k) (v : Fin 4 → k),
      (uqEvalPoly (fun r : Fin 2 => if r.val = 0 then c0 else c1) C).toFun v =
      vAdd (vSmul c0 v) (vSmul c1 (C.toFun v)) := by
    intro c0 c1 v
    funext p
    dsimp only [uqEvalPoly, uqFinSum, uqAdd, uqSmul, uqEndPow, uqComp, uqId, uqZero, vAdd, vSmul]
    change (if 0 = 0 then c0 else c1) * v p + ((if 1 = 0 then c0 else c1) * C.toFun v p + 0) = _
    rw [if_pos rfl, if_neg (by decide), add_zero]
  obtain ⟨cE, hcE⟩ := hPoly e0
  let α : k := cE ⟨0, by omega⟩
  let β : k := cE ⟨1, by omega⟩
  have he0_eq : ∀ v : Fin 4 → k, e0.toFun v = vAdd (vSmul α v) (vSmul β (C.toFun v)) := by
    intro v
    have h1 := hcE v
    have h2 : cE = fun r : Fin 2 => if r.val = 0 then α else β := by
      funext r; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [h2] at h1
    exact h1.trans (hEval1 α β v)
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have he0_α : ∀ v : Fin 4 → k, e0.toFun v = vSmul α v := by
      intro v; rw [he0_eq v, hβ0]; funext p; dsimp only [vAdd, vSmul]; rw [zero_mul, add_zero]
    have hα0 : α = 0 := by
      have h0 := congrFun (he0_α (vBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
      rw [he0_tl] at h0
      dsimp only [tlCapCupFun, vSmul, vBasis] at h0
      rw [if_neg (by decide), if_pos rfl, mul_one] at h0
      exact h0.symm
    have hcup := congrFun (he0_α (cupVec q 1)) ⟨1, by omega⟩
    rw [he0_tl, tlCapCupFun_eq_smul, hα0] at hcup
    have hcap : capFun q 1 (cupVec q 1) = qInt q 2 := by
      dsimp only [capFun]
      rw [finSum_congr (g := fun r : Fin 2 => capCoeff q 1 r.val * cupCoeff q 1 r.val)]
      · exact finSum_cup_cap hq 1
      · intro r; rw [cupVec_flatIdx, if_pos (by dsimp only; omega)]
    rw [hcap] at hcup
    dsimp only [vSmul, cupVec, cupCoeff] at hcup
    have h0e : (0 : Int) * ((1 : Int) - (0 : Int) - 1) = 0 := by decide
    change qInt q 2 * (if 0 + 1 = 1 then ((-1 : k) ^ 0) * qPow q ((0 : Int) * ((1 : Int) - (0 : Int) - 1)) else 0) =
      0 * (if 0 + 1 = 1 then ((-1 : k) ^ 0) * qPow q ((0 : Int) * ((1 : Int) - (0 : Int) - 1)) else 0) at hcup
    rw [if_pos rfl, pow_zero, h0e, qPow_zero, one_mul, mul_one, zero_mul] at hcup
    exact qInt_ne_zero hq (by omega : 1 ≤ 2) hcup
  refine ⟨e0, he0_fun, he0_sq, fun T => ?_⟩
  obtain ⟨cT, hcT⟩ := hPoly T
  let a0 : k := cT ⟨0, by omega⟩
  let a1 : k := cT ⟨1, by omega⟩
  have hT_eq : ∀ v : Fin 4 → k, T.toFun v = vAdd (vSmul a0 v) (vSmul a1 (C.toFun v)) := by
    intro v
    have h1 := hcT v
    have h2 : cT = fun r : Fin 2 => if r.val = 0 then a0 else a1 := by
      funext r; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [h2] at h1
    exact h1.trans (hEval1 a0 a1 v)
  let b : k := a1 * β⁻¹
  let a : k := a0 - b * α
  have hT_comb : ∀ v : Fin 4 → k, T.toFun v = vAdd (vSmul a v) (vSmul b (e0.toFun v)) := by
    intro v
    funext p
    rw [hT_eq v, he0_eq v]
    dsimp only [vAdd, vSmul]
    have hbβ : b * β = a1 := by dsimp only [b]; rw [mul_assoc, inv_mul_cancel₀' hβ_ne, mul_one]
    let vp : k := v p
    let cv : k := C.toFun v p
    change a0 * vp + a1 * cv = (a0 - b * α) * vp + b * (α * vp + β * cv)
    calc a0 * vp + a1 * cv
        = (a0 - b * α + b * α) * vp + (b * β) * cv := by rw [sub_add_cancel, hbβ]
      _ = (a0 - b * α) * vp + b * (α * vp + β * cv) := by
          rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, add_assoc]
  refine ⟨a, b, fun v => hT_comb v, fun a' b' hT' => ?_⟩
  have hdiff : UqHomEq (uqEvalPoly (fun r : Fin 2 => if r.val = 0 then (a' - a) + (b' - b) * α else (b' - b) * β) C)
      (uqZero M M) := by
    intro v
    rw [hEval1]
    funext p
    have hp := congrFun ((hT' v).symm.trans (hT_comb v)) p
    dsimp only [uqAdd, uqSmul, uqId, uqZero, vAdd, vSmul] at hp ⊢
    rw [he0_eq v] at hp
    dsimp only [vAdd, vSmul] at hp
    let vp : k := v p
    let cv : k := C.toFun v p
    change a' * vp + b' * (α * vp + β * cv) = a * vp + b * (α * vp + β * cv) at hp
    change ((a' - a) + (b' - b) * α) * vp + (b' - b) * β * cv = 0
    have hsub : (a' * vp + b' * (α * vp + β * cv)) -
                (a * vp + b * (α * vp + β * cv)) = 0 := by rw [hp, sub_self]
    calc ((a' - a) + (b' - b) * α) * vp + (b' - b) * β * cv
        = (a' * vp - a * vp) + ((b' * (α * vp) - b * (α * vp)) + (b' * (β * cv) - b * (β * cv))) := by
          simp only [add_mul, sub_mul, mul_assoc, add_assoc]
      _ = (a' * vp - a * vp) + ((b' * (α * vp) + b' * (β * cv)) - (b * (α * vp) + b * (β * cv))) := by
          rw [sub_add_sub']
      _ = (a' * vp + b' * (α * vp + β * cv)) -
          (a * vp + b * (α * vp + β * cv)) := by
          rw [sub_add_sub', ← mul_add, ← mul_add]
      _ = 0 := hsub
  have h0 := hIndep _ hdiff ⟨0, by omega⟩
  have h1 := hIndep _ hdiff ⟨1, by omega⟩
  dsimp only at h0 h1
  rw [if_pos rfl] at h0
  rw [if_neg (by decide)] at h1
  have hb_eq : b' = b := by
    rcases mul_eq_zero' h1 with hbb | hβ0
    · exact sub_eq_zero' hbb
    · exact absurd hβ0 hβ_ne
  subst hb_eq
  rw [sub_self, zero_mul, add_zero] at h0
  exact ⟨sub_eq_zero' h0, rfl⟩

private lemma part4_A22 {q : k} (hq : IsGenericQ q) (M : UqMod k q 9)
    (hM : IsTensorPowMod 2 2 M) :
    ∃ (e0 C : UqEnd M),
      (∀ v, e0.toFun v = localAdjOp 2 2 0 (tlCapCupFun q 2) v) ∧
      (∀ v, C.toFun v = casimirFun M v) ∧
      UqHomEq (uqComp e0 e0) (uqSmul (qInt q 3) e0) ∧
      UqHomEq (uqComp C e0) (uqSmul (casimirVal q 0) e0) ∧
      UqHomEq
        (uqComp (uqAdd C (uqSmul (- casimirVal q 0) (uqId M)))
          (uqComp (uqAdd C (uqSmul (- casimirVal q 2) (uqId M)))
            (uqAdd C (uqSmul (- casimirVal q 4) (uqId M)))))
        (uqZero M M) ∧
      (∀ T : UqEnd M, ∃ a b c : k,
        let comb (x y z : k) : UqEnd M :=
          uqAdd (uqSmul x (uqId M)) (uqAdd (uqSmul y e0) (uqSmul z C))
        UqHomEq T (comb a b c) ∧
        (∀ x y z : k, UqHomEq T (comb x y z) → x = a ∧ y = b ∧ z = c)) := by
  have hMpow' : IsTensorPowMod 2 2 M := hM
  rcases hM with ⟨M1, Md2, hM1pow, hMd2, hMten⟩
  have hM1 : IsIrrepMod 2 M1 := isIrrep2_of_pow1 hM1pow
  have hMten' : IsTensorMod (M := (M1 : UqMod k q 3)) (N := (M1 : UqMod k q 3)) (MN := (M : UqMod k q (3 * 3))) := by
    have heqE : Md2.opE = M1.opE := hMd2.1.trans hM1.1.symm
    have heqF : Md2.opF = M1.opF := hMd2.2.1.trans hM1.2.1.symm
    have heqK : Md2.opK = M1.opK := hMd2.2.2.1.trans hM1.2.2.1.symm
    have heqKi : Md2.opKinv = M1.opKinv := hMd2.2.2.2.trans hM1.2.2.2.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMten.1]; funext v p; dsimp only [tensorE, vAdd, tensorOp, actLeft, actRight, dimPow]; rw [heqE, heqK]
    · rw [hMten.2.1]; funext v p; dsimp only [tensorF, vAdd, tensorOp, actLeft, actRight, dimPow]; rw [heqF]
    · rw [hMten.2.2.1]; funext v p; dsimp only [tensorK, tensorOp, actLeft, actRight, dimPow]; rw [heqK]
    · rw [hMten.2.2.2]; funext v p; dsimp only [tensorKinv, tensorOp, actLeft, actRight, dimPow]; rw [heqKi]
  obtain ⟨C, _, hC_fun, _, _, _, _, _, hPoly, hMinPoly, hIndep⟩ := part2_structure hq 2 M1 M hM1 hMten'
  obtain ⟨e, he_fun, he_idemp, _, _⟩ := part3_tl hq 2 2 M hMpow'
  let e0 : UqEnd M := e 0 (by omega)
  have he0_fun : ∀ v, e0.toFun v = localAdjOp 2 2 0 (tlCapCupFun q 2) v := he_fun 0 (by omega)
  have he0_tl : ∀ v : Fin 9 → k, e0.toFun v = tlCapCupFun q 2 v := fun v =>
    (he0_fun v).trans (localAdjOp_d2_0 (d := 2) rfl (tlCapCupFun q 2) v)
  have he0_sq : UqHomEq (uqComp e0 e0) (uqSmul (qInt q 3) e0) := he_idemp 0 (by omega)
  have hCe0 : UqHomEq (uqComp C e0) (uqSmul (casimirVal q 0) e0) := by
    intro v
    dsimp only [uqComp, uqSmul]
    rw [he0_tl v, tlCapCupFun_eq_smul, C.lin.2, hC_fun, casimir_cupVec hq.1 hM1 hMten']
    funext p; dsimp only [vSmul]; rw [← mul_assoc, mul_comm (capFun q 2 v), mul_assoc]
  have hMin3 : UqHomEq
      (uqComp (uqAdd C (uqSmul (- casimirVal q 0) (uqId M)))
        (uqComp (uqAdd C (uqSmul (- casimirVal q 2) (uqId M)))
          (uqAdd C (uqSmul (- casimirVal q 4) (uqId M)))))
      (uqZero M M) := fun v => hMinPoly v
  have hEval2 : ∀ (c0 c1 c2 : k) (v : Fin 9 → k),
      (uqEvalPoly (fun r : Fin 3 => if r.val = 0 then c0 else if r.val = 1 then c1 else c2) C).toFun v =
      vAdd (vSmul c0 v) (vAdd (vSmul c1 (C.toFun v)) (vSmul c2 (C.toFun (C.toFun v)))) := by
    intro c0 c1 c2 v
    funext p
    dsimp only [uqEvalPoly, uqFinSum, uqAdd, uqSmul, uqEndPow, uqComp, uqId, uqZero, vAdd, vSmul]
    change (if 0 = 0 then c0 else if 0 = 1 then c1 else c2) * v p +
      ((if 1 = 0 then c0 else if 1 = 1 then c1 else c2) * C.toFun v p +
        ((if 2 = 0 then c0 else if 2 = 1 then c1 else c2) * C.toFun (C.toFun v) p + 0)) = _
    rw [if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide), add_zero]
  obtain ⟨cE, hcE⟩ := hPoly e0
  let α0 : k := cE ⟨0, by omega⟩
  let α1 : k := cE ⟨1, by omega⟩
  let α2 : k := cE ⟨2, by omega⟩
  have he0_eq : ∀ v : Fin 9 → k, e0.toFun v =
      vAdd (vSmul α0 v) (vAdd (vSmul α1 (C.toFun v)) (vSmul α2 (C.toFun (C.toFun v)))) := by
    intro v
    have h1 := hcE v
    have h2 : cE = fun r : Fin 3 => if r.val = 0 then α0 else if r.val = 1 then α1 else α2 := by
      funext r; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [h2] at h1
    exact h1.trans (hEval2 α0 α1 α2 v)
  have hα2_ne : α2 ≠ 0 := by
    intro hα20
    have he0_deg1 : ∀ v : Fin 9 → k, e0.toFun v = vAdd (vSmul α0 v) (vSmul α1 (C.toFun v)) := by
      intro v; rw [he0_eq v, hα20]; funext p; dsimp only [vAdd, vSmul]; rw [zero_mul, add_zero]
    have hvan : UqHomEq
        (uqEvalPoly (fun r : Fin 3 =>
          if r.val = 0 then - (casimirVal q 0 * α0)
          else if r.val = 1 then α0 - casimirVal q 0 * α1
          else α1) C)
        (uqZero M M) := by
      intro v
      rw [hEval2]
      have hce := hCe0 v
      dsimp only [uqComp, uqSmul] at hce
      rw [he0_deg1 v, C.lin.1, C.lin.2, C.lin.2] at hce
      funext p
      have hp := congrFun hce p
      dsimp only [uqZero, vAdd, vSmul] at hp ⊢
      let vp : k := v p
      let cv : k := C.toFun v p
      let ccv : k := C.toFun (C.toFun v) p
      change α0 * cv + α1 * ccv = casimirVal q 0 * (α0 * vp + α1 * cv) at hp
      change -(casimirVal q 0 * α0) * vp + ((α0 - casimirVal q 0 * α1) * cv + α1 * ccv) = 0
      have hsub : (α0 * cv + α1 * ccv) -
                  (casimirVal q 0 * (α0 * vp + α1 * cv)) = 0 := by rw [hp, sub_self]
      calc -(casimirVal q 0 * α0) * vp + ((α0 - casimirVal q 0 * α1) * cv + α1 * ccv)
          = (α0 * cv + α1 * ccv) -
            (casimirVal q 0 * (α0 * vp + α1 * cv)) := by
            simp only [add_mul, mul_add, ← mul_assoc, neg_mul, sub_eq_add_neg, neg_add']
            ac_rfl
        _ = 0 := hsub
    have h1 := hIndep _ hvan ⟨2, by omega⟩
    have h2 := hIndep _ hvan ⟨1, by omega⟩
    dsimp only at h1 h2
    rw [if_neg (by decide), if_neg (by decide)] at h1
    rw [if_neg (by decide), if_pos rfl] at h2
    rw [h1, mul_zero, sub_eq_add_neg, neg_zero, add_zero] at h2
    have hcup := congrFun (he0_deg1 (cupVec q 2)) ⟨2, by omega⟩
    rw [he0_tl, tlCapCupFun_eq_smul, h1, h2] at hcup
    have hcap : capFun q 2 (cupVec q 2) = qInt q 3 := by
      dsimp only [capFun]
      rw [finSum_congr (g := fun r : Fin 3 => capCoeff q 2 r.val * cupCoeff q 2 r.val)]
      · exact finSum_cup_cap hq 2
      · intro r; rw [cupVec_flatIdx, if_pos (by dsimp only; omega)]
    rw [hcap] at hcup
    dsimp only [vAdd, vSmul, cupVec, cupCoeff] at hcup
    have h0e : (0 : Int) * ((2 : Int) - (0 : Int) - 1) = 0 := by decide
    change qInt q 3 * (if 0 + 2 = 2 then ((-1 : k) ^ 0) * qPow q ((0 : Int) * ((2 : Int) - (0 : Int) - 1)) else 0) =
      0 * _ + 0 * _ at hcup
    rw [if_pos rfl, pow_zero, h0e, qPow_zero, one_mul, mul_one, zero_mul, zero_mul, add_zero] at hcup
    exact qInt_ne_zero hq (by omega : 1 ≤ 3) hcup
  refine ⟨e0, C, he0_fun, hC_fun, he0_sq, hCe0, hMin3, fun T => ?_⟩
  obtain ⟨cT, hcT⟩ := hPoly T
  let a0 : k := cT ⟨0, by omega⟩
  let a1 : k := cT ⟨1, by omega⟩
  let a2 : k := cT ⟨2, by omega⟩
  have hT_eq : ∀ v : Fin 9 → k, T.toFun v =
      vAdd (vSmul a0 v) (vAdd (vSmul a1 (C.toFun v)) (vSmul a2 (C.toFun (C.toFun v)))) := by
    intro v
    have h1 := hcT v
    have h2 : cT = fun r : Fin 3 => if r.val = 0 then a0 else if r.val = 1 then a1 else a2 := by
      funext r; match r with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [h2] at h1
    exact h1.trans (hEval2 a0 a1 a2 v)
  let b : k := a2 * α2⁻¹
  let a : k := a0 - b * α0
  let c : k := a1 - b * α1
  have hT_comb : ∀ v : Fin 9 → k, T.toFun v =
      vAdd (vSmul a v) (vAdd (vSmul b (e0.toFun v)) (vSmul c (C.toFun v))) := by
    intro v
    funext p
    rw [hT_eq v, he0_eq v]
    dsimp only [vAdd, vSmul]
    have hbα2 : b * α2 = a2 := by dsimp only [b]; rw [mul_assoc, inv_mul_cancel₀' hα2_ne, mul_one]
    let vp : k := v p
    let cv : k := C.toFun v p
    let ccv : k := C.toFun (C.toFun v) p
    change a0 * vp + (a1 * cv + a2 * ccv) =
      (a0 - b * α0) * vp + (b * (α0 * vp + (α1 * cv + α2 * ccv)) + (a1 - b * α1) * cv)
    calc a0 * vp + (a1 * cv + a2 * ccv)
        = (a0 - b * α0 + b * α0) * vp + ((a1 - b * α1 + b * α1) * cv + (b * α2) * ccv) := by
            rw [sub_add_cancel, sub_add_cancel, hbα2]
      _ = (a0 - b * α0) * vp + (b * (α0 * vp) + ((a1 - b * α1) * cv + (b * (α1 * cv) + b * (α2 * ccv)))) := by
            simp only [add_mul, mul_assoc, add_assoc]
      _ = (a0 - b * α0) * vp + ((b * (α0 * vp) + (b * (α1 * cv) + b * (α2 * ccv))) + (a1 - b * α1) * cv) := by
            congr 1; rw [add_comm ((a1 - b * α1) * cv), ← add_assoc]
      _ = (a0 - b * α0) * vp + (b * (α0 * vp + (α1 * cv + α2 * ccv)) + (a1 - b * α1) * cv) := by
            rw [← mul_add, ← mul_add]
  refine ⟨a, b, c, fun v => hT_comb v, fun x y z hT' => ?_⟩
  have hdiff : UqHomEq
      (uqEvalPoly (fun r : Fin 3 =>
        if r.val = 0 then (x - a) + (y - b) * α0
        else if r.val = 1 then (z - c) + (y - b) * α1
        else (y - b) * α2) C)
      (uqZero M M) := by
    intro v
    rw [hEval2]
    funext p
    have hp := congrFun ((hT' v).symm.trans (hT_comb v)) p
    dsimp only [uqAdd, uqSmul, uqId, uqZero, vAdd, vSmul] at hp ⊢
    rw [he0_eq v] at hp
    dsimp only [vAdd, vSmul] at hp
    let vp : k := v p
    let cv : k := C.toFun v p
    let ccv : k := C.toFun (C.toFun v) p
    change x * vp + (y * (α0 * vp + (α1 * cv + α2 * ccv)) + z * cv) =
      a * vp + (b * (α0 * vp + (α1 * cv + α2 * ccv)) + c * cv) at hp
    change ((x - a) + (y - b) * α0) * vp + (((z - c) + (y - b) * α1) * cv + (y - b) * α2 * ccv) = 0
    have hsub : (x * vp + (y * (α0 * vp + (α1 * cv + α2 * ccv)) + z * cv)) -
                (a * vp + (b * (α0 * vp + (α1 * cv + α2 * ccv)) + c * cv)) = 0 := by
      rw [hp, sub_self]
    calc ((x - a) + (y - b) * α0) * vp +
         (((z - c) + (y - b) * α1) * cv + (y - b) * α2 * ccv)
        = (x * vp - a * vp) + ((y * (α0 * vp) - b * (α0 * vp)) +
            ((z * cv - c * cv) + ((y * (α1 * cv) - b * (α1 * cv)) + (y * (α2 * ccv) - b * (α2 * ccv))))) := by
          simp only [add_mul, sub_mul, mul_assoc, add_assoc]
      _ = (x * vp - a * vp) + (((y * (α0 * vp) - b * (α0 * vp)) +
            ((y * (α1 * cv) - b * (α1 * cv)) + (y * (α2 * ccv) - b * (α2 * ccv)))) + (z * cv - c * cv)) := by
          congr 1; rw [add_comm (z * cv - c * cv), ← add_assoc]
      _ = (x * vp - a * vp) + (((y * (α0 * vp) + (y * (α1 * cv) + y * (α2 * ccv))) -
            (b * (α0 * vp) + (b * (α1 * cv) + b * (α2 * ccv)))) + (z * cv - c * cv)) := by
          rw [sub_add_sub', sub_add_sub']
      _ = (x * vp + (y * (α0 * vp + (α1 * cv + α2 * ccv)) + z * cv)) -
          (a * vp + (b * (α0 * vp + (α1 * cv + α2 * ccv)) + c * cv)) := by
          rw [sub_add_sub', sub_add_sub', ← mul_add, ← mul_add, ← mul_add, ← mul_add]
      _ = 0 := hsub
  have h2 := hIndep _ hdiff ⟨2, by omega⟩
  have h1 := hIndep _ hdiff ⟨1, by omega⟩
  have h0 := hIndep _ hdiff ⟨0, by omega⟩
  dsimp only at h0 h1 h2
  rw [if_pos rfl] at h0
  rw [if_neg (by decide), if_pos rfl] at h1
  rw [if_neg (by decide), if_neg (by decide)] at h2
  have hy : y = b := by
    rcases mul_eq_zero' h2 with hyb | hα
    · exact sub_eq_zero' hyb
    · exact absurd hα hα2_ne
  subst hy
  rw [sub_self, zero_mul, add_zero] at h0 h1
  exact ⟨sub_eq_zero' h0, rfl, sub_eq_zero' h1⟩

private lemma qInt_three_eq {q : k} (hq : IsGenericQ q) :
    qInt q 3 = (q + q⁻¹) * (q + q⁻¹) - 1 := by
  have hne := q_sub_inv_ne_zero hq
  have hmul : (q - q⁻¹) * ((q + q⁻¹) * (q + q⁻¹) - 1) = q ^ 3 - q⁻¹ ^ 3 := by
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.1
    calc (q - q⁻¹) * ((q + q⁻¹) * (q + q⁻¹) - 1)
        = (q - q⁻¹) * (q * q + 1 + q⁻¹ * q⁻¹) := by
          congr 1
          rw [add_mul, mul_add, mul_add, hqq, mul_comm q⁻¹ q, hqq, sub_eq_add_neg]
          calc q * q + 1 + (1 + q⁻¹ * q⁻¹) + -1
              = q * q + 1 + q⁻¹ * q⁻¹ + (1 + -1) := by ac_rfl
            _ = q * q + 1 + q⁻¹ * q⁻¹ := by rw [add_neg_cancel, add_zero]
      _ = q * (q * q) - q⁻¹ * (q⁻¹ * q⁻¹) := by
          rw [sub_mul, mul_add, mul_add, mul_add, mul_add,
            mul_one, mul_one, ← mul_assoc q q⁻¹, hqq, one_mul,
            ← mul_assoc q⁻¹ q, mul_comm q⁻¹ q, hqq, one_mul,
            sub_eq_add_neg, neg_add', neg_add']
          calc q * (q * q) + q + q⁻¹ + (-(q) + -(q⁻¹) + -(q⁻¹ * (q⁻¹ * q⁻¹)))
              = q * (q * q) + (q + -q) + (q⁻¹ + -q⁻¹) + -(q⁻¹ * (q⁻¹ * q⁻¹)) := by ac_rfl
            _ = q * (q * q) + -(q⁻¹ * (q⁻¹ * q⁻¹)) := by rw [add_neg_cancel, add_neg_cancel, add_zero, add_zero]
            _ = q * (q * q) - q⁻¹ * (q⁻¹ * q⁻¹) := (sub_eq_add_neg _ _).symm
      _ = q ^ 3 - q⁻¹ ^ 3 := by
          rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one, mul_comm (q * q) q, mul_comm (q⁻¹ * q⁻¹) q⁻¹]
  have hq3 := qInt_mul_sub hq 3
  have hEq : (q - q⁻¹) * qInt q 3 = (q - q⁻¹) * ((q + q⁻¹) * (q + q⁻¹) - 1) := hq3.trans hmul.symm
  have hsub : (q - q⁻¹) * (qInt q 3 - ((q + q⁻¹) * (q + q⁻¹) - 1)) = 0 := by
    rw [mul_sub, hEq, sub_self]
  rcases mul_eq_zero' hsub with h0 | h1
  · exact absurd h0 hne
  · exact sub_eq_zero' h1

private lemma part4_A13 {q : k} (hq : IsGenericQ q) (M : UqMod k q 8)
    (hM : IsTensorPowMod 1 3 M) :
    ∃ (e0 e1 : UqEnd M),
      (∀ v, e0.toFun v = localAdjOp 1 3 0 (tlCapCupFun q 1) v) ∧
      (∀ v, e1.toFun v = localAdjOp 1 3 1 (tlCapCupFun q 1) v) ∧
      (∀ T : UqEnd M, ∃ c0 c1 c2 c3 c4 : k,
        let comb (a0 a1 a2 a3 a4 : k) : UqEnd M :=
          uqAdd (uqSmul a0 (uqId M))
            (uqAdd (uqSmul a1 e0)
              (uqAdd (uqSmul a2 e1)
                (uqAdd (uqSmul a3 (uqComp e0 e1)) (uqSmul a4 (uqComp e1 e0)))))
        UqHomEq T (comb c0 c1 c2 c3 c4) ∧
        (∀ a0 a1 a2 a3 a4 : k, UqHomEq T (comb a0 a1 a2 a3 a4) →
          a0 = c0 ∧ a1 = c1 ∧ a2 = c2 ∧ a3 = c3 ∧ a4 = c4)) := by
  obtain ⟨e, he_fun, _, _, _⟩ := part3_tl hq 1 3 M hM
  let e0 : UqEnd M := e 0 (by omega)
  let e1 : UqEnd M := e 1 (by omega)
  have he0_fun : ∀ v : Fin 8 → k, e0.toFun v = localAdjOp 1 3 0 (tlCapCupFun q 1) v := he_fun 0 (by omega)
  have he1_fun : ∀ v : Fin 8 → k, e1.toFun v = localAdjOp 1 3 1 (tlCapCupFun q 1) v := he_fun 1 (by omega)
  rcases hM with ⟨M2, Md3, hM2pow, hMd3, hMten⟩
  rcases hM2pow with ⟨M1, Md2, hM1pow, hMd2, hM2ten⟩
  have hM1 : IsIrrepMod 1 M1 := isIrrep1_of_pow1 hM1pow
  have hq0 : q ≠ 0 := hq.1
  have hq1_int : qInt q 1 = 1 := qInt_one hq
  have hqPow1 : qPow q 1 = q := by dsimp only [qPow]; exact pow_one q
  have hqPowm1 : qPow q (-1) = q⁻¹ := by dsimp only [qPow]; exact pow_one q⁻¹
  have hE1 : ∀ (w : Fin 2 → k), irrepE q 1 w ⟨0, by omega⟩ = w ⟨1, by omega⟩ ∧
      irrepE q 1 w ⟨1, by omega⟩ = 0 := by
    intro w; constructor
    · dsimp only [irrepE]; rw [dif_pos (by omega), hq1_int, one_mul, one_mul]
    · dsimp only [irrepE]; rw [dif_neg (by omega)]
  have hF1 : ∀ (w : Fin 2 → k), irrepF 1 w ⟨0, by omega⟩ = 0 ∧
      irrepF 1 w ⟨1, by omega⟩ = w ⟨0, by omega⟩ := by
    intro w; constructor
    · dsimp only [irrepF]; rw [dif_neg (by omega)]
    · dsimp only [irrepF]; rw [dif_pos (by omega)]
  have hK1 : ∀ (w : Fin 2 → k), irrepK q 1 w ⟨0, by omega⟩ = q * w ⟨0, by omega⟩ ∧
      irrepK q 1 w ⟨1, by omega⟩ = q⁻¹ * w ⟨1, by omega⟩ := by
    intro w; constructor
    · dsimp only [irrepK]; change qPow q 1 * _ = _; rw [hqPow1]
    · dsimp only [irrepK]; change qPow q (-1) * _ = _; rw [hqPowm1]
  have hKi1 : ∀ (w : Fin 2 → k), irrepKinv q 1 w ⟨0, by omega⟩ = q⁻¹ * w ⟨0, by omega⟩ ∧
      irrepKinv q 1 w ⟨1, by omega⟩ = q * w ⟨1, by omega⟩ := by
    intro w; constructor
    · dsimp only [irrepKinv]; change qPow q (-1) * _ = _; rw [hqPowm1]
    · dsimp only [irrepKinv]; change qPow q 1 * _ = _; rw [hqPow1]
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have hqq' : q⁻¹ * q = 1 := inv_mul_cancel₀' hq0
  have hsub_zero : ∀ x : k, x - 0 = x := fun x => by rw [sub_eq_add_neg, neg_zero, add_zero]
  have hzero_sub : ∀ x : k, 0 - x = -x := fun x => by rw [sub_eq_add_neg, zero_add]
  have hsub_neg : ∀ x y : k, x - (-y) = x + y := fun x y => by rw [sub_eq_add_neg, neg_neg']
  have hadd_sub_cancel : ∀ x y : k, x + (y - x) = y := fun x y => by
    rw [sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add]
  have hadd_sub_cancel_right : ∀ x y : k, x + y - y = x := fun x y => by
    rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  -- Pointwise `M.opK` on `Fin 8 → k`
  have hMK : ∀ (v : Fin 8 → k),
      M.opK v ⟨0, by omega⟩ = q ^ 3 * v ⟨0, by omega⟩ ∧
      M.opK v ⟨1, by omega⟩ = q * v ⟨1, by omega⟩ ∧
      M.opK v ⟨2, by omega⟩ = q * v ⟨2, by omega⟩ ∧
      M.opK v ⟨3, by omega⟩ = q⁻¹ * v ⟨3, by omega⟩ ∧
      M.opK v ⟨4, by omega⟩ = q * v ⟨4, by omega⟩ ∧
      M.opK v ⟨5, by omega⟩ = q⁻¹ * v ⟨5, by omega⟩ ∧
      M.opK v ⟨6, by omega⟩ = q⁻¹ * v ⟨6, by omega⟩ ∧
      M.opK v ⟨7, by omega⟩ = q⁻¹ ^ 3 * v ⟨7, by omega⟩ := by
    intro v
    have hK_flat : ∀ (a b c : Fin 2),
        M.opK v (flatIdx (flatIdx (m := 2) (n := 2) a b) c) =
        irrepK q 1 (fun r => irrepK q 1 (fun s => irrepK q 1 (fun t => v (flatIdx (flatIdx (m := 2) (n := 2) r s) t)) c) b) a := by
      intro a b c
      have h1 : M.opK v (flatIdx (flatIdx (m := dimPow 1 1) (n := 2) a b) c) =
          M2.opK (fun p => Md3.opK (fun c' => v (flatIdx p c')) c) (flatIdx a b) := by
        rw [hMten.2.2.1]; exact tensorK_flatIdx M2 Md3 v (flatIdx a b) c
      have h2 : M2.opK (fun p => Md3.opK (fun c' => v (flatIdx p c')) c) (flatIdx a b) =
          M1.opK (fun r => Md2.opK (fun s => Md3.opK (fun c' => v (flatIdx (flatIdx r s) c')) c) b) a := by
        rw [hM2ten.2.2.1]; exact tensorK_flatIdx M1 Md2 _ a b
      refine h1.trans (h2.trans ?_)
      rw [hM1.2.2.1, hMd2.2.2.1, hMd3.2.2.1]; rfl
    have hq3 : q * q * q = q ^ 3 := by rw [pow_succ, pow_succ, pow_one]
    have hqi3 : q⁻¹ * q⁻¹ * q⁻¹ = q⁻¹ ^ 3 := by rw [pow_succ, pow_succ, pow_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hK_flat ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).1, (hK1 _).1, (hK1 _).1, ← mul_assoc, ← mul_assoc, hq3]; rfl
    · have h := hK_flat ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).1, (hK1 _).1, (hK1 _).2, ← mul_assoc, ← mul_assoc, mul_assoc q q q⁻¹, hqq, mul_one]; rfl
    · have h := hK_flat ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).1, (hK1 _).2, (hK1 _).1, ← mul_assoc, ← mul_assoc, hqq, one_mul]; rfl
    · have h := hK_flat ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).1, (hK1 _).2, (hK1 _).2, ← mul_assoc, ← mul_assoc, hqq, one_mul]; rfl
    · have h := hK_flat ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).2, (hK1 _).1, (hK1 _).1, ← mul_assoc, ← mul_assoc, hqq', one_mul]; rfl
    · have h := hK_flat ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).2, (hK1 _).1, (hK1 _).2, ← mul_assoc, ← mul_assoc, hqq', one_mul]; rfl
    · have h := hK_flat ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).2, (hK1 _).2, (hK1 _).1, ← mul_assoc, ← mul_assoc, mul_assoc q⁻¹ q⁻¹ q, hqq', mul_one]; rfl
    · have h := hK_flat ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hK1 _).2, (hK1 _).2, (hK1 _).2, ← mul_assoc, ← mul_assoc, hqi3]; rfl
  -- Pointwise `M.opE v 0 = q^2 * v 4 + q * v 2 + v 1`
  have hME0 : ∀ (v : Fin 8 → k),
      M.opE v ⟨0, by omega⟩ = q * q * v ⟨4, by omega⟩ + q * v ⟨2, by omega⟩ + v ⟨1, by omega⟩ := by
    intro v
    have hE_flat : ∀ (a b c : Fin 2),
        M.opE v (flatIdx (flatIdx (m := 2) (n := 2) a b) c) =
        irrepE q 1 (fun r => irrepK q 1 (fun s => irrepK q 1 (fun t => v (flatIdx (flatIdx (m := 2) (n := 2) r s) t)) c) b) a +
        irrepE q 1 (fun s => irrepK q 1 (fun t => v (flatIdx (flatIdx (m := 2) (n := 2) a s) t)) c) b +
        irrepE q 1 (fun t => v (flatIdx (flatIdx (m := 2) (n := 2) a b) t)) c := by
      intro a b c
      have h1 : M.opE v (flatIdx (flatIdx (m := dimPow 1 1) (n := 2) a b) c) =
          M2.opE (fun p => Md3.opK (fun c' => v (flatIdx p c')) c) (flatIdx a b) +
          Md3.opE (fun c' => v (flatIdx (flatIdx a b) c')) c := by
        rw [hMten.1]; exact tensorE_flatIdx M2 Md3 v (flatIdx a b) c
      have h2 : M2.opE (fun p => Md3.opK (fun c' => v (flatIdx p c')) c) (flatIdx a b) =
          M1.opE (fun r => Md2.opK (fun s => Md3.opK (fun c' => v (flatIdx (flatIdx r s) c')) c) b) a +
          Md2.opE (fun s => Md3.opK (fun c' => v (flatIdx (flatIdx a s) c')) c) b := by
        rw [hM2ten.1]; exact tensorE_flatIdx M1 Md2 _ a b
      refine h1.trans ?_
      rw [h2, hM1.1, hMd2.1, hMd2.2.2.1, hMd3.1, hMd3.2.2.1]; rfl
    have h := hE_flat ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
    dsimp only [flatIdx] at h
    rw [h, (hE1 _).1, (hK1 _).1, (hK1 _).1, (hE1 _).1, (hK1 _).1, (hE1 _).1, ← mul_assoc]; rfl
  -- Pointwise `M.opF` on `Fin 8 → k`
  have hMF : ∀ (v : Fin 8 → k),
      M.opF v ⟨0, by omega⟩ = 0 ∧
      M.opF v ⟨1, by omega⟩ = q⁻¹ * q⁻¹ * v ⟨0, by omega⟩ ∧
      M.opF v ⟨2, by omega⟩ = q⁻¹ * v ⟨0, by omega⟩ ∧
      M.opF v ⟨3, by omega⟩ = q⁻¹ * v ⟨1, by omega⟩ + v ⟨2, by omega⟩ ∧
      M.opF v ⟨4, by omega⟩ = v ⟨0, by omega⟩ ∧
      M.opF v ⟨5, by omega⟩ = v ⟨1, by omega⟩ + v ⟨4, by omega⟩ ∧
      M.opF v ⟨6, by omega⟩ = v ⟨2, by omega⟩ + q * v ⟨4, by omega⟩ ∧
      M.opF v ⟨7, by omega⟩ = v ⟨3, by omega⟩ + q * v ⟨5, by omega⟩ + q * q * v ⟨6, by omega⟩ := by
    intro v
    have hF_flat : ∀ (a b c : Fin 2),
        M.opF v (flatIdx (flatIdx (m := 2) (n := 2) a b) c) =
        irrepF 1 (fun r => v (flatIdx (flatIdx (m := 2) (n := 2) r b) c)) a +
        irrepKinv q 1 (fun r => irrepF 1 (fun s => v (flatIdx (flatIdx (m := 2) (n := 2) r s) c)) b) a +
        irrepKinv q 1 (fun r => irrepKinv q 1 (fun s => irrepF 1 (fun t => v (flatIdx (flatIdx (m := 2) (n := 2) r s) t)) c) b) a := by
      intro a b c
      have h1 : M.opF v (flatIdx (flatIdx (m := dimPow 1 1) (n := 2) a b) c) =
          M2.opF (fun p => v (flatIdx p c)) (flatIdx a b) +
          M2.opKinv (fun p => Md3.opF (fun c' => v (flatIdx p c')) c) (flatIdx a b) := by
        rw [hMten.2.1]; exact tensorF_flatIdx M2 Md3 v (flatIdx a b) c
      have h2 : M2.opF (fun p => v (flatIdx p c)) (flatIdx a b) =
          M1.opF (fun r => v (flatIdx (flatIdx r b) c)) a +
          M1.opKinv (fun r => Md2.opF (fun s => v (flatIdx (flatIdx r s) c)) b) a := by
        rw [hM2ten.2.1]; exact tensorF_flatIdx M1 Md2 _ a b
      have h3 : M2.opKinv (fun p => Md3.opF (fun c' => v (flatIdx p c')) c) (flatIdx a b) =
          M1.opKinv (fun r => Md2.opKinv (fun s => Md3.opF (fun c' => v (flatIdx (flatIdx r s) c')) c) b) a := by
        rw [hM2ten.2.2.2]; exact tensorKinv_flatIdx M1 Md2 _ a b
      refine h1.trans ?_
      rw [h2, h3, hM1.2.1, hM1.2.2.2, hMd2.2.1, hMd2.2.2.2, hMd3.2.1]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hF_flat ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).1, (hKi1 _).1, (hF1 _).1, (hKi1 _).1, (hKi1 _).1, (hF1 _).1, mul_zero, mul_zero, add_zero, add_zero]
    · have h := hF_flat ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).1, (hKi1 _).1, (hF1 _).1, (hKi1 _).1, (hKi1 _).1, (hF1 _).2, mul_zero, add_zero, zero_add, ← mul_assoc]; rfl
    · have h := hF_flat ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).1, (hKi1 _).1, (hF1 _).2, (hKi1 _).1, (hKi1 _).2, (hF1 _).1, mul_zero, mul_zero, add_zero, zero_add]; rfl
    · have h := hF_flat ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).1, (hKi1 _).1, (hF1 _).2, (hKi1 _).1, (hKi1 _).2, (hF1 _).2, zero_add, ← mul_assoc, hqq', one_mul]; rfl
    · have h := hF_flat ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).2, (hKi1 _).2, (hF1 _).1, (hKi1 _).2, (hKi1 _).1, (hF1 _).1, mul_zero, mul_zero, mul_zero, add_zero, add_zero]; rfl
    · have h := hF_flat ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).2, (hKi1 _).2, (hF1 _).1, (hKi1 _).2, (hKi1 _).1, (hF1 _).2, mul_zero, add_zero, ← mul_assoc, hqq, one_mul]; rfl
    · have h := hF_flat ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).2, (hKi1 _).2, (hF1 _).2, (hKi1 _).2, (hKi1 _).2, (hF1 _).1, mul_zero, mul_zero, add_zero]; rfl
    · have h := hF_flat ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx] at h; rw [h, (hF1 _).2, (hKi1 _).2, (hF1 _).2, (hKi1 _).2, (hKi1 _).2, (hF1 _).2, ← mul_assoc]; rfl
  -- Explicit `tlCapCupFun q 1` on `Fin 4 → k`
  have htl1 : ∀ (w : Fin 4 → k),
      tlCapCupFun q 1 w ⟨0, by omega⟩ = 0 ∧
      tlCapCupFun q 1 w ⟨1, by omega⟩ = q * w ⟨1, by omega⟩ - w ⟨2, by omega⟩ ∧
      tlCapCupFun q 1 w ⟨2, by omega⟩ = (q * w ⟨1, by omega⟩ - w ⟨2, by omega⟩) * (-q⁻¹) ∧
      tlCapCupFun q 1 w ⟨3, by omega⟩ = 0 := by
    intro w
    have hcap0 : capCoeff q 1 0 = q := by
      dsimp only [capCoeff]
      have he : ((1 : Nat) : Int) + ((0 : Nat) : Int) * (((0 : Nat) : Int) - 1 - ((1 : Nat) : Int)) = 1 := by decide
      rw [pow_zero, one_mul, he, hqPow1]
    have hcap1 : capCoeff q 1 1 = -1 := by
      dsimp only [capCoeff]
      have he : ((1 : Nat) : Int) + ((1 : Nat) : Int) * (((1 : Nat) : Int) - 1 - ((1 : Nat) : Int)) = 0 := by decide
      rw [pow_one, he, qPow_zero, mul_one]
    have hcup0 : cupCoeff q 1 0 = 1 := by
      dsimp only [cupCoeff]
      have he : ((0 : Nat) : Int) * (((1 : Nat) : Int) - ((0 : Nat) : Int) - 1) = 0 := by decide
      rw [pow_zero, one_mul, he, qPow_zero]
    have hcup1 : cupCoeff q 1 1 = -q⁻¹ := by
      dsimp only [cupCoeff]
      have he : ((1 : Nat) : Int) * (((1 : Nat) : Int) - ((1 : Nat) : Int) - 1) = -1 := by decide
      rw [pow_one, he, hqPowm1, neg_one_mul]
    have hsc : finSum (fun r : Fin 2 => capCoeff q 1 r.val * w (flatIdx (m := 2) (n := 2) r ⟨1 - r.val, by omega⟩)) =
        q * w ⟨1, by omega⟩ - w ⟨2, by omega⟩ := by
      dsimp only [finSum]
      change capCoeff q 1 0 * w ⟨1, by omega⟩ + (capCoeff q 1 1 * w ⟨2, by omega⟩ + 0) = _
      rw [hcap0, hcap1, add_zero, neg_one_mul, ← sub_eq_add_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [tlCapCupFun]; rw [if_neg (by omega)]
    · dsimp only [tlCapCupFun]; rw [if_pos (by omega), hsc]
      change _ * cupCoeff q 1 0 = _; rw [hcup0, mul_one]
    · dsimp only [tlCapCupFun]; rw [if_pos (by omega), hsc]
      change _ * cupCoeff q 1 1 = _; rw [hcup1]
    · dsimp only [tlCapCupFun]; rw [if_neg (by omega)]
  -- Pointwise `e0` and `e1` on `Fin 8 → k`
  have he0_pt : ∀ (v : Fin 8 → k),
      e0.toFun v ⟨0, by omega⟩ = 0 ∧
      e0.toFun v ⟨1, by omega⟩ = 0 ∧
      e0.toFun v ⟨2, by omega⟩ = q * v ⟨2, by omega⟩ - v ⟨4, by omega⟩ ∧
      e0.toFun v ⟨3, by omega⟩ = q * v ⟨3, by omega⟩ - v ⟨5, by omega⟩ ∧
      e0.toFun v ⟨4, by omega⟩ = (q * v ⟨2, by omega⟩ - v ⟨4, by omega⟩) * (-q⁻¹) ∧
      e0.toFun v ⟨5, by omega⟩ = (q * v ⟨3, by omega⟩ - v ⟨5, by omega⟩) * (-q⁻¹) ∧
      e0.toFun v ⟨6, by omega⟩ = 0 ∧
      e0.toFun v ⟨7, by omega⟩ = 0 := by
    intro v
    have h0 := he0_fun v
    have hact : ∀ p : Fin 8, e0.toFun v p =
        tlCapCupFun q 1 (fun qIdx : Fin 4 => v ⟨qIdx.val * 2 + p.val % 2, by omega⟩)
          ⟨p.val / 2, by omega⟩ := by
      intro p; rw [h0]; dsimp only [localAdjOp]
      rw [if_pos (by decide), dif_pos (by dsimp only [dimPow]; omega)]
      change tlCapCupFun q 1
          (fun qIdx : Fin 4 =>
            if hIdx : (p.val / 2 / 4 * 4 + qIdx.val) * 2 + p.val % 2 < 8 then v ⟨_, hIdx⟩ else 0)
          ⟨p.val / 2 % 4, by omega⟩ = _
      have hmid : (⟨p.val / 2 % 4, by omega⟩ : Fin 4) = ⟨p.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hmid]; congr 1; funext qIdx
      have hidx : (p.val / 2 / 4 * 4 + qIdx.val) * 2 + p.val % 2 = qIdx.val * 2 + p.val % 2 := by omega
      rw [dif_pos (by omega)]; exact congrArg v (Fin.ext hidx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hact]; exact (htl1 _).1
    · rw [hact]; exact (htl1 _).1
    · rw [hact]; exact (htl1 _).2.1
    · rw [hact]; exact (htl1 _).2.1
    · rw [hact]; exact (htl1 _).2.2.1
    · rw [hact]; exact (htl1 _).2.2.1
    · rw [hact]; exact (htl1 _).2.2.2
    · rw [hact]; exact (htl1 _).2.2.2
  have he1_pt : ∀ (v : Fin 8 → k),
      e1.toFun v ⟨0, by omega⟩ = 0 ∧
      e1.toFun v ⟨1, by omega⟩ = q * v ⟨1, by omega⟩ - v ⟨2, by omega⟩ ∧
      e1.toFun v ⟨2, by omega⟩ = (q * v ⟨1, by omega⟩ - v ⟨2, by omega⟩) * (-q⁻¹) ∧
      e1.toFun v ⟨3, by omega⟩ = 0 ∧
      e1.toFun v ⟨4, by omega⟩ = 0 ∧
      e1.toFun v ⟨5, by omega⟩ = q * v ⟨5, by omega⟩ - v ⟨6, by omega⟩ ∧
      e1.toFun v ⟨6, by omega⟩ = (q * v ⟨5, by omega⟩ - v ⟨6, by omega⟩) * (-q⁻¹) ∧
      e1.toFun v ⟨7, by omega⟩ = 0 := by
    intro v
    have h1 := he1_fun v
    have hact : ∀ p : Fin 8, e1.toFun v p =
        tlCapCupFun q 1 (fun qIdx : Fin 4 => v ⟨p.val / 4 * 4 + qIdx.val, by omega⟩)
          ⟨p.val % 4, by omega⟩ := by
      intro p; rw [h1]; dsimp only [localAdjOp]
      rw [if_pos (by decide), dif_pos (by dsimp only [dimPow]; omega)]
      change tlCapCupFun q 1
          (fun qIdx : Fin 4 =>
            if hIdx : (p.val / 1 / 4 * 4 + qIdx.val) * 1 + p.val % 1 < 8 then v ⟨_, hIdx⟩ else 0)
          ⟨p.val / 1 % 4, by omega⟩ = _
      have hmid : (⟨p.val / 1 % 4, by omega⟩ : Fin 4) = ⟨p.val % 4, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hmid]; congr 1; funext qIdx
      have hidx : (p.val / 1 / 4 * 4 + qIdx.val) * 1 + p.val % 1 = p.val / 4 * 4 + qIdx.val := by omega
      rw [dif_pos (by omega)]; exact congrArg v (Fin.ext hidx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hact]; exact (htl1 _).1
    · rw [hact]; exact (htl1 _).2.1
    · rw [hact]; exact (htl1 _).2.2.1
    · rw [hact]; exact (htl1 _).2.2.2
    · rw [hact]; exact (htl1 _).1
    · rw [hact]; exact (htl1 _).2.1
    · rw [hact]; exact (htl1 _).2.2.1
    · rw [hact]; exact (htl1 _).2.2.2
  -- Define the three highest-weight vectors `v3, w1, w2 : Fin 8 → k`
  let v3 : Fin 8 → k := vBasis ⟨0, by omega⟩
  let w1 : Fin 8 → k := vAdd (vBasis ⟨2, by omega⟩) (vSmul (-q⁻¹) (vBasis ⟨4, by omega⟩))
  let w2 : Fin 8 → k := vAdd (vBasis ⟨1, by omega⟩) (vSmul (-q⁻¹) (vBasis ⟨2, by omega⟩))
  let δ : k := q + q⁻¹
  -- Actions of `e0, e1` on `v3, w1, w2`
  have he0_v3 : e0.toFun v3 = fun _ => 0 := by
    funext p; have h := he0_pt v3
    match p with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2.1
    | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self]
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self, zero_mul]
    | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self, zero_mul]
    | ⟨6, _⟩ => exact h.2.2.2.2.2.2.1
    | ⟨7, _⟩ => exact h.2.2.2.2.2.2.2
  have he1_v3 : e1.toFun v3 = fun _ => 0 := by
    funext p; have h := he1_pt v3
    match p with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => rw [h.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self]
    | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self, zero_mul]
    | ⟨3, _⟩ => exact h.2.2.2.1
    | ⟨4, _⟩ => exact h.2.2.2.2.1
    | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, sub_self, zero_mul]
    | ⟨7, _⟩ => exact h.2.2.2.2.2.2.2
  have he0_w1 : e0.toFun w1 = vSmul δ w1 := by
    funext p; have h := he0_pt w1
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ => rw [h.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨2, _⟩ =>
      rw [h.2.2.1]; dsimp only [w1, δ, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_neg]
    | ⟨3, _⟩ =>
      rw [h.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self]
    | ⟨4, _⟩ =>
      rw [h.2.2.2.2.1]; dsimp only [w1, δ, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_neg]
    | ⟨5, _⟩ =>
      rw [h.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self, zero_mul]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  have he0_w2 : e0.toFun w2 = vSmul (-1 : k) w1 := by
    funext p; have h := he0_pt w2
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ => rw [h.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨2, _⟩ =>
      rw [h.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_zero, mul_neg, hqq]
    | ⟨3, _⟩ =>
      rw [h.2.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self]
    | ⟨4, _⟩ =>
      rw [h.2.2.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_zero, mul_neg, hqq]
    | ⟨5, _⟩ =>
      rw [h.2.2.2.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self, zero_mul]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  have he1_w1 : e1.toFun w1 = vSmul (-1 : k) w2 := by
    funext p; have h := he1_pt w1
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ =>
      rw [h.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, mul_one, hzero_sub]
    | ⟨2, _⟩ =>
      rw [h.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hzero_sub]
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨5, _⟩ =>
      rw [h.2.2.2.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self]
    | ⟨6, _⟩ =>
      rw [h.2.2.2.2.2.2.1]; dsimp only [w1, w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self, zero_mul]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  have he1_w2 : e1.toFun w2 = vSmul δ w2 := by
    funext p; have h := he1_pt w2
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ =>
      rw [h.2.1]; dsimp only [w2, δ, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_neg]
    | ⟨2, _⟩ =>
      rw [h.2.2.1]; dsimp only [w2, δ, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, hsub_neg]
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨5, _⟩ =>
      rw [h.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self]
    | ⟨6, _⟩ =>
      rw [h.2.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]
      simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self, zero_mul]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  -- `M.opK` eigenvalues on `v3, w1, w2`
  have hKv3 : M.opK v3 = vSmul (q ^ 3) v3 := by
    funext p; have h := hMK v3
    match p with
    | ⟨0, _⟩ => rw [h.1]; rfl
    | ⟨1, _⟩ => rw [h.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [v3, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
  have hKw1 : M.opK w1 = vSmul q w1 := by
    funext p; have h := hMK w1
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ => rw [h.2.1]; rfl
    | ⟨2, _⟩ => rw [h.2.2.1]; rfl
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; rfl
    | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  have hKw2 : M.opK w2 = vSmul q w2 := by
    funext p; have h := hMK w2
    match p with
    | ⟨0, _⟩ => rw [h.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨1, _⟩ => rw [h.2.1]; rfl
    | ⟨2, _⟩ => rw [h.2.2.1]; rfl
    | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨4, _⟩ => rw [h.2.2.2.2.1]; rfl
    | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
  -- Distinctness of `K`-eigenvalues `q^3, q, q⁻¹, q⁻³`
  have hq3_ne_q : q ^ 3 ≠ q := fun heq => by
    have h2 : q ^ (2 * 1) = 1 := by
      have := congrArg (· * q⁻¹) heq
      rw [pow_succ, mul_assoc, hqq, mul_one] at this; exact this
    exact hq.2 1 (by omega) h2
  have hq3_ne_qi : q ^ 3 ≠ q⁻¹ := fun heq => by
    have h4 : q ^ (2 * 2) = 1 := by
      have := congrArg (· * q) heq; rw [← pow_succ, hqq'] at this; exact this
    exact hq.2 2 (by omega) h4
  have hq3_ne_qi3 : q ^ 3 ≠ q⁻¹ ^ 3 := fun heq => by
    have h6 : q ^ (2 * 3) = 1 := by
      have := congrArg (· * q ^ 3) heq
      have h1 : q⁻¹ ^ 3 * q ^ 3 = 1 := by
        rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
        calc q⁻¹ * q⁻¹ * q⁻¹ * (q * q * q) = (q⁻¹ * q) * (q⁻¹ * q) * (q⁻¹ * q) := by ac_rfl
          _ = 1 := by rw [hqq', one_mul, one_mul]
      rw [← pow_add, h1] at this; exact this
    exact hq.2 3 (by omega) h6
  have hq_ne_qi : q ≠ q⁻¹ := fun heq => by
    have h2 : q ^ (2 * 1) = 1 := by
      rw [show (2 * 1 : Nat) = 2 by rfl, pow_succ, pow_one]
      exact (congrArg (· * q) heq).trans hqq'
    exact hq.2 1 (by omega) h2
  have hq_ne_qi3 : q ≠ q⁻¹ ^ 3 := fun heq => by
    have h4 : q ^ (2 * 2) = 1 := by
      have := congrArg (· * q ^ 3) heq
      have h1 : q⁻¹ ^ 3 * q ^ 3 = 1 := by
        rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
        calc q⁻¹ * q⁻¹ * q⁻¹ * (q * q * q) = (q⁻¹ * q) * (q⁻¹ * q) * (q⁻¹ * q) := by ac_rfl
          _ = 1 := by rw [hqq', one_mul, one_mul]
      have h2 : q * q ^ 3 = q ^ (2 * 2) := by rw [mul_comm, ← pow_succ]
      rw [h2, h1] at this; exact this
    exact hq.2 2 (by omega) h4
  have hzero_eig : ∀ (a c x : k), c * x = a * x → a ≠ c → x = 0 := fun a c x hcx hne => by
    have hsub : (a - c) * x = 0 := by rw [sub_mul, ← hcx, sub_self]
    rcases mul_eq_zero' hsub with h1 | h2
    · exact absurd (sub_eq_zero' h1) hne
    · exact h2
  have hWt3 : ∀ u : Fin 8 → k, M.opK u = vSmul (q ^ 3) u → u = vSmul (u ⟨0, by omega⟩) v3 := by
    intro u hKu
    funext p; have h := hMK u
    match p with
    | ⟨0, _⟩ => dsimp only [vSmul, v3, vBasis]; rw [if_pos rfl, mul_one]
    | ⟨1, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.1.symm.trans (congrFun hKu ⟨1, by omega⟩)) hq3_ne_q
    | ⟨2, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.1.symm.trans (congrFun hKu ⟨2, by omega⟩)) hq3_ne_q
    | ⟨3, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.2.1.symm.trans (congrFun hKu ⟨3, by omega⟩)) hq3_ne_qi
    | ⟨4, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.2.2.1.symm.trans (congrFun hKu ⟨4, by omega⟩)) hq3_ne_q
    | ⟨5, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.2.2.2.1.symm.trans (congrFun hKu ⟨5, by omega⟩)) hq3_ne_qi
    | ⟨6, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.2.2.2.2.1.symm.trans (congrFun hKu ⟨6, by omega⟩)) hq3_ne_qi
    | ⟨7, _⟩ => dsimp only [vSmul, v3, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]; exact hzero_eig _ _ _ (h.2.2.2.2.2.2.2.symm.trans (congrFun hKu ⟨7, by omega⟩)) hq3_ne_qi3
  -- Prove `M.opE w1 = 0` and `M.opE w2 = 0` cleanly via `e0 (vBasis 2) = q • w1` and `e1 w1 = (-1) • w2`
  have hEw1 : M.opE w1 = fun _ => 0 := by
    have hv2 : e0.toFun (vBasis ⟨2, by omega⟩) = vSmul q w1 := by
      funext p; have h := he0_pt (vBasis ⟨2, by omega⟩)
      match p with
      | ⟨0, _⟩ => rw [h.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ => rw [h.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, mul_one, hsub_zero]
      | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self]
      | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, zero_add, mul_one, hsub_zero]
      | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, sub_self, zero_mul]
      | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    have hKv2 : M.opK (vBasis ⟨2, by omega⟩) = vSmul q (vBasis ⟨2, by omega⟩) := by
      funext p; have h := hMK (vBasis ⟨2, by omega⟩)
      match p with
      | ⟨0, _⟩ => rw [h.1]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
      | ⟨1, _⟩ => rw [h.2.1]; rfl
      | ⟨2, _⟩ => rw [h.2.2.1]; rfl
      | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
      | ⟨4, _⟩ => rw [h.2.2.2.2.1]; rfl
      | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
      | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
      | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
    have hKEv2 : M.opK (M.opE (vBasis ⟨2, by omega⟩)) = vSmul (q ^ 3) (M.opE (vBasis ⟨2, by omega⟩)) := by
      have hrel := M.rel_KE (M.opK (vBasis ⟨2, by omega⟩))
      rw [M.rel_KinvK] at hrel
      rw [hrel, hKv2, M.linE.2]
      funext p; dsimp only [vSmul]; rw [← mul_assoc, ← pow_succ]
    have hEv2_v3 := hWt3 (M.opE (vBasis ⟨2, by omega⟩)) hKEv2
    have hqEw1 : vSmul q (M.opE w1) = fun _ => 0 := by
      rw [← M.linE.2, ← hv2, ← e0.commE, hEv2_v3, e0.lin.2, he0_v3]
      funext _; dsimp only [vSmul]; exact mul_zero _
    funext p
    have hp := congrFun hqEw1 p
    dsimp only [vSmul] at hp
    rcases mul_eq_zero' hp with h0 | h1
    · exact absurd h0 hq0
    · exact h1
  have hEw2 : M.opE w2 = fun _ => 0 := by
    have hneg : vSmul (-1 : k) (M.opE w2) = fun _ => 0 := by
      rw [← M.linE.2, ← he1_w1, ← e1.commE, hEw1]
      have h0 := e1.lin.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h0; rw [h0]; exact funext (fun _ => zero_mul _)
    funext p
    have hp := congrFun hneg p
    dsimp only [vSmul] at hp
    rw [neg_one_mul] at hp
    calc M.opE w2 p = -(-(M.opE w2 p)) := (neg_neg' _).symm
      _ = -0 := by rw [hp]
      _ = 0 := neg_zero
  have hWt1HW : ∀ u : Fin 8 → k, M.opK u = vSmul q u → M.opE u ⟨0, by omega⟩ = 0 →
      u = vAdd (vSmul (-q * u ⟨4, by omega⟩) w1) (vSmul (u ⟨1, by omega⟩) w2) := by
    intro u hKu hEu0
    rw [hME0 u] at hEu0
    funext p; have h := hMK u
    match p with
    | ⟨0, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      exact hzero_eig _ _ _ (h.1.symm.trans (congrFun hKu ⟨0, by omega⟩)) hq3_ne_q.symm
    | ⟨1, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
    | ⟨2, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
      have hmul : q * u ⟨2, by omega⟩ = q * (-q * u ⟨4, by omega⟩ + u ⟨1, by omega⟩ * (-q⁻¹)) := by
        rw [mul_add, mul_neg, mul_comm (u ⟨1, by omega⟩) q⁻¹, mul_neg, ← mul_assoc q q⁻¹, hqq, one_mul,
          ← mul_assoc q (-q), mul_neg, neg_mul]
        have hsub : q * q * u ⟨4, by omega⟩ + q * u ⟨2, by omega⟩ + u ⟨1, by omega⟩ = 0 := hEu0
        have h2 : q * u ⟨2, by omega⟩ = -(q * q * u ⟨4, by omega⟩) + -(u ⟨1, by omega⟩) := by
          have := congrArg (fun x => x + -(q * q * u ⟨4, by omega⟩) + -(u ⟨1, by omega⟩)) hsub
          rw [zero_add] at this
          calc q * u ⟨2, by omega⟩
              = (q * q * u ⟨4, by omega⟩ + q * u ⟨2, by omega⟩ + u ⟨1, by omega⟩) + -(q * q * u ⟨4, by omega⟩) + -(u ⟨1, by omega⟩) := by
                have hc : (q * q * u ⟨4, by omega⟩ + q * u ⟨2, by omega⟩ + u ⟨1, by omega⟩) + -(q * q * u ⟨4, by omega⟩) + -(u ⟨1, by omega⟩) =
                    q * u ⟨2, by omega⟩ + (q * q * u ⟨4, by omega⟩ + -(q * q * u ⟨4, by omega⟩)) + (u ⟨1, by omega⟩ + -(u ⟨1, by omega⟩)) := by ac_rfl
                rw [hc, add_neg_cancel, add_neg_cancel, add_zero, add_zero]
            _ = -(q * q * u ⟨4, by omega⟩) + -(u ⟨1, by omega⟩) := this
        exact h2
      have hdiff : q * (u ⟨2, by omega⟩ - (-q * u ⟨4, by omega⟩ + u ⟨1, by omega⟩ * (-q⁻¹))) = 0 := by
        rw [mul_sub, hmul, sub_self]
      rcases mul_eq_zero' hdiff with h0 | h1
      · exact absurd h0 hq0
      · exact sub_eq_zero' h1
    | ⟨3, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      exact hzero_eig _ _ _ (h.2.2.2.1.symm.trans (congrFun hKu ⟨3, by omega⟩)) hq_ne_qi
    | ⟨4, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
      rw [neg_mul, neg_mul_neg, mul_comm (q * u ⟨4, by omega⟩) q⁻¹, ← mul_assoc, hqq', one_mul]
    | ⟨5, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      exact hzero_eig _ _ _ (h.2.2.2.2.2.1.symm.trans (congrFun hKu ⟨5, by omega⟩)) hq_ne_qi
    | ⟨6, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      exact hzero_eig _ _ _ (h.2.2.2.2.2.2.1.symm.trans (congrFun hKu ⟨6, by omega⟩)) hq_ne_qi
    | ⟨7, _⟩ =>
      dsimp only [vAdd, vSmul, w1, w2, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      exact hzero_eig _ _ _ (h.2.2.2.2.2.2.2.symm.trans (congrFun hKu ⟨7, by omega⟩)) hq_ne_qi3
  -- Spanning lemma: if `S : UqEnd M` vanishes on `v3, w1, w2`, then `S = 0`
  have hSpan : ∀ S : UqEnd M, S.toFun v3 = (fun _ => 0) → S.toFun w1 = (fun _ => 0) →
      S.toFun w2 = (fun _ => 0) → UqHomEq S (uqZero M M) := by
    intro S hSv3 hSw1 hSw2
    have hMF0 : M.opF (fun _ => 0) = fun _ => 0 := by
      have h := M.linF.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h; rw [h]; exact funext (fun _ => zero_mul _)
    have hSFv3 : S.toFun (M.opF v3) = fun _ => 0 := by rw [S.commF, hSv3, hMF0]
    have hSF2v3 : S.toFun (M.opF (M.opF v3)) = fun _ => 0 := by rw [S.commF, hSFv3, hMF0]
    have hSFw1 : S.toFun (M.opF w1) = fun _ => 0 := by rw [S.commF, hSw1, hMF0]
    have hSFw2 : S.toFun (M.opF w2) = fun _ => 0 := by rw [S.commF, hSw2, hMF0]
    have hKillS : ∀ (a : k) (u : Fin 8 → k), a ≠ 0 → S.toFun (vSmul a u) = (fun _ => 0) →
        S.toFun u = fun _ => 0 := by
      intro a u ha h; rw [S.lin.2] at h; funext p
      have hp := congrFun h p; dsimp only [vSmul] at hp
      rcases mul_eq_zero' hp with h0 | h1
      · exact absurd h0 ha
      · exact h1
    have hq3_val : q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹) = q⁻¹ * qInt q 3 := by
      rw [qInt_three_eq hq]
      rw [add_mul, mul_add, mul_add, hqq, mul_comm q⁻¹ q, hqq]
      rw [mul_sub, mul_one, mul_add, mul_add, mul_add, mul_one,
        ← mul_assoc q⁻¹ q, hqq', one_mul, sub_eq_add_neg]
      calc q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹)
          = q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹) + (q⁻¹ + -q⁻¹) := by rw [add_neg_cancel, add_zero]
        _ = q + q⁻¹ + (q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹)) + -q⁻¹ := by ac_rfl
    have hq3_ne : q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹) ≠ 0 := by
      rw [hq3_val]; intro h; rcases mul_eq_zero' h with h1 | h2
      · exact inv_ne_zero' hq0 h1
      · exact qInt_ne_zero hq (by omega : 1 ≤ 3) h2
    have hδ_ne : δ ≠ 0 := by
      dsimp only [δ]; rw [← qInt_two hq]; exact qInt_ne_zero hq (by omega : 1 ≤ 2)
    have hneg_qi_ne : -q⁻¹ ≠ 0 := fun h =>
      inv_ne_zero' hq0 ((neg_neg' q⁻¹).symm.trans ((congrArg Neg.neg h).trans neg_zero))
    -- Weight 1 block
    have hcomb2 : vAdd (vAdd (M.opF v3) (vSmul (-(q⁻¹ * q⁻¹)) w2)) (vSmul q w1) =
        vSmul (q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹)) (vBasis ⟨2, by omega⟩) := by
      funext p; have h := hMF v3
      match p with
      | ⟨0, _⟩ => dsimp only [vAdd, vSmul]; rw [h.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ =>
        dsimp only [vAdd, vSmul]; rw [h.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, mul_one, add_neg_cancel]
      | ⟨2, _⟩ =>
        dsimp only [vAdd, vSmul]; rw [h.2.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg']
        ac_rfl
      | ⟨3, _⟩ => dsimp only [vAdd, vSmul]; rw [h.2.2.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨4, _⟩ =>
        dsimp only [vAdd, vSmul]; rw [h.2.2.2.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, mul_neg, hqq, add_neg_cancel]
      | ⟨5, _⟩ => dsimp only [vAdd, vSmul]; rw [h.2.2.2.2.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨6, _⟩ => dsimp only [vAdd, vSmul]; rw [h.2.2.2.2.2.2.1]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨7, _⟩ => dsimp only [vAdd, vSmul]; rw [h.2.2.2.2.2.2.2]; dsimp only [w1, w2, v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    have hSb2 : S.toFun (vBasis ⟨2, by omega⟩) = fun _ => 0 := by
      apply hKillS _ _ hq3_ne
      rw [← hcomb2, S.lin.1, S.lin.1, S.lin.2, S.lin.2, hSFv3, hSw2, hSw1]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, mul_zero, add_zero, add_zero]
    have hSb1 : S.toFun (vBasis ⟨1, by omega⟩) = fun _ => 0 := by
      have heq : vBasis ⟨1, by omega⟩ = vAdd w2 (vSmul q⁻¹ (vBasis ⟨2, by omega⟩)) := by
        funext p; dsimp only [w2, vAdd, vSmul, vBasis]
        rw [add_assoc, neg_mul, neg_add_cancel, add_zero]
      rw [heq, S.lin.1, S.lin.2, hSw2, hSb2]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, add_zero]
    have hSb4 : S.toFun (vBasis ⟨4, by omega⟩) = fun _ => 0 := by
      apply hKillS (-q⁻¹) _ hneg_qi_ne
      have heq : vSmul (-q⁻¹) (vBasis ⟨4, by omega⟩) = vAdd w1 (vSmul (-1 : k) (vBasis ⟨2, by omega⟩)) := by
        funext p; dsimp only [w1, vAdd, vSmul]
        rw [neg_one_mul, add_comm (vBasis _ p), add_assoc, add_neg_cancel, add_zero]
      rw [heq, S.lin.1, S.lin.2, hSw1, hSb2]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, add_zero]
    -- Weight -1 block
    have hFw1_eq : M.opF w1 = vAdd (vBasis ⟨3, by omega⟩) (vSmul (-q⁻¹) (vBasis ⟨5, by omega⟩)) := by
      funext p; have h := hMF w1
      match p with
      | ⟨0, _⟩ => rw [h.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ => rw [h.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add]
      | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
      | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, mul_neg, hqq, add_neg_cancel]
      | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w1, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    have hFw2_eq : M.opF w2 = vAdd (vBasis ⟨5, by omega⟩) (vSmul (-q⁻¹) (vBasis ⟨6, by omega⟩)) := by
      funext p; have h := hMF w2
      match p with
      | ⟨0, _⟩ => rw [h.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ => rw [h.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, add_neg_cancel]
      | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
      | ⟨7, _⟩ => rw [h.2.2.2.2.2.2.2]; dsimp only [w2, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    have hF2v3_eq : M.opF (M.opF v3) = vSmul δ (vAdd (vSmul (q⁻¹ * q⁻¹) (vBasis ⟨3, by omega⟩))
        (vAdd (vSmul q⁻¹ (vBasis ⟨5, by omega⟩)) (vBasis ⟨6, by omega⟩))) := by
      funext p; have h2 := hMF (M.opF v3); have h1 := hMF v3
      match p with
      | ⟨0, _⟩ => rw [h2.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ => rw [h2.2.1, h1.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => rw [h2.2.2.1, h1.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨3, _⟩ =>
        rw [h2.2.2.2.1, h1.2.1, h1.2.2.1]
        dsimp only [v3, δ, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, mul_one]
        rw [add_mul, ← mul_assoc q q⁻¹, hqq, one_mul, add_comm]
      | ⟨4, _⟩ => rw [h2.2.2.2.2.1, h1.1]; dsimp only [vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨5, _⟩ =>
        rw [h2.2.2.2.2.2.1, h1.2.1, h1.2.2.2.2.1]
        dsimp only [v3, δ, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
        rw [add_mul, hqq, add_comm]
      | ⟨6, _⟩ =>
        rw [h2.2.2.2.2.2.2.1, h1.2.2.1, h1.2.2.2.2.1]
        dsimp only [v3, δ, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, zero_add, mul_one]
        rw [add_comm]
      | ⟨7, _⟩ => rw [h2.2.2.2.2.2.2.2, h1.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1]; dsimp only [v3, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    let z : Fin 8 → k := vAdd (vSmul (q⁻¹ * q⁻¹) (vBasis ⟨3, by omega⟩))
        (vAdd (vSmul q⁻¹ (vBasis ⟨5, by omega⟩)) (vBasis ⟨6, by omega⟩))
    have hSz : S.toFun z = fun _ => 0 := hKillS δ z hδ_ne (hF2v3_eq ▸ hSF2v3)
    have hcomb5 : vAdd (vAdd z (vSmul (-(q⁻¹ * q⁻¹)) (M.opF w1))) (vSmul q (M.opF w2)) =
        vSmul (q + q⁻¹ + q⁻¹ * (q⁻¹ * q⁻¹)) (vBasis ⟨5, by omega⟩) := by
      rw [hFw1_eq, hFw2_eq]
      funext p
      match p with
      | ⟨0, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨1, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨3, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, mul_one, add_neg_cancel]
      | ⟨4, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨5, _⟩ =>
        dsimp only [z, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg']
        ac_rfl
      | ⟨6, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one, mul_neg, hqq, add_neg_cancel]
      | ⟨7, _⟩ => dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
    have hSb5 : S.toFun (vBasis ⟨5, by omega⟩) = fun _ => 0 := by
      apply hKillS _ _ hq3_ne
      rw [← hcomb5, S.lin.1, S.lin.1, S.lin.2, S.lin.2, hSz, hSFw1, hSFw2]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, mul_zero, add_zero, add_zero]
    have hSb3 : S.toFun (vBasis ⟨3, by omega⟩) = fun _ => 0 := by
      have heq : vBasis ⟨3, by omega⟩ = vAdd (M.opF w1) (vSmul q⁻¹ (vBasis ⟨5, by omega⟩)) := by
        rw [hFw1_eq]; funext p; dsimp only [vAdd, vSmul, vBasis]
        rw [add_assoc, neg_mul, neg_add_cancel, add_zero]
      rw [heq, S.lin.1, S.lin.2, hSFw1, hSb5]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, add_zero]
    have hSb6 : S.toFun (vBasis ⟨6, by omega⟩) = fun _ => 0 := by
      apply hKillS (-q⁻¹) _ hneg_qi_ne
      have heq : vSmul (-q⁻¹) (vBasis ⟨6, by omega⟩) = vAdd (M.opF w2) (vSmul (-1 : k) (vBasis ⟨5, by omega⟩)) := by
        rw [hFw2_eq]; funext p; dsimp only [vAdd, vSmul]
        rw [neg_one_mul, add_comm (vBasis _ p), add_assoc, add_neg_cancel, add_zero]
      rw [heq, S.lin.1, S.lin.2, hSFw2, hSb5]
      funext _; dsimp only [vAdd, vSmul]; rw [mul_zero, add_zero]
    -- Weight -3: `F z = qInt q 3 • vBasis 7`
    have hFz_eq : M.opF z = vSmul (qInt q 3) (vBasis ⟨7, by omega⟩) := by
      funext p; have h := hMF z
      match p with
      | ⟨0, _⟩ => rw [h.1]; dsimp only [vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero]
      | ⟨1, _⟩ => rw [h.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨2, _⟩ => rw [h.2.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨3, _⟩ => rw [h.2.2.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨4, _⟩ => rw [h.2.2.2.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨5, _⟩ => rw [h.2.2.2.2.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨6, _⟩ => rw [h.2.2.2.2.2.2.1]; dsimp only [z, vAdd, vSmul, vBasis]; simp only [Fin.mk.injEq, ite_false, Nat.reduceEqDiff, mul_zero, add_zero]
      | ⟨7, _⟩ =>
        rw [h.2.2.2.2.2.2.2]; dsimp only [z, vAdd, vSmul, vBasis]
        simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one]
        rw [hqq, qInt_three_eq hq, add_mul, mul_add, mul_add, hqq, mul_comm q⁻¹ q, hqq, sub_eq_add_neg]
        calc q⁻¹ * q⁻¹ + 1 + q * q
            = q * q + 1 + q⁻¹ * q⁻¹ + (1 + -1) := by rw [add_neg_cancel, add_zero]; ac_rfl
          _ = q * q + 1 + (1 + q⁻¹ * q⁻¹) + -1 := by ac_rfl
    have hSb7 : S.toFun (vBasis ⟨7, by omega⟩) = fun _ => 0 := by
      apply hKillS (qInt q 3) _ (qInt_ne_zero hq (by omega : 1 ≤ 3))
      rw [← hFz_eq, S.commF, hSz, hMF0]
    intro v
    rw [vBasis_decomp v, lin_vFinSum S.lin]
    funext p; dsimp only [vFinSum, uqZero]
    rw [finSum_congr (g := fun _ : Fin 8 => (0 : k))]
    · exact finSum_zero
    · intro r; rw [S.lin.2]
      have hr : S.toFun (vBasis r) = fun _ => 0 := by
        match r with
        | ⟨0, _⟩ => exact hSv3
        | ⟨1, _⟩ => exact hSb1
        | ⟨2, _⟩ => exact hSb2
        | ⟨3, _⟩ => exact hSb3
        | ⟨4, _⟩ => exact hSb4
        | ⟨5, _⟩ => exact hSb5
        | ⟨6, _⟩ => exact hSb6
        | ⟨7, _⟩ => exact hSb7
      rw [hr]; dsimp only [vSmul]; exact mul_zero _
  -- Action of `comb a0 a1 a2 a3 a4` on `v3, w1, w2`
  let comb (a0 a1 a2 a3 a4 : k) : UqEnd M :=
    uqAdd (uqSmul a0 (uqId M))
      (uqAdd (uqSmul a1 e0)
        (uqAdd (uqSmul a2 e1)
          (uqAdd (uqSmul a3 (uqComp e0 e1)) (uqSmul a4 (uqComp e1 e0)))))
  have hcomb_v3 : ∀ a0 a1 a2 a3 a4, (comb a0 a1 a2 a3 a4).toFun v3 = vSmul a0 v3 := by
    intro a0 a1 a2 a3 a4
    have he00 : e0.toFun (fun _ => 0) = fun _ => 0 := by
      have h := e0.lin.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h; rw [h]; exact funext (fun _ => zero_mul _)
    have he10 : e1.toFun (fun _ => 0) = fun _ => 0 := by
      have h := e1.lin.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h; rw [h]; exact funext (fun _ => zero_mul _)
    funext p
    dsimp only [comb, uqAdd, uqSmul, uqId, uqComp, vAdd, vSmul]
    rw [he0_v3, he1_v3, he00, he10]
    simp only [mul_zero, add_zero]
  have hcomb_w1 : ∀ a0 a1 a2 a3 a4, (comb a0 a1 a2 a3 a4).toFun w1 =
      vAdd (vSmul (a0 + a1 * δ + a3) w1) (vSmul (-a2 - a4 * δ) w2) := by
    intro a0 a1 a2 a3 a4
    have he0e1 : e0.toFun (e1.toFun w1) = w1 := by
      rw [he1_w1, e0.lin.2, he0_w2]; funext p; dsimp only [vSmul]; rw [← mul_assoc, neg_mul_neg, one_mul, one_mul]
    have he1e0 : e1.toFun (e0.toFun w1) = vSmul (-δ) w2 := by
      rw [he0_w1, e1.lin.2, he1_w1]; funext p; dsimp only [vSmul]; rw [← mul_assoc, mul_neg, mul_one]
    funext p
    dsimp only [comb, uqAdd, uqSmul, uqId, uqComp, vAdd, vSmul]
    rw [he0e1, he1e0, he0_w1, he1_w1]
    dsimp only [vSmul]
    simp only [add_mul, neg_mul, mul_neg, mul_one, ← mul_assoc, sub_eq_add_neg]
    calc a0 * w1 p + (a1 * δ * w1 p + (-(a2 * w2 p) + (a3 * w1 p + -(a4 * δ * w2 p))))
        = a0 * w1 p + (a1 * δ * w1 p + (a3 * w1 p + (-(a2 * w2 p) + -(a4 * δ * w2 p)))) := by
            congr 2; rw [add_left_comm']
      _ = a0 * w1 p + a1 * δ * w1 p + a3 * w1 p + (-(a2 * w2 p) + -(a4 * δ * w2 p)) := by
            rw [← add_assoc, ← add_assoc]
  have hcomb_w2 : ∀ a0 a1 a2 a3 a4, (comb a0 a1 a2 a3 a4).toFun w2 =
      vAdd (vSmul (-a1 - a3 * δ) w1) (vSmul (a0 + a2 * δ + a4) w2) := by
    intro a0 a1 a2 a3 a4
    have he0e1 : e0.toFun (e1.toFun w2) = vSmul (-δ) w1 := by
      rw [he1_w2, e0.lin.2, he0_w2]; funext p; dsimp only [vSmul]; rw [← mul_assoc, mul_neg, mul_one]
    have he1e0 : e1.toFun (e0.toFun w2) = w2 := by
      rw [he0_w2, e1.lin.2, he1_w1]; funext p; dsimp only [vSmul]; rw [← mul_assoc, neg_mul_neg, one_mul, one_mul]
    funext p
    dsimp only [comb, uqAdd, uqSmul, uqId, uqComp, vAdd, vSmul]
    rw [he0e1, he1e0, he0_w2, he1_w2]
    dsimp only [vSmul]
    simp only [add_mul, neg_mul, mul_neg, mul_one, ← mul_assoc, sub_eq_add_neg]
    calc a0 * w2 p + (-(a1 * w1 p) + (a2 * δ * w2 p + (-(a3 * δ * w1 p) + a4 * w2 p)))
        = -(a1 * w1 p) + (a0 * w2 p + (-(a3 * δ * w1 p) + (a2 * δ * w2 p + a4 * w2 p))) := by
            rw [add_left_comm' (a0 * w2 p), add_left_comm' (a2 * δ * w2 p)]
      _ = -(a1 * w1 p) + (-(a3 * δ * w1 p) + (a0 * w2 p + (a2 * δ * w2 p + a4 * w2 p))) := by
            congr 1; rw [add_left_comm']
      _ = -(a1 * w1 p) + -(a3 * δ * w1 p) + (a0 * w2 p + a2 * δ * w2 p + a4 * w2 p) := by
            rw [← add_assoc (-(a1 * w1 p)), ← add_assoc (a0 * w2 p)]
  let D : k := δ * δ - 1
  have hD_ne : D ≠ 0 := by
    dsimp only [D, δ]; rw [← qInt_three_eq hq]; exact qInt_ne_zero hq (by omega : 1 ≤ 3)
  have hDD : D⁻¹ * D = 1 := inv_mul_cancel₀' hD_ne
  refine ⟨e0, e1, he0_fun, he1_fun, fun T => ?_⟩
  have hTv3 : T.toFun v3 = vSmul (T.toFun v3 ⟨0, by omega⟩) v3 :=
    hWt3 (T.toFun v3) (by rw [← T.commK, hKv3, T.lin.2])
  have hTw1 : T.toFun w1 = vAdd (vSmul (-q * T.toFun w1 ⟨4, by omega⟩) w1) (vSmul (T.toFun w1 ⟨1, by omega⟩) w2) :=
    hWt1HW (T.toFun w1) (by rw [← T.commK, hKw1, T.lin.2]) (by
      rw [← T.commE, hEw1]
      have h := T.lin.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h; rw [h]; dsimp only [vSmul]; exact zero_mul _)
  have hTw2 : T.toFun w2 = vAdd (vSmul (-q * T.toFun w2 ⟨4, by omega⟩) w1) (vSmul (T.toFun w2 ⟨1, by omega⟩) w2) :=
    hWt1HW (T.toFun w2) (by rw [← T.commK, hKw2, T.lin.2]) (by
      rw [← T.commE, hEw2]
      have h := T.lin.2 0 (fun _ => 0)
      have hz : vSmul (0 : k) (fun _ : Fin 8 => (0 : k)) = fun _ => 0 := funext (fun _ => zero_mul 0)
      rw [hz] at h; rw [h]; dsimp only [vSmul]; exact zero_mul _)
  let m0 : k := T.toFun v3 ⟨0, by omega⟩
  let m11 : k := -q * T.toFun w1 ⟨4, by omega⟩
  let m21 : k := T.toFun w1 ⟨1, by omega⟩
  let m12 : k := -q * T.toFun w2 ⟨4, by omega⟩
  let m22 : k := T.toFun w2 ⟨1, by omega⟩
  let c0 : k := m0
  let c1 : k := D⁻¹ * (δ * (m11 - m0) + m12)
  let c3 : k := D⁻¹ * (-(m11 - m0) - δ * m12)
  let c2 : k := D⁻¹ * (δ * (m22 - m0) + m21)
  let c4 : k := D⁻¹ * (-(m22 - m0) - δ * m21)
  have hsolve : ∀ x y : k,
      (D⁻¹ * (δ * x + y)) * δ + (D⁻¹ * (-x - δ * y)) = x ∧
      -(D⁻¹ * (δ * x + y)) - (D⁻¹ * (-x - δ * y)) * δ = y := by
    intro x y; constructor
    · calc (D⁻¹ * (δ * x + y)) * δ + (D⁻¹ * (-x - δ * y))
          = D⁻¹ * ((δ * x + y) * δ + (-x - δ * y)) := by rw [mul_assoc, ← mul_add]
        _ = D⁻¹ * (D * x) := by
          congr 1; dsimp only [D]
          rw [add_mul, sub_mul, one_mul, mul_comm (δ * x) δ, ← mul_assoc,
            sub_eq_add_neg, sub_eq_add_neg, mul_comm y δ]
          calc δ * δ * x + δ * y + (-x + -(δ * y))
              = (δ * δ * x + -x) + (δ * y + -(δ * y)) := by ac_rfl
            _ = δ * δ * x + -x := by rw [add_neg_cancel, add_zero]
        _ = x := by rw [← mul_assoc, hDD, one_mul]
    · calc -(D⁻¹ * (δ * x + y)) - (D⁻¹ * (-x - δ * y)) * δ
          = D⁻¹ * (-(δ * x + y) - (-x - δ * y) * δ) := by
            rw [mul_assoc, ← mul_neg, sub_eq_add_neg, ← mul_neg, ← mul_add, ← sub_eq_add_neg]
        _ = D⁻¹ * (D * y) := by
          congr 1; dsimp only [D]
          simp only [add_mul, neg_mul, one_mul, sub_eq_add_neg, neg_add', neg_neg']
          rw [mul_comm x δ, mul_comm (δ * y) δ, ← mul_assoc]
          calc -(δ * x) + -y + (δ * x + δ * δ * y)
              = (-(δ * x) + δ * x) + (δ * δ * y + -y) := by ac_rfl
            _ = δ * δ * y + -y := by rw [neg_add_cancel, zero_add]
        _ = y := by rw [← mul_assoc, hDD, one_mul]
  have hT_eq_comb : UqHomEq T (comb c0 c1 c2 c3 c4) := by
    have hS := hSpan (uqAdd T (uqSmul (-1 : k) (comb c0 c1 c2 c3 c4))) ?_ ?_ ?_
    · intro v; funext p
      have hp := congrFun (hS v) p
      dsimp only [uqAdd, uqSmul, uqZero, vAdd, vSmul] at hp
      rw [neg_one_mul, ← sub_eq_add_neg] at hp
      exact sub_eq_zero' hp
    · dsimp only [uqAdd, uqSmul]
      rw [hTv3, hcomb_v3]
      funext p; dsimp only [vAdd, vSmul, c0, m0]; rw [neg_one_mul, add_neg_cancel]
    · dsimp only [uqAdd, uqSmul]
      rw [hTw1, hcomb_w1]
      have hs1 := (hsolve (m11 - m0) m12).1
      have hs2 := (hsolve (m22 - m0) m21).2
      have h1 : c0 + c1 * δ + c3 = m11 := by
        dsimp only [c0, c1, c3]; rw [add_assoc, hs1, hadd_sub_cancel]
      have h2 : -c2 - c4 * δ = m21 := hs2
      rw [h1, h2]
      funext p; dsimp only [vAdd, vSmul, m11, m21]; rw [neg_one_mul, add_neg_cancel]
    · dsimp only [uqAdd, uqSmul]
      rw [hTw2, hcomb_w2]
      have hs1 := (hsolve (m11 - m0) m12).2
      have hs2 := (hsolve (m22 - m0) m21).1
      have h1 : -c1 - c3 * δ = m12 := hs1
      have h2 : c0 + c2 * δ + c4 = m22 := by
        dsimp only [c0, c2, c4]; rw [add_assoc, hs2, hadd_sub_cancel]
      rw [h1, h2]
      funext p; dsimp only [vAdd, vSmul, m12, m22]; rw [neg_one_mul, add_neg_cancel]
  refine ⟨c0, c1, c2, c3, c4, hT_eq_comb, fun a0 a1 a2 a3 a4 hTa => ?_⟩
  have heq : UqHomEq (comb a0 a1 a2 a3 a4) (comb c0 c1 c2 c3 c4) := fun v =>
    (hTa v).symm.trans (hT_eq_comb v)
  have ha0 : a0 = c0 := by
    have hv := congrFun (heq v3) ⟨0, by omega⟩
    rw [hcomb_v3, hcomb_v3] at hv
    dsimp only [vSmul, v3, vBasis] at hv
    simpa only [Fin.mk.injEq, ite_true, mul_one] using hv
  have huniq : ∀ x1 y1 x2 y2 : k,
      x1 * δ + y1 = x2 * δ + y2 → -x1 - y1 * δ = -x2 - y2 * δ → x1 = x2 ∧ y1 = y2 := by
    intro x1 y1 x2 y2 hA hB
    have hdx : D * (x1 - x2) = 0 := by
      have h1 : (x1 - x2) * δ + (y1 - y2) = 0 := by
        rw [sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        have hsub : (x1 * δ + y1) - (x2 * δ + y2) = 0 := by rw [hA, sub_self]
        rw [sub_eq_add_neg, neg_add'] at hsub
        calc x1 * δ + -(x2 * δ) + (y1 + -y2) = x1 * δ + y1 + (-(x2 * δ) + -y2) := by ac_rfl
          _ = 0 := hsub
      have h2 : -(x1 - x2) - (y1 - y2) * δ = 0 := by
        have hsub : (-x1 - y1 * δ) - (-x2 - y2 * δ) = 0 := by rw [hB, sub_self]
        simp only [sub_eq_add_neg, neg_add', neg_neg'] at hsub
        simp only [add_mul, sub_eq_add_neg, neg_add', neg_mul, neg_neg']
        calc -x1 + x2 + (-(y1 * δ) + y2 * δ)
            = -x1 + -(y1 * δ) + (x2 + y2 * δ) := by ac_rfl
          _ = 0 := hsub
      have h3 := congrArg (· * δ) h1
      rw [zero_mul, add_mul, mul_assoc] at h3
      calc D * (x1 - x2)
          = ((x1 - x2) * (δ * δ) + (y1 - y2) * δ) + (-(x1 - x2) - (y1 - y2) * δ) := by
            dsimp only [D]
            rw [sub_mul, one_mul, mul_comm (δ * δ) (x1 - x2), sub_eq_add_neg ((x1 - x2) * (δ * δ)),
              sub_eq_add_neg (-(x1 - x2))]
            calc (x1 - x2) * (δ * δ) + -(x1 - x2)
                = (x1 - x2) * (δ * δ) + -(x1 - x2) + ((y1 - y2) * δ + -((y1 - y2) * δ)) := by rw [add_neg_cancel, add_zero]
              _ = (x1 - x2) * (δ * δ) + (y1 - y2) * δ + (-(x1 - x2) + -((y1 - y2) * δ)) := by ac_rfl
        _ = 0 + 0 := by rw [h3, h2]
        _ = 0 := add_zero 0
    have hx : x1 = x2 := by
      rcases mul_eq_zero' hdx with h0 | h1
      · exact absurd h0 hD_ne
      · exact sub_eq_zero' h1
    subst hx
    have hy : y1 - y2 = 0 := by
      have := congrArg (fun t => t - x1 * δ) hA
      rw [add_comm (x1 * δ) y1, add_comm (x1 * δ) y2, hadd_sub_cancel_right, hadd_sub_cancel_right] at this
      rw [this, sub_self]
    exact ⟨rfl, sub_eq_zero' hy⟩
  have hw1_4 := congrFun (heq w1) ⟨4, by omega⟩
  have hw1_1 := congrFun (heq w1) ⟨1, by omega⟩
  have hw2_4 := congrFun (heq w2) ⟨4, by omega⟩
  have hw2_1 := congrFun (heq w2) ⟨1, by omega⟩
  rw [hcomb_w1, hcomb_w1] at hw1_4 hw1_1
  rw [hcomb_w2, hcomb_w2] at hw2_4 hw2_1
  dsimp only [vAdd, vSmul, w1, w2, vBasis] at hw1_4 hw1_1 hw2_4 hw2_1
  simp only [Fin.mk.injEq, ite_true, ite_false, Nat.reduceEqDiff, mul_zero, add_zero, zero_add, mul_one] at hw1_4 hw1_1 hw2_4 hw2_1
  have hcancel_qi : ∀ u v : k, u * (-q⁻¹) = v * (-q⁻¹) → u = v := fun u v huv => by
    have hsub : (u - v) * (-q⁻¹) = 0 := by rw [sub_mul, huv, sub_self]
    rcases mul_eq_zero' hsub with h1 | h2
    · exact sub_eq_zero' h1
    · exact absurd h2 (fun h => inv_ne_zero' hq0 ((neg_neg' q⁻¹).symm.trans ((congrArg Neg.neg h).trans neg_zero)))
  have h11 : a0 + a1 * δ + a3 = c0 + c1 * δ + c3 := hcancel_qi _ _ hw1_4
  have h12 : -a1 - a3 * δ = -c1 - c3 * δ := hcancel_qi _ _ hw2_4
  have h21 : -a2 - a4 * δ = -c2 - c4 * δ := hw1_1
  have h22 : a0 + a2 * δ + a4 = c0 + c2 * δ + c4 := hw2_1
  rw [ha0] at h11 h22
  have h11' : a1 * δ + a3 = c1 * δ + c3 := by
    have := congrArg (fun t => t - c0) h11
    rw [add_assoc, add_assoc, add_comm c0, add_comm c0, hadd_sub_cancel_right, hadd_sub_cancel_right] at this
    exact this
  have h22' : a2 * δ + a4 = c2 * δ + c4 := by
    have := congrArg (fun t => t - c0) h22
    rw [add_assoc, add_assoc, add_comm c0, add_comm c0, hadd_sub_cancel_right, hadd_sub_cancel_right] at this
    exact this
  obtain ⟨ha1, ha3⟩ := huniq a1 a3 c1 c3 h11' h12
  obtain ⟨ha2, ha4⟩ := huniq a2 a4 c2 c4 h22' h21
  exact ⟨ha0, ha1, ha2, ha3, ha4⟩

private theorem main_proof : type_of% @OMA.S_mo_492358.main := by
  intro k _ q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; exact ⟨mkIrrepMod hq d, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro m n M N; exact ⟨mkTensorMod hq.1 M N, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro d L hL T; exact schur_end hq L hL T
  · intro d₁ d₂ L₁ L₂ hL₁ hL₂ hne f; exact schur_hom_zero hq L₁ L₂ hL₁ hL₂ hne f
  · intro d Ld L2 hLd hL2; exact part2_structure hq d Ld L2 hLd hL2
  · intro d n M hM; exact part3_tl hq d n M hM
  · exact ⟨part4_A12 hq, part4_A13 hq, part4_A22 hq⟩

end

end OMA.P_mo_492358

theorem OMA.solution : type_of% @OMA.S_mo_492358.main :=
  OMA.P_mo_492358.main_proof
