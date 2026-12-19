import OMAStatements.S_mo_386051

open OMA.S_mo_386051

namespace OMA.P_mo_386051

/-! ## Constructible numbers -/

lemma constructible_rat (q : ℚ) : Constructible (q : ℝ) :=
  fun K _ => SubfieldClass.ratCast_mem K q

lemma constructible_nat (n : ℕ) : Constructible (n : ℝ) :=
  fun K _ => natCast_mem K n

lemma constructible_zero : Constructible 0 := by simpa using constructible_nat 0

lemma constructible_one : Constructible 1 := by simpa using constructible_nat 1

lemma constructible_two : Constructible 2 := by simpa using constructible_nat 2

lemma constructible_ofNat (n : ℕ) [n.AtLeastTwo] : Constructible (OfNat.ofNat n) := by
  rw [← Nat.cast_ofNat]
  exact constructible_nat n

lemma constructible_add {x y : ℝ} (hx : Constructible x) (hy : Constructible y) :
    Constructible (x + y) :=
  fun K hK => K.add_mem (hx K hK) (hy K hK)

lemma constructible_sub {x y : ℝ} (hx : Constructible x) (hy : Constructible y) :
    Constructible (x - y) :=
  fun K hK => K.sub_mem (hx K hK) (hy K hK)

lemma constructible_neg {x : ℝ} (hx : Constructible x) : Constructible (-x) :=
  fun K hK => K.neg_mem (hx K hK)

lemma constructible_mul {x y : ℝ} (hx : Constructible x) (hy : Constructible y) :
    Constructible (x * y) :=
  fun K hK => K.mul_mem (hx K hK) (hy K hK)

lemma constructible_div {x y : ℝ} (hx : Constructible x) (hy : Constructible y) :
    Constructible (x / y) :=
  fun K hK => K.div_mem (hx K hK) (hy K hK)

lemma constructible_sq {x : ℝ} (hx : Constructible x) : Constructible (x ^ 2) := by
  rw [sq]
  exact constructible_mul hx hx

lemma constructible_sqrt {x : ℝ} (hx : Constructible x) : Constructible (Real.sqrt x) :=
  fun K hK => hK x (hx K hK)

lemma my_lt_sqrt {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < b) : a < Real.sqrt b := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) h

lemma mul_bounds {a b a0 a1 b0 b1 : ℝ} (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0)
    (ha : a0 < a ∧ a < a1) (hb : b0 < b ∧ b < b1) :
    a0 * b0 < a * b ∧ a * b < a1 * b1 :=
  ⟨mul_lt_mul' (le_of_lt ha.1) hb.1 hb0 (lt_of_le_of_lt ha0 ha.1),
   mul_lt_mul ha.2 (le_of_lt hb.2) (lt_of_le_of_lt hb0 hb.1) (by linarith)⟩

lemma div_bounds {a b a0 a1 b0 b1 : ℝ} (ha0 : 0 ≤ a0) (hb0 : 0 < b0)
    (ha : a0 < a ∧ a < a1) (hb : b0 < b ∧ b < b1) :
    a0 / b1 < a / b ∧ a / b < a1 / b0 := by
  have hbpos : 0 < b := lt_trans hb0 hb.1
  have hb1 : 0 < b1 := lt_trans hbpos hb.2
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hb1 hbpos]; nlinarith [ha.1, hb.2]
  · rw [div_lt_div_iff₀ hbpos hb0]; nlinarith [ha.2, hb.1]

/-! ## Real Jacobi elliptic curve with m = 1/2 -/

structure JPoint where
  s : ℝ
  c : ℝ
  d : ℝ
  hc : s ^ 2 + c ^ 2 = 1
  hd : s ^ 2 / 2 + d ^ 2 = 1

lemma JPoint.ext {P Q : JPoint} (hs : P.s = Q.s) (hc : P.c = Q.c) (hd : P.d = Q.d) : P = Q := by
  cases P
  cases Q
  simp only at hs hc hd
  subst hs hc hd
  rfl

lemma JPoint.s_sq_le_one (P : JPoint) : P.s ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg P.c, P.hc]

lemma JPoint.c_sq_le_one (P : JPoint) : P.c ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg P.s, P.hc]

lemma JPoint.d_sq_ge_half (P : JPoint) : 1 / 2 ≤ P.d ^ 2 := by
  nlinarith [P.s_sq_le_one, P.hd]

lemma JPoint.den_pos (P Q : JPoint) : 0 < 1 - P.s ^ 2 * Q.s ^ 2 / 2 := by
  nlinarith [P.s_sq_le_one, Q.s_sq_le_one, sq_nonneg P.s, sq_nonneg Q.s]

lemma JPoint.den_ne_zero (P Q : JPoint) : 1 - P.s ^ 2 * Q.s ^ 2 / 2 ≠ 0 :=
  ne_of_gt (P.den_pos Q)

def JPoint.Constructible (P : JPoint) : Prop :=
  OMA.S_mo_386051.Constructible P.s ∧
  OMA.S_mo_386051.Constructible P.c ∧
  OMA.S_mo_386051.Constructible P.d

def jzero : JPoint where
  s := 0
  c := 1
  d := 1
  hc := by norm_num
  hd := by norm_num

def jhalf : JPoint where
  s := 0
  c := -1
  d := 1
  hc := by norm_num
  hd := by norm_num

def jneg (P : JPoint) : JPoint where
  s := -P.s
  c := P.c
  d := P.d
  hc := by simpa using P.hc
  hd := by simpa using P.hd

noncomputable def jadd (P Q : JPoint) : JPoint where
  s := (P.s * Q.c * Q.d + Q.s * P.c * P.d) / (1 - P.s ^ 2 * Q.s ^ 2 / 2)
  c := (P.c * Q.c - P.s * Q.s * P.d * Q.d) / (1 - P.s ^ 2 * Q.s ^ 2 / 2)
  d := (P.d * Q.d - P.s ^ 2 * 0 - P.s * Q.s * P.c * Q.c / 2) / (1 - P.s ^ 2 * Q.s ^ 2 / 2)
  hc := by
    have h1 := P.hc
    have h2 := P.hd
    have h3 := Q.hc
    have h4 := Q.hd
    have hden := P.den_ne_zero Q
    set D : ℝ := 1 - P.s ^ 2 * Q.s ^ 2 / 2
    have hD : D ≠ 0 := hden
    have hrew :
        ((P.s * Q.c * Q.d + Q.s * P.c * P.d) / D) ^ 2 +
          ((P.c * Q.c - P.s * Q.s * P.d * Q.d) / D) ^ 2 =
        ((P.s * Q.c * Q.d + Q.s * P.c * P.d) ^ 2 +
          (P.c * Q.c - P.s * Q.s * P.d * Q.d) ^ 2) / D ^ 2 := by ring
    rw [hrew, div_eq_iff (pow_ne_zero 2 hD), one_mul]
    dsimp only [D]
    have hc1 : P.c ^ 2 = 1 - P.s ^ 2 := by linarith
    have hd1 : P.d ^ 2 = 1 - P.s ^ 2 / 2 := by linarith
    have hc2 : Q.c ^ 2 = 1 - Q.s ^ 2 := by linarith
    have hd2 : Q.d ^ 2 = 1 - Q.s ^ 2 / 2 := by linarith
    calc
      (P.s * Q.c * Q.d + Q.s * P.c * P.d) ^ 2 + (P.c * Q.c - P.s * Q.s * P.d * Q.d) ^ 2
        = P.s ^ 2 * Q.c ^ 2 * Q.d ^ 2 + Q.s ^ 2 * P.c ^ 2 * P.d ^ 2 +
          P.c ^ 2 * Q.c ^ 2 + P.s ^ 2 * Q.s ^ 2 * P.d ^ 2 * Q.d ^ 2 := by ring
      _ = P.s ^ 2 * (1 - Q.s ^ 2) * (1 - Q.s ^ 2 / 2) + Q.s ^ 2 * (1 - P.s ^ 2) * (1 - P.s ^ 2 / 2) +
          (1 - P.s ^ 2) * (1 - Q.s ^ 2) + P.s ^ 2 * Q.s ^ 2 * (1 - P.s ^ 2 / 2) * (1 - Q.s ^ 2 / 2) := by
          rw [hc1, hd1, hc2, hd2]
      _ = (1 - P.s ^ 2 * Q.s ^ 2 / 2) ^ 2 := by ring
  hd := by
    have h1 := P.hc
    have h2 := P.hd
    have h3 := Q.hc
    have h4 := Q.hd
    have hden := P.den_ne_zero Q
    set D : ℝ := 1 - P.s ^ 2 * Q.s ^ 2 / 2
    have hD : D ≠ 0 := hden
    have hrew :
        ((P.s * Q.c * Q.d + Q.s * P.c * P.d) / D) ^ 2 / 2 +
          ((P.d * Q.d - P.s ^ 2 * 0 - P.s * Q.s * P.c * Q.c / 2) / D) ^ 2 =
        ((P.s * Q.c * Q.d + Q.s * P.c * P.d) ^ 2 / 2 +
          (P.d * Q.d - P.s ^ 2 * 0 - P.s * Q.s * P.c * Q.c / 2) ^ 2) / D ^ 2 := by ring
    rw [hrew, div_eq_iff (pow_ne_zero 2 hD), one_mul]
    dsimp only [D]
    have hc1 : P.c ^ 2 = 1 - P.s ^ 2 := by linarith
    have hd1 : P.d ^ 2 = 1 - P.s ^ 2 / 2 := by linarith
    have hc2 : Q.c ^ 2 = 1 - Q.s ^ 2 := by linarith
    have hd2 : Q.d ^ 2 = 1 - Q.s ^ 2 / 2 := by linarith
    calc
      (P.s * Q.c * Q.d + Q.s * P.c * P.d) ^ 2 / 2 +
          (P.d * Q.d - P.s ^ 2 * 0 - P.s * Q.s * P.c * Q.c / 2) ^ 2
        = (P.s ^ 2 * Q.c ^ 2 * Q.d ^ 2 + Q.s ^ 2 * P.c ^ 2 * P.d ^ 2) / 2 +
          P.d ^ 2 * Q.d ^ 2 + P.s ^ 2 * Q.s ^ 2 * P.c ^ 2 * Q.c ^ 2 / 4 := by ring
      _ = (P.s ^ 2 * (1 - Q.s ^ 2) * (1 - Q.s ^ 2 / 2) + Q.s ^ 2 * (1 - P.s ^ 2) * (1 - P.s ^ 2 / 2)) / 2 +
          (1 - P.s ^ 2 / 2) * (1 - Q.s ^ 2 / 2) + P.s ^ 2 * Q.s ^ 2 * (1 - P.s ^ 2) * (1 - Q.s ^ 2) / 4 := by
          rw [hc1, hd1, hc2, hd2]
      _ = (1 - P.s ^ 2 * Q.s ^ 2 / 2) ^ 2 := by ring

lemma jadd_constructible {P Q : JPoint} (hP : P.Constructible) (hQ : Q.Constructible) :
    (jadd P Q).Constructible := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [jadd]
    exact constructible_div
      (constructible_add (constructible_mul (constructible_mul hP.1 hQ.2.1) hQ.2.2)
        (constructible_mul (constructible_mul hQ.1 hP.2.1) hP.2.2))
      (constructible_sub constructible_one
        (constructible_div (constructible_mul (constructible_sq hP.1) (constructible_sq hQ.1))
          constructible_two))
  · simp only [jadd]
    exact constructible_div
      (constructible_sub (constructible_mul hP.2.1 hQ.2.1)
        (constructible_mul (constructible_mul (constructible_mul hP.1 hQ.1) hP.2.2) hQ.2.2))
      (constructible_sub constructible_one
        (constructible_div (constructible_mul (constructible_sq hP.1) (constructible_sq hQ.1))
          constructible_two))
  · simp only [jadd]
    exact constructible_div
      (constructible_sub
        (constructible_sub (constructible_mul hP.2.2 hQ.2.2)
          (constructible_mul (constructible_sq hP.1) constructible_zero))
        (constructible_div (constructible_mul (constructible_mul (constructible_mul hP.1 hQ.1) hP.2.1) hQ.2.1)
          constructible_two))
      (constructible_sub constructible_one
        (constructible_div (constructible_mul (constructible_sq hP.1) (constructible_sq hQ.1))
          constructible_two))

lemma jneg_constructible {P : JPoint} (hP : P.Constructible) : (jneg P).Constructible :=
  ⟨constructible_neg hP.1, hP.2.1, hP.2.2⟩

lemma jadd_comm (P Q : JPoint) : jadd P Q = jadd Q P := by
  apply JPoint.ext <;> simp [jadd] <;> ring

lemma jadd_zero (P : JPoint) : jadd P jzero = P := by
  apply JPoint.ext <;> simp [jadd, jzero]

lemma zero_jadd (P : JPoint) : jadd jzero P = P := by
  rw [jadd_comm, jadd_zero]

lemma jadd_jneg (P : JPoint) : jadd P (jneg P) = jzero := by
  have hden := P.den_ne_zero (jneg P)
  simp only [jneg] at hden
  have h1 := P.hc
  have h2 := P.hd
  apply JPoint.ext
  · simp [jadd, jneg, jzero]
  · simp only [jadd, jneg, jzero]
    rw [div_eq_iff hden, one_mul]
    calc
      P.c * P.c - P.s * (-P.s) * P.d * P.d = P.c ^ 2 + P.s ^ 2 * P.d ^ 2 := by ring
      _ = (1 - P.s ^ 2) + P.s ^ 2 * (1 - P.s ^ 2 / 2) := by
          rw [show P.c ^ 2 = 1 - P.s ^ 2 by linarith, show P.d ^ 2 = 1 - P.s ^ 2 / 2 by linarith]
      _ = 1 - P.s ^ 2 * (-P.s) ^ 2 / 2 := by ring
  · simp only [jadd, jneg, jzero]
    rw [div_eq_iff hden, one_mul]
    calc
      P.d * P.d - P.s ^ 2 * 0 - P.s * (-P.s) * P.c * P.c / 2 = P.d ^ 2 + P.s ^ 2 * P.c ^ 2 / 2 := by ring
      _ = (1 - P.s ^ 2 / 2) + P.s ^ 2 * (1 - P.s ^ 2) / 2 := by
          rw [show P.c ^ 2 = 1 - P.s ^ 2 by linarith, show P.d ^ 2 = 1 - P.s ^ 2 / 2 by linarith]
      _ = 1 - P.s ^ 2 * (-P.s) ^ 2 / 2 := by ring

lemma jadd_jhalf (P : JPoint) :
    jadd P jhalf = ⟨-P.s, -P.c, P.d, by simpa using P.hc, by simpa using P.hd⟩ := by
  apply JPoint.ext <;> simp [jadd, jhalf] <;> ring

lemma jhalf_jadd (P : JPoint) :
    jadd jhalf P = ⟨-P.s, -P.c, P.d, by simpa using P.hc, by simpa using P.hd⟩ := by
  rw [jadd_comm, jadd_jhalf]

lemma jhalf_jadd_jhalf : jadd jhalf jhalf = jzero := by
  apply JPoint.ext <;> simp [jadd, jhalf, jzero]

lemma jneg_jhalf : jneg jhalf = jhalf := by
  apply JPoint.ext <;> simp [jneg, jhalf]

set_option maxHeartbeats 800000 in
lemma jadd_assoc (P Q R : JPoint) : jadd (jadd P Q) R = jadd P (jadd Q R) := by
  have hdenPQ := P.den_ne_zero Q
  have hdenQR := Q.den_ne_zero R
  have hdenL := (jadd P Q).den_ne_zero R
  have hdenR := P.den_ne_zero (jadd Q R)
  have hc1 : P.c ^ 2 = 1 - P.s ^ 2 := by linarith [P.hc]
  have hd1 : P.d ^ 2 = 1 - P.s ^ 2 / 2 := by linarith [P.hd]
  have hc2 : Q.c ^ 2 = 1 - Q.s ^ 2 := by linarith [Q.hc]
  have hd2 : Q.d ^ 2 = 1 - Q.s ^ 2 / 2 := by linarith [Q.hd]
  have hc3 : R.c ^ 2 = 1 - R.s ^ 2 := by linarith [R.hc]
  have hd3 : R.d ^ 2 = 1 - R.s ^ 2 / 2 := by linarith [R.hd]
  have hc1_3 : P.c ^ 3 = P.c * (1 - P.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination P.c * hc1
  have hd1_3 : P.d ^ 3 = P.d * (1 - P.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination P.d * hd1
  have hc2_3 : Q.c ^ 3 = Q.c * (1 - Q.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination Q.c * hc2
  have hd2_3 : Q.d ^ 3 = Q.d * (1 - Q.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination Q.d * hd2
  have hc3_3 : R.c ^ 3 = R.c * (1 - R.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination R.c * hc3
  have hd3_3 : R.d ^ 3 = R.d * (1 - R.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination R.d * hd3
  have hc2_4 : Q.c ^ 4 = (1 - Q.s ^ 2) ^ 2 := by
    rw [show Q.c ^ 4 = (Q.c ^ 2) ^ 2 by ring, hc2]
  have hd2_4 : Q.d ^ 4 = (1 - Q.s ^ 2 / 2) ^ 2 := by
    rw [show Q.d ^ 4 = (Q.d ^ 2) ^ 2 by ring, hd2]
  set D12 : ℝ := 1 - P.s ^ 2 * Q.s ^ 2 / 2
  set D23 : ℝ := 1 - Q.s ^ 2 * R.s ^ 2 / 2
  set s12n : ℝ := P.s * Q.c * Q.d + Q.s * P.c * P.d
  set c12n : ℝ := P.c * Q.c - P.s * Q.s * P.d * Q.d
  set d12n : ℝ := P.d * Q.d - P.s ^ 2 * 0 - P.s * Q.s * P.c * Q.c / 2
  set s23n : ℝ := Q.s * R.c * R.d + R.s * Q.c * Q.d
  set c23n : ℝ := Q.c * R.c - Q.s * R.s * Q.d * R.d
  set d23n : ℝ := Q.d * R.d - Q.s ^ 2 * 0 - Q.s * R.s * Q.c * R.c / 2
  set DL : ℝ := 1 - (s12n / D12) ^ 2 * R.s ^ 2 / 2
  set DR : ℝ := 1 - P.s ^ 2 * (s23n / D23) ^ 2 / 2
  set DLn : ℝ := D12 ^ 2 - s12n ^ 2 * R.s ^ 2 / 2
  set DRn : ℝ := D23 ^ 2 - P.s ^ 2 * s23n ^ 2 / 2
  have hD12 : D12 ≠ 0 := hdenPQ
  have hD23 : D23 ≠ 0 := hdenQR
  have hDL : DL ≠ 0 := by simpa [DL, s12n, D12, jadd] using hdenL
  have hDR : DR ≠ 0 := by simpa [DR, s23n, D23, jadd] using hdenR
  have hDL_div : DL = DLn / D12 ^ 2 := by
    dsimp only [DL, DLn]
    field_simp [hD12]
  have hDR_div : DR = DRn / D23 ^ 2 := by
    dsimp only [DR, DRn]
    field_simp [hD23]
  have hDLn : DLn ≠ 0 := by
    intro h0
    apply hDL
    rw [hDL_div, h0, zero_div]
  have hDRn : DRn ≠ 0 := by
    intro h0
    apply hDR
    rw [hDR_div, h0, zero_div]
  apply JPoint.ext
  change (s12n / D12 * R.c * R.d + R.s * (c12n / D12) * (d12n / D12)) / DL =
    (P.s * (c23n / D23) * (d23n / D23) + s23n / D23 * P.c * P.d) / DR
  rw [hDL_div, hDR_div]
  rw [show (s12n / D12 * R.c * R.d + R.s * (c12n / D12) * (d12n / D12)) / (DLn / D12 ^ 2) =
      (s12n * R.c * R.d * D12 + R.s * c12n * d12n) / DLn by field_simp [hD12, hDLn]]
  rw [show (P.s * (c23n / D23) * (d23n / D23) + s23n / D23 * P.c * P.d) / (DRn / D23 ^ 2) =
      (P.s * c23n * d23n + s23n * P.c * P.d * D23) / DRn by field_simp [hD23, hDRn]]
  rw [div_eq_div_iff hDLn hDRn, ← sub_eq_zero]
  rotate_left 1
  change (c12n / D12 * R.c - s12n / D12 * R.s * (d12n / D12) * R.d) / DL =
    (P.c * (c23n / D23) - P.s * (s23n / D23) * P.d * (d23n / D23)) / DR
  rw [hDL_div, hDR_div]
  rw [show (c12n / D12 * R.c - s12n / D12 * R.s * (d12n / D12) * R.d) / (DLn / D12 ^ 2) =
      (c12n * R.c * D12 - s12n * R.s * d12n * R.d) / DLn by field_simp [hD12, hDLn]]
  rw [show (P.c * (c23n / D23) - P.s * (s23n / D23) * P.d * (d23n / D23)) / (DRn / D23 ^ 2) =
      (P.c * c23n * D23 - P.s * s23n * P.d * d23n) / DRn by field_simp [hD23, hDRn]]
  rw [div_eq_div_iff hDLn hDRn, ← sub_eq_zero]
  rotate_left 1
  change (d12n / D12 * R.d - (s12n / D12) ^ 2 * 0 - s12n / D12 * R.s * (c12n / D12) * R.c / 2) / DL =
    (P.d * (d23n / D23) - P.s ^ 2 * 0 - P.s * (s23n / D23) * P.c * (c23n / D23) / 2) / DR
  rw [hDL_div, hDR_div]
  rw [show (d12n / D12 * R.d - (s12n / D12) ^ 2 * 0 - s12n / D12 * R.s * (c12n / D12) * R.c / 2) / (DLn / D12 ^ 2) =
      (d12n * R.d * D12 - s12n * R.s * c12n * R.c / 2) / DLn by
        first | (field_simp [hD12, hDLn]; done) | (field_simp [hD12, hDLn]; ring)]
  rw [show (P.d * (d23n / D23) - P.s ^ 2 * 0 - P.s * (s23n / D23) * P.c * (c23n / D23) / 2) / (DRn / D23 ^ 2) =
      (P.d * d23n * D23 - P.s * s23n * P.c * c23n / 2) / DRn by
        first | (field_simp [hD23, hDRn]; done) | (field_simp [hD23, hDRn]; ring)]
  rw [div_eq_div_iff hDLn hDRn, ← sub_eq_zero]
  all_goals
    dsimp only [D12, D23, s12n, c12n, d12n, s23n, c23n, d23n, DLn, DRn]
    ring_nf
    repeat rw [hc1_3]
    repeat rw [hd1_3]
    repeat rw [hc2_4]
    repeat rw [hc2_3]
    repeat rw [hd2_4]
    repeat rw [hd2_3]
    repeat rw [hc3_3]
    repeat rw [hd3_3]
    repeat rw [hc1]
    repeat rw [hd1]
    repeat rw [hc2]
    repeat rw [hd2]
    repeat rw [hc3]
    repeat rw [hd3]
    ring

noncomputable def jnsmul : ℕ → JPoint → JPoint
  | 0, _ => jzero
  | n + 1, P => jadd (jnsmul n P) P

lemma jnsmul_zero (P : JPoint) : jnsmul 0 P = jzero := rfl

lemma jnsmul_one (P : JPoint) : jnsmul 1 P = P := by
  simp [jnsmul, zero_jadd]

lemma jnsmul_succ (n : ℕ) (P : JPoint) : jnsmul (n + 1) P = jadd (jnsmul n P) P := rfl

lemma jnsmul_add (m n : ℕ) (P : JPoint) : jnsmul (m + n) P = jadd (jnsmul m P) (jnsmul n P) := by
  induction n with
  | zero => simp [jnsmul_zero, jadd_zero]
  | succ n ih => rw [← Nat.add_assoc, jnsmul_succ, ih, jnsmul_succ, jadd_assoc]

lemma jnsmul_mul (m n : ℕ) (P : JPoint) : jnsmul (m * n) P = jnsmul m (jnsmul n P) := by
  induction m with
  | zero => simp [jnsmul_zero]
  | succ m ih => rw [Nat.succ_mul, jnsmul_add, ih, jnsmul_succ]

lemma jnsmul_jadd (n : ℕ) (P Q : JPoint) : jnsmul n (jadd P Q) = jadd (jnsmul n P) (jnsmul n Q) := by
  induction n with
  | zero => simp [jnsmul_zero, jadd_zero]
  | succ n ih =>
    rw [jnsmul_succ, ih, jnsmul_succ, jnsmul_succ]
    simp only [jadd_assoc]
    congr 1
    rw [← jadd_assoc (jnsmul n Q), jadd_comm (jnsmul n Q) P, jadd_assoc]

lemma jnsmul_jneg (n : ℕ) (P : JPoint) : jnsmul n (jneg P) = jneg (jnsmul n P) := by
  induction n with
  | zero =>
    apply JPoint.ext <;> simp [jnsmul_zero, jneg, jzero]
  | succ n ih =>
    rw [jnsmul_succ, ih, jnsmul_succ]
    (apply JPoint.ext <;> simp [jadd, jneg]); ring

lemma jnsmul_constructible (n : ℕ) {P : JPoint} (hP : P.Constructible) :
    (jnsmul n P).Constructible := by
  induction n with
  | zero => exact ⟨constructible_zero, constructible_one, constructible_one⟩
  | succ n ih => exact jadd_constructible ih hP

lemma jadd_d_pos {P Q : JPoint} (hP : 0 < P.d) (hQ : 0 < Q.d) : 0 < (jadd P Q).d := by
  simp only [jadd]
  apply div_pos _ (P.den_pos Q)
  have h1 : P.s * P.c ≤ 1 / 2 := by nlinarith [sq_nonneg (P.s - P.c), P.hc]
  have h2 : -1 / 2 ≤ P.s * P.c := by nlinarith [sq_nonneg (P.s + P.c), P.hc]
  have h3 : Q.s * Q.c ≤ 1 / 2 := by nlinarith [sq_nonneg (Q.s - Q.c), Q.hc]
  have h4 : -1 / 2 ≤ Q.s * Q.c := by nlinarith [sq_nonneg (Q.s + Q.c), Q.hc]
  have hsc : (P.s * P.c) * (Q.s * Q.c) ≤ 1 / 4 := by nlinarith
  have hd : 1 / 2 ≤ P.d * Q.d := by
    have hp := P.d_sq_ge_half
    have hq := Q.d_sq_ge_half
    nlinarith [sq_nonneg (P.d - Q.d)]
  linarith

lemma jadd_c_lt {P Q : JPoint} (hPs : 0 ≤ P.s) (hPc : 0 < P.c) (hPd : 0 < P.d)
    (hQs : 0 < Q.s) (_hQc : 0 < Q.c) (hQc1 : Q.c < 1) (hQd : 0 < Q.d) :
    (jadd P Q).c < P.c := by
  simp only [jadd]
  rw [div_lt_iff₀ (P.den_pos Q)]
  have h1 : P.s ^ 2 ≤ 1 := P.s_sq_le_one
  have h2 : Q.s ^ 2 = 1 - Q.c ^ 2 := by linarith [Q.hc]
  have h3 : 1 - Q.c - Q.s ^ 2 / 2 = (1 - Q.c) ^ 2 / 2 := by linarith
  have h4 : 0 < (1 - Q.c) ^ 2 / 2 := by positivity
  have h5 : P.s ^ 2 * Q.s ^ 2 / 2 ≤ Q.s ^ 2 / 2 := by nlinarith [sq_nonneg Q.s]
  have h6 : 0 < P.c * (1 - Q.c - P.s ^ 2 * Q.s ^ 2 / 2) := by nlinarith
  have h7 : 0 ≤ P.s * Q.s * P.d * Q.d := by positivity
  linarith

lemma jadd_s_pos {P Q : JPoint} (hPs : 0 ≤ P.s) (hPc : 0 < P.c) (hPd : 0 < P.d)
    (hQs : 0 < Q.s) (hQc : 0 < Q.c) (hQd : 0 < Q.d) :
    0 < (jadd P Q).s := by
  simp only [jadd]
  apply div_pos _ (P.den_pos Q)
  positivity

/-! ## Explicit 3-division and 5-division points on the lemniscate -/

noncomputable def u3 : ℝ := 1 + Real.sqrt 3
noncomputable def c3 : ℝ := (u3 - Real.sqrt (2 * Real.sqrt 3)) / 2
noncomputable def s3 : ℝ := Real.sqrt (1 - c3 ^ 2)
noncomputable def d3 : ℝ := Real.sqrt ((1 + c3 ^ 2) / 2)

lemma r3_bounds : (1732 : ℝ) / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  constructor
  · apply my_lt_sqrt (by norm_num)
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma u3_sq : u3 ^ 2 - 2 * u3 - 2 = 0 := by
  dsimp [u3]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma c3_bounds : (434 : ℝ) / 1000 < c3 ∧ c3 < 437 / 1000 := by
  have hr3 := r3_bounds
  have hu3 : 2732 / 1000 < u3 ∧ u3 < 2733 / 1000 := by
    dsimp [u3]
    constructor <;> linarith
  have hrad_lo : (1861 : ℝ) / 1000 < Real.sqrt (2 * Real.sqrt 3) := by
    apply my_lt_sqrt (by norm_num)
    linarith
  have hrad_hi : Real.sqrt (2 * Real.sqrt 3) < 1862 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  dsimp [c3]
  constructor <;> linarith

lemma c3_sq_lt_one : c3 ^ 2 < 1 := by
  have hc := c3_bounds
  nlinarith

lemma s3_bounds : (899 : ℝ) / 1000 < s3 ∧ s3 < 902 / 1000 := by
  have hc := c3_bounds
  dsimp [s3]
  constructor
  · apply my_lt_sqrt (by norm_num)
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

lemma d3_bounds : (770 : ℝ) / 1000 < d3 ∧ d3 < 773 / 1000 := by
  have hc := c3_bounds
  dsimp [d3]
  constructor
  · apply my_lt_sqrt (by norm_num)
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

noncomputable def P3 : JPoint where
  s := s3
  c := c3
  d := d3
  hc := by
    dsimp [s3]
    have h : 0 ≤ 1 - c3 ^ 2 := le_of_lt (sub_pos.mpr c3_sq_lt_one)
    rw [Real.sq_sqrt h]
    ring
  hd := by
    dsimp [s3, d3]
    have h1 : 0 ≤ 1 - c3 ^ 2 := le_of_lt (sub_pos.mpr c3_sq_lt_one)
    have h2 : 0 ≤ (1 + c3 ^ 2) / 2 := by positivity
    rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring

lemma c3_poly : c3 ^ 4 - 2 * c3 ^ 3 - 2 * c3 + 1 = 0 := by
  have h1 : (Real.sqrt (2 * Real.sqrt 3)) ^ 2 = 2 * Real.sqrt 3 :=
    Real.sq_sqrt (by positivity)
  have h2 : u3 ^ 2 - 4 = 2 * Real.sqrt 3 := by
    dsimp [u3]
    have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hc : (2 * c3 - u3) ^ 2 = u3 ^ 2 - 4 := by
    dsimp [c3]
    linear_combination h1 - h2
  have hquad : c3 ^ 2 - u3 * c3 + 1 = 0 := by linarith
  have hu : u3 ^ 2 - 2 * u3 - 2 = 0 := u3_sq
  calc
    c3 ^ 4 - 2 * c3 ^ 3 - 2 * c3 + 1
      = (c3 ^ 2 - u3 * c3 + 1) * (c3 ^ 2 + (u3 - 2) * c3 + 1) +
        (u3 ^ 2 - 2 * u3 - 2) * c3 ^ 2 := by ring
    _ = 0 := by rw [hquad, hu]; ring

lemma three_jnsmul_P3 : jnsmul 3 P3 = jhalf := by
  have hden := P3.den_ne_zero P3
  have hs3 : P3.s ^ 2 = 1 - c3 ^ 2 := by
    have hhc := P3.hc
    change s3 ^ 2 + c3 ^ 2 = 1 at hhc
    change s3 ^ 2 = 1 - c3 ^ 2
    linarith
  have hd3 : P3.d ^ 2 = (1 + c3 ^ 2) / 2 := by
    have hhd := P3.hd
    change s3 ^ 2 / 2 + d3 ^ 2 = 1 at hhd
    have hs3' : s3 ^ 2 = 1 - c3 ^ 2 := hs3
    change d3 ^ 2 = (1 + c3 ^ 2) / 2
    linarith
  have hc_eq : (jadd P3 P3).c = -P3.c := by
    dsimp [jadd, P3]
    rw [← sub_eq_zero]
    have hd_ne : 1 - s3 ^ 2 * s3 ^ 2 / 2 ≠ 0 := by
      have := P3.den_ne_zero P3
      simpa [P3] using this
    set D : ℝ := 1 - s3 ^ 2 * s3 ^ 2 / 2
    have hD : D ≠ 0 := hd_ne
    have hrew : (c3 * c3 - s3 * s3 * d3 * d3) / D - -c3 =
        ((c3 ^ 2 - s3 ^ 2 * d3 ^ 2) + c3 * D) / D := by
      field_simp [hD]
      ring
    rw [hrew]
    dsimp only [D]
    calc
      ((c3 ^ 2 - s3 ^ 2 * d3 ^ 2) + c3 * (1 - s3 ^ 2 * s3 ^ 2 / 2)) /
          (1 - s3 ^ 2 * s3 ^ 2 / 2)
        = ((-c3 / 2 - 1 / 2) * (c3 ^ 4 - 2 * c3 ^ 3 - 2 * c3 + 1)) /
          (1 - s3 ^ 2 * s3 ^ 2 / 2) := by
          have hs3' : s3 ^ 2 = 1 - c3 ^ 2 := hs3
          have hd3' : d3 ^ 2 = (1 + c3 ^ 2) / 2 := hd3
          rw [show s3 ^ 2 * s3 ^ 2 = (s3 ^ 2) ^ 2 by ring, hs3', hd3']
          ring
      _ = 0 := by rw [c3_poly]; ring
  have hs_nonneg : 0 ≤ (jadd P3 P3).s := by
    have hb : (899 : ℝ) / 1000 < P3.s ∧ P3.s < 902 / 1000 := s3_bounds
    have hcb : (434 : ℝ) / 1000 < P3.c ∧ P3.c < 437 / 1000 := c3_bounds
    have hdb : (770 : ℝ) / 1000 < P3.d ∧ P3.d < 773 / 1000 := d3_bounds
    exact le_of_lt (jadd_s_pos (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith))
  have hd_pos : 0 < (jadd P3 P3).d := by
    have hdb : (770 : ℝ) / 1000 < P3.d ∧ P3.d < 773 / 1000 := d3_bounds
    exact jadd_d_pos (by linarith) (by linarith)
  have hs_eq : (jadd P3 P3).s = P3.s := by
    have hsq : (jadd P3 P3).s ^ 2 = P3.s ^ 2 := by
      have h1 := (jadd P3 P3).hc
      have h2 := P3.hc
      rw [hc_eq] at h1
      linarith
    have hs3_nonneg : 0 ≤ P3.s := by
      have hb : (899 : ℝ) / 1000 < P3.s ∧ P3.s < 902 / 1000 := s3_bounds
      linarith
    nlinarith [sq_nonneg ((jadd P3 P3).s - P3.s)]
  have hd_eq : (jadd P3 P3).d = P3.d := by
    have hsq : (jadd P3 P3).d ^ 2 = P3.d ^ 2 := by
      have h1 := (jadd P3 P3).hd
      have h2 := P3.hd
      rw [hs_eq] at h1
      linarith
    have hd3_pos : 0 < P3.d := by
      have hdb : (770 : ℝ) / 1000 < P3.d ∧ P3.d < 773 / 1000 := d3_bounds
      linarith
    nlinarith [sq_nonneg ((jadd P3 P3).d - P3.d)]
  have h2 : jadd P3 P3 = jadd jhalf (jneg P3) := by
    rw [jhalf_jadd]
    apply JPoint.ext <;> simp [jneg, hs_eq, hc_eq, hd_eq]
  calc
    jnsmul 3 P3 = jadd (jadd P3 P3) P3 := by simp [jnsmul, zero_jadd]
    _ = jadd (jadd jhalf (jneg P3)) P3 := by rw [h2]
    _ = jadd jhalf (jadd (jneg P3) P3) := jadd_assoc _ _ _
    _ = jhalf := by rw [jadd_comm (jneg P3), jadd_jneg, jadd_zero]

noncomputable def u5 : ℝ := -1 + Real.sqrt (5 + 2 * Real.sqrt 5)
noncomputable def c5 : ℝ := (u5 - Real.sqrt (u5 ^ 2 - 4)) / 2
noncomputable def s5 : ℝ := Real.sqrt (1 - c5 ^ 2)
noncomputable def d5 : ℝ := Real.sqrt ((1 + c5 ^ 2) / 2)

lemma r5_bounds : (22360 : ℝ) / 10000 < Real.sqrt 5 ∧ Real.sqrt 5 < 22361 / 10000 := by
  constructor
  · apply my_lt_sqrt (by norm_num)
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma u5_bounds : (20776 : ℝ) / 10000 < u5 ∧ u5 < 20777 / 10000 := by
  have hr5 := r5_bounds
  have hrad_lo : (30776 : ℝ) / 10000 < Real.sqrt (5 + 2 * Real.sqrt 5) := by
    apply my_lt_sqrt (by norm_num)
    linarith
  have hrad_hi : Real.sqrt (5 + 2 * Real.sqrt 5) < 30777 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  dsimp [u5]
  constructor <;> linarith

lemma c5_bounds : (7573 : ℝ) / 10000 < c5 ∧ c5 < 7577 / 10000 := by
  have hu5 := u5_bounds
  have hrad_lo : (5624 : ℝ) / 10000 < Real.sqrt (u5 ^ 2 - 4) := by
    apply my_lt_sqrt (by norm_num)
    nlinarith
  have hrad_hi : Real.sqrt (u5 ^ 2 - 4) < 5629 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  dsimp [c5]
  constructor <;> linarith

lemma c5_sq_lt_one : c5 ^ 2 < 1 := by
  have hc := c5_bounds
  nlinarith

lemma s5_bounds : (6526 : ℝ) / 10000 < s5 ∧ s5 < 6531 / 10000 := by
  have hc := c5_bounds
  dsimp [s5]
  constructor
  · apply my_lt_sqrt (by norm_num)
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

lemma d5_bounds : (8869 : ℝ) / 10000 < d5 ∧ d5 < 8872 / 10000 := by
  have hc := c5_bounds
  dsimp [d5]
  constructor
  · apply my_lt_sqrt (by norm_num)
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

noncomputable def P5 : JPoint where
  s := s5
  c := c5
  d := d5
  hc := by
    dsimp [s5]
    have h : 0 ≤ 1 - c5 ^ 2 := le_of_lt (sub_pos.mpr c5_sq_lt_one)
    rw [Real.sq_sqrt h]
    ring
  hd := by
    dsimp [s5, d5]
    have h1 : 0 ≤ 1 - c5 ^ 2 := le_of_lt (sub_pos.mpr c5_sq_lt_one)
    have h2 : 0 ≤ (1 + c5 ^ 2) / 2 := by positivity
    rw [Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring

lemma u5_poly : u5 ^ 4 + 4 * u5 ^ 3 - 4 * u5 ^ 2 - 16 * u5 - 4 = 0 := by
  have h1 : (Real.sqrt (5 + 2 * Real.sqrt 5)) ^ 2 = 5 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by positivity)
  have h2 : (u5 + 1) ^ 2 = 5 + 2 * Real.sqrt 5 := by
    dsimp [u5]
    nlinarith [h1]
  have h3 : ((u5 + 1) ^ 2 - 5) ^ 2 = 20 := by
    have hr5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (((u5 + 1) ^ 2 - 5) + 2 * Real.sqrt 5) * h2 + 4 * hr5
  linarith

lemma c5_poly : c5 ^ 8 + 4 * c5 ^ 7 - 4 * c5 ^ 5 - 6 * c5 ^ 4 - 4 * c5 ^ 3 + 4 * c5 + 1 = 0 := by
  have hu5 := u5_bounds
  have h1 : (Real.sqrt (u5 ^ 2 - 4)) ^ 2 = u5 ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith)
  have hc : (2 * c5 - u5) ^ 2 = u5 ^ 2 - 4 := by
    dsimp [c5]
    linear_combination h1
  have hquad : c5 ^ 2 - u5 * c5 + 1 = 0 := by linarith
  have hu : u5 ^ 4 + 4 * u5 ^ 3 - 4 * u5 ^ 2 - 16 * u5 - 4 = 0 := u5_poly
  calc
    c5 ^ 8 + 4 * c5 ^ 7 - 4 * c5 ^ 5 - 6 * c5 ^ 4 - 4 * c5 ^ 3 + 4 * c5 + 1
      = (c5 ^ 2 - u5 * c5 + 1) * (c5 ^ 6 + (u5 + 4) * c5 ^ 5 + (u5 ^ 2 + 4 * u5 - 1) * c5 ^ 4 +
          (u5 ^ 3 + 4 * u5 ^ 2 - 2 * u5 - 8) * c5 ^ 3 + (u5 ^ 2 + 4 * u5 - 1) * c5 ^ 2 +
          (u5 + 4) * c5 + 1) +
        (u5 ^ 4 + 4 * u5 ^ 3 - 4 * u5 ^ 2 - 16 * u5 - 4) * c5 ^ 4 := by ring
    _ = 0 := by rw [hquad, hu]; ring

lemma five_jnsmul_P5 : jnsmul 5 P5 = jhalf := by
  let P5_2 := jadd P5 P5
  let P5_3 := jadd P5_2 P5
  have hden1 := P5.den_ne_zero P5
  have hden2 := P5_2.den_ne_zero P5
  have hs5 : P5.s ^ 2 = 1 - c5 ^ 2 := by
    have hhc := P5.hc
    change s5 ^ 2 + c5 ^ 2 = 1 at hhc
    change s5 ^ 2 = 1 - c5 ^ 2
    linarith
  have hd5 : P5.d ^ 2 = (1 + c5 ^ 2) / 2 := by
    have hhd := P5.hd
    change s5 ^ 2 / 2 + d5 ^ 2 = 1 at hhd
    have hs5' : s5 ^ 2 = 1 - c5 ^ 2 := hs5
    change d5 ^ 2 = (1 + c5 ^ 2) / 2
    linarith
  have hc_eq : P5_3.c = -P5_2.c := by
    dsimp [P5_3, P5_2, jadd, P5]
    rw [← sub_eq_zero]
    have hd1_ne : 1 - s5 ^ 2 * s5 ^ 2 / 2 ≠ 0 := by simpa [P5] using hden1
    have hd2_ne : 1 - ((s5 * c5 * d5 + s5 * c5 * d5) / (1 - s5 ^ 2 * s5 ^ 2 / 2)) ^ 2 * s5 ^ 2 / 2 ≠ 0 := by
      simpa [P5_2, jadd, P5] using hden2
    set D1 : ℝ := 1 - s5 ^ 2 * s5 ^ 2 / 2
    set D2 : ℝ := 1 - ((s5 * c5 * d5 + s5 * c5 * d5) / D1) ^ 2 * s5 ^ 2 / 2
    have hD1 : D1 ≠ 0 := hd1_ne
    have hD2 : D2 ≠ 0 := hd2_ne
    have hrew :
        ((c5 * c5 - s5 * s5 * d5 * d5) / D1 * c5 -
          (s5 * c5 * d5 + s5 * c5 * d5) / D1 * s5 *
            ((d5 * d5 - s5 ^ 2 * 0 - s5 * s5 * c5 * c5 / 2) / D1) * d5) / D2 -
          -((c5 * c5 - s5 * s5 * d5 * d5) / D1) =
        (((c5 * c5 - s5 * s5 * d5 * d5) * c5 * D1 -
          (s5 * c5 * d5 + s5 * c5 * d5) * s5 *
            (d5 * d5 - s5 ^ 2 * 0 - s5 * s5 * c5 * c5 / 2) * d5) * D1 +
          (c5 * c5 - s5 * s5 * d5 * d5) * (D1 ^ 2 * D2)) / (D1 ^ 3 * D2) := by
      field_simp [hD1, hD2]
      ring
    have hD2_mul :
        D1 ^ 2 * D2 = D1 ^ 2 - (s5 * c5 * d5 + s5 * c5 * d5) ^ 2 * s5 ^ 2 / 2 := by
      dsimp only [D2]
      field_simp [hD1]
    have hnum :
        ((c5 * c5 - s5 * s5 * d5 * d5) * c5 * D1 -
          (s5 * c5 * d5 + s5 * c5 * d5) * s5 *
            (d5 * d5 - s5 ^ 2 * 0 - s5 * s5 * c5 * c5 / 2) * d5) * D1 +
          (c5 * c5 - s5 * s5 * d5 * d5) *
            (D1 ^ 2 - (s5 * c5 * d5 + s5 * c5 * d5) ^ 2 * s5 ^ 2 / 2) = 0 := by
      dsimp only [D1]
      have hs5' : s5 ^ 2 = 1 - c5 ^ 2 := hs5
      have hd5' : d5 ^ 2 = (1 + c5 ^ 2) / 2 := hd5
      calc
        ((c5 * c5 - s5 * s5 * d5 * d5) * c5 * (1 - s5 ^ 2 * s5 ^ 2 / 2) -
          (s5 * c5 * d5 + s5 * c5 * d5) * s5 *
            (d5 * d5 - s5 ^ 2 * 0 - s5 * s5 * c5 * c5 / 2) * d5) * (1 - s5 ^ 2 * s5 ^ 2 / 2) +
          (c5 * c5 - s5 * s5 * d5 * d5) *
            ((1 - s5 ^ 2 * s5 ^ 2 / 2) ^ 2 - (s5 * c5 * d5 + s5 * c5 * d5) ^ 2 * s5 ^ 2 / 2)
          = ((c5 ^ 2 - s5 ^ 2 * d5 ^ 2) * c5 * (1 - (s5 ^ 2) ^ 2 / 2) -
              2 * s5 ^ 2 * c5 * d5 ^ 2 * (d5 ^ 2 - s5 ^ 2 * c5 ^ 2 / 2)) * (1 - (s5 ^ 2) ^ 2 / 2) +
              (c5 ^ 2 - s5 ^ 2 * d5 ^ 2) *
                ((1 - (s5 ^ 2) ^ 2 / 2) ^ 2 - 4 * (s5 ^ 2) ^ 2 * c5 ^ 2 * d5 ^ 2 / 2) := by ring
        _ = ((c5 ^ 2 - (1 - c5 ^ 2) * ((1 + c5 ^ 2) / 2)) * c5 * (1 - (1 - c5 ^ 2) ^ 2 / 2) -
              2 * (1 - c5 ^ 2) * c5 * ((1 + c5 ^ 2) / 2) *
                (((1 + c5 ^ 2) / 2) - (1 - c5 ^ 2) * c5 ^ 2 / 2)) * (1 - (1 - c5 ^ 2) ^ 2 / 2) +
              (c5 ^ 2 - (1 - c5 ^ 2) * ((1 + c5 ^ 2) / 2)) *
                ((1 - (1 - c5 ^ 2) ^ 2 / 2) ^ 2 -
                  4 * (1 - c5 ^ 2) ^ 2 * c5 ^ 2 * ((1 + c5 ^ 2) / 2) / 2) := by
            rw [hs5', hd5']
        _ = (-c5 ^ 5 / 8 + c5 ^ 4 / 8 - c5 ^ 3 / 4 - c5 ^ 2 / 4 + c5 / 8 - 1 / 8) *
              (c5 ^ 8 + 4 * c5 ^ 7 - 4 * c5 ^ 5 - 6 * c5 ^ 4 - 4 * c5 ^ 3 + 4 * c5 + 1) := by ring
        _ = 0 := by rw [c5_poly]; ring
    rw [hrew, hD2_mul, hnum, zero_div]
  have hsb : (6526 : ℝ) / 10000 < P5.s ∧ P5.s < 6531 / 10000 := s5_bounds
  have hcb : (7573 : ℝ) / 10000 < P5.c ∧ P5.c < 7577 / 10000 := c5_bounds
  have hdb : (8869 : ℝ) / 10000 < P5.d ∧ P5.d < 8872 / 10000 := d5_bounds
  have hs2_pos : 0 < P5_2.s := jadd_s_pos (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hd2_pos : 0 < P5_2.d := jadd_d_pos (by linarith) (by linarith)
  have hc2_pos : 0 < P5_2.c := by
    have hss := mul_bounds (by norm_num) (by norm_num) s5_bounds s5_bounds
    have hdd := mul_bounds (by norm_num) (by norm_num) d5_bounds d5_bounds
    have hsd := mul_bounds (by norm_num) (by norm_num) hss hdd
    have hcc := mul_bounds (by norm_num) (by norm_num) c5_bounds c5_bounds
    dsimp [P5_2, jadd, P5]
    apply div_pos _ (by simpa [P5] using P5.den_pos P5)
    rw [show s5 * s5 * d5 * d5 = (s5 * s5) * (d5 * d5) by ring]
    linarith
  have hs3_nonneg : 0 ≤ P5_3.s := le_of_lt (jadd_s_pos (le_of_lt hs2_pos) hc2_pos hd2_pos
    (by linarith) (by linarith) (by linarith))
  have hd3_pos : 0 < P5_3.d := jadd_d_pos hd2_pos (by linarith)
  have hs_eq : P5_3.s = P5_2.s := by
    have hsq : P5_3.s ^ 2 = P5_2.s ^ 2 := by
      have h1 := P5_3.hc
      have h2 := P5_2.hc
      rw [hc_eq] at h1
      linarith
    nlinarith [sq_nonneg (P5_3.s - P5_2.s)]
  have hd_eq : P5_3.d = P5_2.d := by
    have hsq : P5_3.d ^ 2 = P5_2.d ^ 2 := by
      have h1 := P5_3.hd
      have h2 := P5_2.hd
      rw [hs_eq] at h1
      linarith
    nlinarith [sq_nonneg (P5_3.d - P5_2.d)]
  have h3 : P5_3 = jadd jhalf (jneg P5_2) := by
    rw [jhalf_jadd]
    apply JPoint.ext <;> simp [jneg, hs_eq, hc_eq, hd_eq]
  calc
    jnsmul 5 P5 = jnsmul (3 + 2) P5 := rfl
    _ = jadd P5_3 P5_2 := by
      rw [jnsmul_add]
      congr 1
      · simp [jnsmul, zero_jadd, P5_3, P5_2]
      · simp [jnsmul, zero_jadd, P5_2]
    _ = jadd (jadd jhalf (jneg P5_2)) P5_2 := by rw [h3]
    _ = jadd jhalf (jadd (jneg P5_2) P5_2) := jadd_assoc _ _ _
    _ = jhalf := by rw [jadd_comm (jneg P5_2), jadd_jneg, jadd_zero]

lemma constructible_P3 : P3.Constructible := by
  have hu3 : Constructible u3 :=
    constructible_add constructible_one (constructible_sqrt (constructible_ofNat 3))
  have hc3 : Constructible c3 :=
    constructible_div
      (constructible_sub hu3 (constructible_sqrt (constructible_mul constructible_two
        (constructible_sqrt (constructible_ofNat 3)))))
      constructible_two
  have hs3 : Constructible s3 :=
    constructible_sqrt (constructible_sub constructible_one (constructible_sq hc3))
  have hd3 : Constructible d3 :=
    constructible_sqrt (constructible_div (constructible_add constructible_one
      (constructible_sq hc3)) constructible_two)
  exact ⟨hs3, hc3, hd3⟩

lemma constructible_P5 : P5.Constructible := by
  have hu5 : Constructible u5 :=
    constructible_add (constructible_neg constructible_one)
      (constructible_sqrt (constructible_add (constructible_ofNat 5)
        (constructible_mul constructible_two (constructible_sqrt (constructible_ofNat 5)))))
  have hc5 : Constructible c5 :=
    constructible_div
      (constructible_sub hu5 (constructible_sqrt (constructible_sub (constructible_sq hu5)
        (constructible_ofNat 4))))
      constructible_two
  have hs5 : Constructible s5 :=
    constructible_sqrt (constructible_sub constructible_one (constructible_sq hc5))
  have hd5 : Constructible d5 :=
    constructible_sqrt (constructible_div (constructible_add constructible_one
      (constructible_sq hc5)) constructible_two)
  exact ⟨hs5, hc5, hd5⟩

/-! ## The 15-gon generator P1 and its orbit -/

noncomputable def P1 : JPoint := jadd (jnsmul 2 P5) (jneg P3)

lemma constructible_P1 : P1.Constructible :=
  jadd_constructible (jnsmul_constructible 2 constructible_P5) (jneg_constructible constructible_P3)

noncomputable def P (k : ℕ) : JPoint := jnsmul k P1

lemma constructible_P (k : ℕ) : (P k).Constructible :=
  jnsmul_constructible k constructible_P1

lemma P_three : P 3 = P5 := by
  dsimp [P, P1]
  rw [jnsmul_jadd, ← jnsmul_mul, jnsmul_jneg]
  change jadd (jnsmul (5 + 1) P5) (jneg (jnsmul 3 P3)) = P5
  rw [jnsmul_add, five_jnsmul_P5, three_jnsmul_P3, jneg_jhalf, jnsmul_one]
  rw [jadd_comm jhalf P5, jadd_assoc, jhalf_jadd_jhalf, jadd_zero]

lemma P_five : P 5 = P3 := by
  dsimp [P, P1]
  rw [jnsmul_jadd, ← jnsmul_mul, jnsmul_jneg]
  have h10 : jnsmul 10 P5 = jzero := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, jnsmul_mul, five_jnsmul_P5]
    simp [jnsmul, zero_jadd, jhalf_jadd_jhalf]
  have h5 : jnsmul 5 P3 = jadd jhalf (jnsmul 2 P3) := by
    rw [show (5 : ℕ) = 3 + 2 by norm_num, jnsmul_add, three_jnsmul_P3]
  rw [h10, zero_jadd, h5]
  have h3 : jadd (jnsmul 2 P3) P3 = jhalf := by
    change jnsmul 3 P3 = jhalf
    exact three_jnsmul_P3
  calc
    jneg (jadd jhalf (jnsmul 2 P3)) = jadd jhalf (jneg (jnsmul 2 P3)) := by
      apply JPoint.ext <;> simp [jhalf_jadd, jneg]
    _ = jadd (jadd (jnsmul 2 P3) P3) (jneg (jnsmul 2 P3)) := by rw [h3]
    _ = jadd P3 (jadd (jnsmul 2 P3) (jneg (jnsmul 2 P3))) := by
      rw [jadd_comm (jnsmul 2 P3) P3, jadd_assoc]
    _ = P3 := by rw [jadd_jneg, jadd_zero]

lemma P_six : P 6 = jnsmul 2 P5 := by
  dsimp [P]
  rw [show (6 : ℕ) = 3 + 3 by norm_num, jnsmul_add]
  change jadd (P 3) (P 3) = jnsmul 2 P5
  rw [P_three]
  simp [jnsmul, zero_jadd]

lemma P_fifteen : P 15 = jhalf := by
  dsimp [P]
  rw [show (15 : ℕ) = 3 * 5 by norm_num, jnsmul_mul]
  change jnsmul 3 (P 5) = jhalf
  rw [P_five, three_jnsmul_P3]

lemma P_symm (k : ℕ) (hk : k ≤ 15) :
    P (15 - k) = ⟨(P k).s, -(P k).c, (P k).d, by simpa using (P k).hc, (P k).hd⟩ := by
  have h15 : P 15 = jadd (P (15 - k)) (P k) := by
    dsimp [P]
    rw [← jnsmul_add, Nat.sub_add_cancel hk]
  rw [P_fifteen] at h15
  calc
    P (15 - k) = jadd (P (15 - k)) (jadd (P k) (jneg (P k))) := by rw [jadd_jneg, jadd_zero]
    _ = jadd (jadd (P (15 - k)) (P k)) (jneg (P k)) := by rw [jadd_assoc]
    _ = jadd jhalf (jneg (P k)) := by rw [← h15]
    _ = ⟨(P k).s, -(P k).c, (P k).d, by simpa using (P k).hc, (P k).hd⟩ := by
      rw [jhalf_jadd]; apply JPoint.ext <;> simp [jneg]

/-! ## Bounds and strict monotonicity on P 0 .. P 7 -/


lemma P5_2_bounds :
    (9635 : ℝ) / 10000 < (P 6).s ∧ (P 6).s < 9662 / 10000 ∧
    (2610 : ℝ) / 10000 < (P 6).c ∧ (P 6).c < 2640 / 10000 ∧
    (7295 : ℝ) / 10000 < (P 6).d ∧ (P 6).d < 7325 / 10000 := by
  rw [P_six]
  have hs := s5_bounds
  have hc := c5_bounds
  have hd := d5_bounds
  have hden := P5.den_pos P5
  have hs2 := mul_bounds (by norm_num) (by norm_num) hs hs
  have hs4 := mul_bounds (by norm_num) (by norm_num) hs2 hs2
  have hden_b : (9090 : ℝ) / 10000 < 1 - P5.s ^ 2 * P5.s ^ 2 / 2 ∧
      1 - P5.s ^ 2 * P5.s ^ 2 / 2 < 9094 / 10000 := by
    dsimp [P5]; rw [show s5 ^ 2 * s5 ^ 2 = (s5 * s5) * (s5 * s5) by ring]; constructor <;> linarith
  have hscd := mul_bounds (by norm_num) (by norm_num) (mul_bounds (by norm_num) (by norm_num) hs hc) hd
  have hnum_s : (9635 : ℝ) / 10000 * (9094 / 10000) < P5.s * P5.c * P5.d + P5.s * P5.c * P5.d ∧
      P5.s * P5.c * P5.d + P5.s * P5.c * P5.d < 9662 / 10000 * (9090 / 10000) := by
    dsimp [P5]; constructor <;> linarith
  have hcc := mul_bounds (by norm_num) (by norm_num) hc hc
  have hdd := mul_bounds (by norm_num) (by norm_num) hd hd
  have hssdd := mul_bounds (by norm_num) (by norm_num) hs2 hdd
  have hnum_c : (2610 : ℝ) / 10000 * (9094 / 10000) < P5.c * P5.c - P5.s * P5.s * P5.d * P5.d ∧
      P5.c * P5.c - P5.s * P5.s * P5.d * P5.d < 2640 / 10000 * (9090 / 10000) := by
    dsimp [P5]; rw [show s5 * s5 * d5 * d5 = (s5 * s5) * (d5 * d5) by ring]; constructor <;> linarith
  have hsscc := mul_bounds (by norm_num) (by norm_num) hs2 hcc
  have hnum_d : (7295 : ℝ) / 10000 * (9094 / 10000) < P5.d * P5.d - P5.s ^ 2 * 0 - P5.s * P5.s * P5.c * P5.c / 2 ∧
      P5.d * P5.d - P5.s ^ 2 * 0 - P5.s * P5.s * P5.c * P5.c / 2 < 7325 / 10000 * (9090 / 10000) := by
    dsimp [P5]; rw [show s5 * s5 * c5 * c5 = (s5 * s5) * (c5 * c5) by ring]; constructor <;> linarith
  rw [show jnsmul 2 P5 = jadd P5 P5 by simp [jnsmul, zero_jadd]]
  dsimp [jadd]
  have bs := div_bounds (by norm_num) (by norm_num) hnum_s hden_b
  have bc := div_bounds (by norm_num) (by norm_num) hnum_c hden_b
  have bd := div_bounds (by norm_num) (by norm_num) hnum_d hden_b
  norm_num at bs bc bd
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [show P5.d * P5.d - P5.s ^ 2 * 0 - P5.s * P5.s * P5.c * P5.c / 2 =
      P5.d * P5.d - P5.s * P5.s * P5.c * P5.c / 2 by ring]; linarith
  · rw [show P5.d * P5.d - P5.s ^ 2 * 0 - P5.s * P5.s * P5.c * P5.c / 2 =
      P5.d * P5.d - P5.s * P5.s * P5.c * P5.c / 2 by ring]; linarith

lemma P1_bounds :
    (2350 : ℝ) / 10000 < P1.s ∧ P1.s < 2520 / 10000 ∧
    (9570 : ℝ) / 10000 < P1.c ∧ P1.c < 9860 / 10000 ∧
    (9750 : ℝ) / 10000 < P1.d ∧ P1.d < 9980 / 10000 := by
  have hp6 := P5_2_bounds
  rw [P_six] at hp6
  let Q := jnsmul 2 P5
  have hQs : (9635 : ℝ) / 10000 < Q.s ∧ Q.s < 9662 / 10000 := ⟨hp6.1, hp6.2.1⟩
  have hQc : (2610 : ℝ) / 10000 < Q.c ∧ Q.c < 2640 / 10000 := ⟨hp6.2.2.1, hp6.2.2.2.1⟩
  have hQd : (7295 : ℝ) / 10000 < Q.d ∧ Q.d < 7325 / 10000 := ⟨hp6.2.2.2.2.1, hp6.2.2.2.2.2⟩
  have hs3 := s3_bounds
  have hc3 := c3_bounds
  have hd3 := d3_bounds
  have hQs2 := mul_bounds (by norm_num) (by norm_num) hQs hQs
  have hs32 := mul_bounds (by norm_num) (by norm_num) hs3 hs3
  have hQss := mul_bounds (by norm_num) (by norm_num) hQs2 hs32
  have hden_b : (6200 : ℝ) / 10000 < 1 - Q.s ^ 2 * (jneg P3).s ^ 2 / 2 ∧
      1 - Q.s ^ 2 * (jneg P3).s ^ 2 / 2 < 6250 / 10000 := by
    simp only [jneg, P3]
    rw [show Q.s ^ 2 * (-s3) ^ 2 = (Q.s * Q.s) * (s3 * s3) by ring]
    constructor <;> linarith
  have hA := mul_bounds (by norm_num) (by norm_num) (mul_bounds (by norm_num) (by norm_num) hQs hc3) hd3
  have hB := mul_bounds (by norm_num) (by norm_num) (mul_bounds (by norm_num) (by norm_num) hs3 hQc) hQd
  have hnum_s : (2350 : ℝ) / 10000 * (6250 / 10000) < Q.s * c3 * d3 + -s3 * Q.c * Q.d ∧
      Q.s * c3 * d3 + -s3 * Q.c * Q.d < 2520 / 10000 * (6200 / 10000) := by
    rw [show -s3 * Q.c * Q.d = -(s3 * Q.c * Q.d) by ring]
    constructor <;> linarith
  have hCc := mul_bounds (by norm_num) (by norm_num) hQc hc3
  have hSs := mul_bounds (by norm_num) (by norm_num) hQs hs3
  have hDd := mul_bounds (by norm_num) (by norm_num) hQd hd3
  have hSD := mul_bounds (by norm_num) (by norm_num) hSs hDd
  have hnum_c : (9570 : ℝ) / 10000 * (6250 / 10000) < Q.c * c3 - Q.s * -s3 * Q.d * d3 ∧
      Q.c * c3 - Q.s * -s3 * Q.d * d3 < 9860 / 10000 * (6200 / 10000) := by
    rw [show Q.s * -s3 * Q.d * d3 = -((Q.s * s3) * (Q.d * d3)) by ring]
    constructor <;> linarith
  have hSC := mul_bounds (by norm_num) (by norm_num) hSs hCc
  have hnum_d : (9750 : ℝ) / 10000 * (6250 / 10000) < Q.d * d3 - Q.s ^ 2 * 0 - Q.s * -s3 * Q.c * c3 / 2 ∧
      Q.d * d3 - Q.s ^ 2 * 0 - Q.s * -s3 * Q.c * c3 / 2 < 9980 / 10000 * (6200 / 10000) := by
    rw [show Q.s * -s3 * Q.c * c3 = -((Q.s * s3) * (Q.c * c3)) by ring]
    constructor <;> linarith
  change 2350 / 10000 < (jadd Q (jneg P3)).s ∧ (jadd Q (jneg P3)).s < 2520 / 10000 ∧
    9570 / 10000 < (jadd Q (jneg P3)).c ∧ (jadd Q (jneg P3)).c < 9860 / 10000 ∧
    9750 / 10000 < (jadd Q (jneg P3)).d ∧ (jadd Q (jneg P3)).d < 9980 / 10000
  simp only [jadd, jneg, P3] at hden_b ⊢
  have bs := div_bounds (by norm_num) (by norm_num) hnum_s hden_b
  have bc := div_bounds (by norm_num) (by norm_num) hnum_c hden_b
  have bd := div_bounds (by norm_num) (by norm_num) hnum_d hden_b
  norm_num at bs bc bd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (Q.s * c3 * d3 + -s3 * Q.c * Q.d) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.s * c3 * d3 + -(s3 * Q.c * Q.d)) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith
  · rw [show (Q.s * c3 * d3 + -s3 * Q.c * Q.d) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.s * c3 * d3 + -(s3 * Q.c * Q.d)) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith
  · rw [show (Q.c * c3 - Q.s * -s3 * Q.d * d3) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.c * c3 + Q.s * s3 * Q.d * d3) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith
  · rw [show (Q.c * c3 - Q.s * -s3 * Q.d * d3) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.c * c3 + Q.s * s3 * Q.d * d3) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith
  · rw [show (Q.d * d3 - Q.s ^ 2 * 0 - Q.s * -s3 * Q.c * c3 / 2) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.d * d3 - -(Q.s * s3 * Q.c * c3) / 2) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith
  · rw [show (Q.d * d3 - Q.s ^ 2 * 0 - Q.s * -s3 * Q.c * c3 / 2) / (1 - Q.s ^ 2 * (-s3) ^ 2 / 2) =
      (Q.d * d3 - -(Q.s * s3 * Q.c * c3) / 2) / (1 - Q.s ^ 2 * s3 ^ 2 / 2) by ring]; linarith

lemma P7_c_pos : 0 < (P 7).c := by
  have hp6 := P5_2_bounds
  have hp1 := P1_bounds
  have hP7 : P 7 = jadd (P 6) P1 := rfl
  rw [hP7]
  simp only [jadd]
  apply div_pos _ ((P 6).den_pos P1)
  have hcc := mul_bounds (by norm_num) (by norm_num) ⟨hp6.2.2.1, hp6.2.2.2.1⟩ ⟨hp1.2.2.1, hp1.2.2.2.1⟩
  have hss := mul_bounds (by norm_num) (by norm_num) ⟨hp6.1, hp6.2.1⟩ ⟨hp1.1, hp1.2.1⟩
  have hdd := mul_bounds (by norm_num) (by norm_num) ⟨hp6.2.2.2.2.1, hp6.2.2.2.2.2⟩ ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩
  have hsd := mul_bounds (by norm_num) (by norm_num) hss hdd
  rw [show (P 6).s * P1.s * (P 6).d * P1.d = ((P 6).s * P1.s) * ((P 6).d * P1.d) by ring]
  linarith

lemma P4_c_pos : 0 < (P 4).c := by
  have hp3 : P 3 = P5 := P_three
  have hs5 := s5_bounds
  have hc5 := c5_bounds
  have hd5 := d5_bounds
  have hp1 := P1_bounds
  have hP4 : P 4 = jadd (P 3) P1 := rfl
  rw [hP4, hp3]
  simp only [jadd, P5]
  apply div_pos _ (P5.den_pos P1)
  have hcc := mul_bounds (by norm_num) (by norm_num) hc5 ⟨hp1.2.2.1, hp1.2.2.2.1⟩
  have hss := mul_bounds (by norm_num) (by norm_num) hs5 ⟨hp1.1, hp1.2.1⟩
  have hdd := mul_bounds (by norm_num) (by norm_num) hd5 ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩
  have hsd := mul_bounds (by norm_num) (by norm_num) hss hdd
  rw [show s5 * P1.s * d5 * P1.d = (s5 * P1.s) * (d5 * P1.d) by ring]
  linarith

lemma P2_c_pos : 0 < (P 2).c := by
  have hp1 := P1_bounds
  have hP2 : P 2 = jadd P1 P1 := by simp [P, jnsmul, zero_jadd]
  rw [hP2]
  simp only [jadd]
  apply div_pos _ (P1.den_pos P1)
  have hcc := mul_bounds (by norm_num) (by norm_num) ⟨hp1.2.2.1, hp1.2.2.2.1⟩ ⟨hp1.2.2.1, hp1.2.2.2.1⟩
  have hss := mul_bounds (by norm_num) (by norm_num) ⟨hp1.1, hp1.2.1⟩ ⟨hp1.1, hp1.2.1⟩
  have hdd := mul_bounds (by norm_num) (by norm_num) ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩ ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩
  have hsd := mul_bounds (by norm_num) (by norm_num) hss hdd
  rw [show P1.s * P1.s * P1.d * P1.d = (P1.s * P1.s) * (P1.d * P1.d) by ring]
  linarith

lemma P_pos_le_seven (k : ℕ) (hk : 1 ≤ k) (hk7 : k ≤ 7) :
    0 < (P k).s ∧ 0 < (P k).c ∧ (P k).c < 1 ∧ 0 < (P k).d := by
  have hp1 := P1_bounds
  have hc1_lt : P1.c < 1 := by linarith
  have hs1_pos : 0 < P1.s := by linarith
  have hc1_pos : 0 < P1.c := by linarith
  have hd1_pos : 0 < P1.d := by linarith
  have hc_pos : ∀ j, 1 ≤ j → j ≤ 7 → 0 < (P j).c := by
    intro j hj1 hj7
    interval_cases j
    · simp [P, jnsmul_one]; exact hc1_pos
    · exact P2_c_pos
    · rw [P_three]; dsimp [P5]; linarith [c5_bounds]
    · exact P4_c_pos
    · rw [P_five]; dsimp [P3]; linarith [c3_bounds]
    · linarith [P5_2_bounds.2.2.1]
    · exact P7_c_pos
  have hd_pos : ∀ j, 0 < (P j).d := by
    intro j
    induction j with
    | zero => simp [P, jnsmul_zero, jzero]
    | succ j ih => exact jadd_d_pos ih hd1_pos
  have hs_pos : ∀ j, 1 ≤ j → j ≤ 7 → 0 < (P j).s := by
    intro j hj1 hj7
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [P, jnsmul_one]; exact hs1_pos
      · have hj7' : j ≤ 7 := by omega
        exact jadd_s_pos (le_of_lt (ih hjpos hj7')) (hc_pos j hjpos hj7') (hd_pos j)
          hs1_pos hc1_pos hd1_pos
  have hc_lt_one : ∀ j, 1 ≤ j → j ≤ 7 → (P j).c < 1 := by
    intro j hj1 hj7
    have hsj := hs_pos j hj1 hj7
    have hcj := hc_pos j hj1 hj7
    have hsq := (P j).hc
    nlinarith
  exact ⟨hs_pos k hk hk7, hc_pos k hk hk7, hc_lt_one k hk hk7, hd_pos k⟩

lemma P_c_strictAnti {a b : ℕ} (ha : a < b) (hb : b ≤ 7) : (P b).c < (P a).c := by
  have hstep : ∀ k, k < 7 → (P (k + 1)).c < (P k).c := by
    intro k hk
    have hp1 := P1_bounds
    have hP0_s : 0 ≤ (P k).s := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [P, jnsmul_zero, jzero]
      · exact le_of_lt (P_pos_le_seven k hkpos (le_of_lt hk)).1
    have hP0_c : 0 < (P k).c := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [P, jnsmul_zero, jzero]
      · exact (P_pos_le_seven k hkpos (le_of_lt hk)).2.1
    have hP0_d : 0 < (P k).d := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [P, jnsmul_zero, jzero]
      · exact (P_pos_le_seven k hkpos (le_of_lt hk)).2.2.2
    exact jadd_c_lt hP0_s hP0_c hP0_d (by linarith) (by linarith) (by linarith) (by linarith)
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | hab
    · exact hstep a (by omega)
    · exact lt_trans (hstep b (by omega)) (ih hab (by omega))

lemma P_s_strictMono {a b : ℕ} (ha : a < b) (hb : b ≤ 7) : (P a).s < (P b).s := by
  have hc := P_c_strictAnti ha hb
  have hsa : 0 ≤ (P a).s := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp [P, jnsmul_zero, jzero]
    · exact le_of_lt (P_pos_le_seven a h (by omega)).1
  have hsb : 0 ≤ (P b).s := le_of_lt (P_pos_le_seven b (by omega) hb).1
  have hca : 0 ≤ (P a).c := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp [P, jnsmul_zero, jzero]
    · exact le_of_lt (P_pos_le_seven a h (by omega)).2.1
  have hcb : 0 ≤ (P b).c := le_of_lt (P_pos_le_seven b (by omega) hb).2.1
  have ha_sq := (P a).hc
  have hb_sq := (P b).hc
  nlinarith

lemma P_cross_pos {a b : ℕ} (ha : a < b) (hb : b ≤ 14) :
    0 < (P b).s * (P a).c - (P a).s * (P b).c := by
  by_cases hb7 : b ≤ 7
  · have hs := P_s_strictMono ha hb7
    have hc := P_c_strictAnti ha hb7
    have hca : 0 < (P a).c := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp [P, jnsmul_zero, jzero]
      · exact (P_pos_le_seven a h (by omega)).2.1
    have hsb : 0 < (P b).s := (P_pos_le_seven b (by omega) hb7).1
    have hsa : 0 ≤ (P a).s := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp [P, jnsmul_zero, jzero]
      · exact le_of_lt (P_pos_le_seven a h (by omega)).1
    have hcb : 0 < (P b).c := (P_pos_le_seven b (by omega) hb7).2.1
    nlinarith
  · have hb8 : 8 ≤ b := by omega
    have hsymm_b := P_symm (15 - b) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hsymm_b
    rw [hsymm_b]
    simp only
    by_cases ha7 : a ≤ 7
    · have hca : 0 < (P a).c := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp [P, jnsmul_zero, jzero]
        · exact (P_pos_le_seven a h ha7).2.1
      have hsa : 0 ≤ (P a).s := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp [P, jnsmul_zero, jzero]
        · exact le_of_lt (P_pos_le_seven a h ha7).1
      have hb' : 1 ≤ 15 - b ∧ 15 - b ≤ 7 := by omega
      have hsb' := (P_pos_le_seven (15 - b) hb'.1 hb'.2).1
      have hcb' := (P_pos_le_seven (15 - b) hb'.1 hb'.2).2.1
      nlinarith
    · have ha8 : 8 ≤ a := by omega
      have hsymm_a := P_symm (15 - a) (by omega)
      rw [Nat.sub_sub_self (by omega)] at hsymm_a
      rw [hsymm_a]
      simp only
      have hlt' : 15 - b < 15 - a := by omega
      have hle' : 15 - a ≤ 7 := by omega
      have hs := P_s_strictMono hlt' hle'
      have hc := P_c_strictAnti hlt' hle'
      have hcb' : 0 < (P (15 - b)).c := (P_pos_le_seven (15 - b) (by omega) (by omega)).2.1
      have hsa' : 0 < (P (15 - a)).s := (P_pos_le_seven (15 - a) (by omega) hle').1
      have hsb' : 0 < (P (15 - b)).s := (P_pos_le_seven (15 - b) (by omega) (by omega)).1
      have hca' : 0 < (P (15 - a)).c := (P_pos_le_seven (15 - a) (by omega) hle').2.1
      nlinarith

lemma P_step_cross_pos (i : Fin 15) :
    0 < (jadd (P i.val) P1).s * (P i.val).c - (P i.val).s * (jadd (P i.val) P1).c := by
  have hnext : jadd (P i.val) P1 = P (i.val + 1) := rfl
  rw [hnext]
  by_cases hi : i.val < 14
  · exact P_cross_pos (Nat.lt_succ_self i.val) (by omega)
  · have hi14 : i.val = 14 := by omega
    rw [hi14, show (14 + 1 : ℕ) = 15 by rfl, P_fifteen]
    have h14 := P_symm 1 (by omega)
    rw [show (15 - 1 : ℕ) = 14 by rfl] at h14
    rw [h14]
    simp only [jhalf, P, jnsmul_one]
    have hp1 := P1_bounds
    linarith

lemma P_step_dot_pos (i : Fin 15) :
    0 < (P i.val).c * (jadd (P i.val) P1).c + (P i.val).s * (jadd (P i.val) P1).s := by
  have hnext : jadd (P i.val) P1 = P (i.val + 1) := rfl
  rw [hnext]
  by_cases hi7 : i.val ≤ 6
  · have hc0 : 0 < (P i.val).c := by
      rcases Nat.eq_zero_or_pos i.val with h0 | h
      · rw [h0]; simp [P, jnsmul_zero, jzero]
      · exact (P_pos_le_seven i.val h (by omega)).2.1
    have hc1 := (P_pos_le_seven (i.val + 1) (by omega) (by omega)).2.1
    have hs0 : 0 ≤ (P i.val).s := by
      rcases Nat.eq_zero_or_pos i.val with h0 | h
      · rw [h0]; simp [P, jnsmul_zero, jzero]
      · exact le_of_lt (P_pos_le_seven i.val h (by omega)).1
    have hs1 := (P_pos_le_seven (i.val + 1) (by omega) (by omega)).1
    nlinarith
  · by_cases hi7' : i.val = 7
    · rw [hi7']
      have h8 := P_symm 7 (by omega)
      rw [show (15 - 7 : ℕ) = 8 by rfl] at h8
      rw [h8]
      simp only
      have hp6 := P5_2_bounds
      have hp1 := P1_bounds
      have hP7 : P 7 = jadd (P 6) P1 := rfl
      have hP7s : (85 : ℝ) / 100 < (P 7).s := by
        rw [hP7]
        simp only [jadd]
        rw [lt_div_iff₀ ((P 6).den_pos P1)]
        have hss := mul_bounds (by norm_num) (by norm_num) ⟨hp6.1, hp6.2.1⟩ ⟨hp1.1, hp1.2.1⟩
        have hss2 := mul_bounds (by norm_num) (by norm_num) hss hss
        have hden : 1 - (P 6).s ^ 2 * P1.s ^ 2 / 2 < 98 / 100 := by
          rw [show (P 6).s ^ 2 * P1.s ^ 2 = ((P 6).s * P1.s) * ((P 6).s * P1.s) by ring]
          linarith
        have hsc := mul_bounds (by norm_num) (by norm_num) ⟨hp6.1, hp6.2.1⟩ ⟨hp1.2.2.1, hp1.2.2.2.1⟩
        have hscd := mul_bounds (by norm_num) (by norm_num) hsc ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩
        have h3 := mul_bounds (by norm_num) (by norm_num)
          (mul_bounds (by norm_num) (by norm_num) ⟨hp1.1, hp1.2.1⟩ ⟨hp6.2.2.1, hp6.2.2.2.1⟩)
          ⟨hp6.2.2.2.2.1, hp6.2.2.2.2.2⟩
        linarith
      have hP7_sq := (P 7).hc
      nlinarith
    · have hi8 : 8 ≤ i.val := by omega
      have ha := P_symm (15 - i.val) (by omega)
      rw [Nat.sub_sub_self (by omega)] at ha
      have hb := P_symm (15 - (i.val + 1)) (by omega)
      rw [Nat.sub_sub_self (by omega)] at hb
      rw [ha, hb]
      simp only
      have h15a : 1 ≤ 15 - i.val ∧ 15 - i.val ≤ 7 := by omega
      have hsa := (P_pos_le_seven (15 - i.val) h15a.1 h15a.2).1
      have hca := (P_pos_le_seven (15 - i.val) h15a.1 h15a.2).2.1
      rcases Nat.eq_or_lt_of_le (by omega : i.val ≤ 14) with hi14 | hi13
      · rw [hi14] at hca ⊢
        have hP0 : P (15 - (14 + 1)) = jzero := rfl
        rw [hP0]
        dsimp [jzero]
        linarith
      · have h15b : 1 ≤ 15 - (i.val + 1) ∧ 15 - (i.val + 1) ≤ 7 := by omega
        have hsb := (P_pos_le_seven (15 - (i.val + 1)) h15b.1 h15b.2).1
        have hcb := (P_pos_le_seven (15 - (i.val + 1)) h15b.1 h15b.2).2.1
        nlinarith

/-! ## Geometry of the bicentric 15-gon -/

noncomputable def pt (Q : JPoint) : Plane :=
  !₂[Q.c ^ 2 - Q.s ^ 2, 2 * Q.s * Q.c]

noncomputable def p15 (i : Fin 15) : Plane := pt (P i.val)

noncomputable def dCen : ℝ := (P1.d - 1) / (P1.d + 1)
noncomputable def c15 : Plane := !₂[dCen, 0]
noncomputable def r15 : ℝ := 2 * P1.c / (P1.d + 1)

lemma pt_jhalf : pt jhalf = pt jzero := by
  ext k
  fin_cases k <;> simp [pt, jhalf, jzero]

lemma p15_succ (i : Fin 15) : p15 (i + 1) = pt (jadd (P i.val) P1) := by
  dsimp [p15]
  by_cases hi : i.val < 14
  · have hmod : (i + 1).val = i.val + 1 := by
      change (i.val + 1) % 15 = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    rfl
  · have hi14 : i.val = 14 := by omega
    have h0 : i + 1 = 0 := by
      ext
      change (i.val + 1) % 15 = 0
      rw [hi14]
    rw [h0, hi14]
    change pt (P 0) = pt (P 15)
    rw [P_fifteen]
    change pt jzero = pt jhalf
    exact pt_jhalf.symm

lemma pt_norm_sq (Q : JPoint) : ‖pt Q‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h := Q.hc
  calc
    (Q.c ^ 2 - Q.s ^ 2) ^ 2 + (2 * Q.s * Q.c) ^ 2 = (Q.s ^ 2 + Q.c ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

lemma p15_norm (i : Fin 15) : ‖p15 i‖ = 1 := by
  have h := pt_norm_sq (P i.val)
  dsimp [p15]
  have hn : 0 ≤ ‖pt (P i.val)‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖pt (P i.val)‖ - 1)]

lemma pt_dist_sq (A B : JPoint) :
    dist (pt A) (pt B) ^ 2 = 4 * (B.s * A.c - A.s * B.c) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have ha := A.hc
  have hb := B.hc
  have hca : A.c ^ 2 = 1 - A.s ^ 2 := by linarith
  have hcb : B.c ^ 2 = 1 - B.s ^ 2 := by linarith
  calc
    (A.c ^ 2 - A.s ^ 2 - (B.c ^ 2 - B.s ^ 2)) ^ 2 + (2 * A.s * A.c - 2 * B.s * B.c) ^ 2
      = ((1 - 2 * A.s ^ 2) - (1 - 2 * B.s ^ 2)) ^ 2 + 4 * (A.s * A.c - B.s * B.c) ^ 2 := by
        rw [hca, hcb]; ring
    _ = 4 * (B.s ^ 2 - A.s ^ 2) ^ 2 + 4 * (A.s ^ 2 * A.c ^ 2 - 2 * A.s * A.c * B.s * B.c +
        B.s ^ 2 * B.c ^ 2) := by ring
    _ = 4 * (B.s ^ 2 - A.s ^ 2) ^ 2 + 4 * (A.s ^ 2 * (1 - A.s ^ 2) - 2 * A.s * A.c * B.s * B.c +
        B.s ^ 2 * (1 - B.s ^ 2)) := by rw [hca, hcb]
    _ = 4 * (B.s ^ 2 * (1 - A.s ^ 2) - 2 * B.s * A.c * A.s * B.c + A.s ^ 2 * (1 - B.s ^ 2)) := by ring
    _ = 4 * (B.s * A.c - A.s * B.c) ^ 2 := by rw [← hca, ← hcb]; ring

lemma p15_injective : Function.Injective p15 := by
  intro i j hij
  by_contra hne
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hdist : dist (p15 i) (p15 j) ^ 2 = 0 := by rw [hij, dist_self]; norm_num
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · have hpos := P_cross_pos hlt (by omega)
    rw [p15, p15, pt_dist_sq] at hdist
    nlinarith
  · have hpos := P_cross_pos hlt (by omega)
    rw [p15, p15, pt_dist_sq] at hdist
    nlinarith

lemma cross_pt_triple (A B C : JPoint) :
    cross (pt B - pt A) (pt C - pt A) =
      4 * (B.s * A.c - A.s * B.c) * (C.s * B.c - B.s * C.c) * (C.s * A.c - A.s * C.c) := by
  simp only [cross, pt, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have ha2 : A.c ^ 2 = 1 - A.s ^ 2 := by linarith [A.hc]
  have hb2 : B.c ^ 2 = 1 - B.s ^ 2 := by linarith [B.hc]
  have hc2 : C.c ^ 2 = 1 - C.s ^ 2 := by linarith [C.hc]
  have ha3 : A.c ^ 3 = A.c * (1 - A.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination A.c * ha2
  have hb3 : B.c ^ 3 = B.c * (1 - B.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination B.c * hb2
  have hc3 : C.c ^ 3 = C.c * (1 - C.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination C.c * hc2
  ring_nf
  simp only [ha2, hb2, hc2]
  ring

lemma p15_cross_nonneg (i j : Fin 15) :
    0 ≤ cross (p15 (i + 1) - p15 i) (p15 j - p15 i) := by
  by_cases hj1 : j = i
  · subst hj1; simp only [cross, sub_self, PiLp.zero_apply, mul_zero, le_refl]
  by_cases hj2 : j = i + 1
  · subst hj2; simp only [cross, PiLp.sub_apply]; ring_nf; linarith
  dsimp [p15]
  rw [cross_pt_triple]
  have hij1 : i.val ≠ j.val := fun h => hj1 (Fin.ext h.symm)
  have hij2 : (i + 1).val ≠ j.val := fun h => hj2 (Fin.ext h.symm)
  by_cases hi14 : i.val < 14
  · have hsucc : (i + 1).val = i.val + 1 := by
      change (i.val + 1) % 15 = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsucc] at hij2 ⊢
    have h1 : 0 < (P (i.val + 1)).s * (P i.val).c - (P i.val).s * (P (i.val + 1)).c :=
      P_cross_pos (Nat.lt_succ_self i.val) (by omega)
    rcases lt_or_gt_of_ne hij1 with hlt | hlt
    · have hj_gt : i.val + 1 < j.val := by omega
      have h2 := P_cross_pos hj_gt (by omega)
      have h3 := P_cross_pos hlt (by omega)
      positivity
    · have h2 := P_cross_pos hlt (by omega)
      have h3 := P_cross_pos (by omega : j.val < i.val + 1) (by omega)
      have h23 : 0 < ((P i.val).s * (P j.val).c - (P j.val).s * (P i.val).c) *
          ((P (i.val + 1)).s * (P j.val).c - (P j.val).s * (P (i.val + 1)).c) := by nlinarith
      nlinarith
  · have hi_eq : i.val = 14 := by omega
    have hsucc : i + 1 = 0 := by ext; change (i.val + 1) % 15 = 0; rw [hi_eq]
    rw [hsucc]
    have hj_pos : 0 < j.val := by
      have : j.val ≠ 0 := fun h => hj2 (by rw [hsucc]; exact Fin.ext h)
      omega
    have hj_lt : j.val < 14 := by
      have : j.val ≠ 14 := fun h => hij1 (by rw [hi_eq, h])
      omega
    rw [hi_eq]
    simp only [Fin.val_zero]
    have h1 : (P 0).s * (P 14).c - (P 14).s * (P 0).c < 0 := by
      have h014 := P_cross_pos (by omega : 0 < 14) (by omega)
      linarith
    have h2 : 0 < (P j.val).s * (P 0).c - (P 0).s * (P j.val).c :=
      P_cross_pos hj_pos (by omega)
    have h3 : (P j.val).s * (P 14).c - (P 14).s * (P j.val).c < 0 := by
      have hj14 := P_cross_pos hj_lt (by omega)
      linarith
    have h13 : 0 < ((P 0).s * (P 14).c - (P 14).s * (P 0).c) *
        ((P j.val).s * (P 14).c - (P 14).s * (P j.val).c) := by nlinarith
    nlinarith

lemma r15_pos : 0 < r15 := by
  have hp1 := P1_bounds
  dsimp [r15]
  exact div_pos (by linarith) (by linarith)

lemma c15_constructible : ∀ k, Constructible (c15 k) := by
  intro k
  fin_cases k
  · simp only [c15]
    exact constructible_div
      (constructible_sub constructible_P1.2.2 constructible_one)
      (constructible_add constructible_P1.2.2 constructible_one)
  · simp only [c15]
    exact constructible_zero

lemma r15_constructible : Constructible r15 := by
  dsimp [r15]
  exact constructible_div
    (constructible_mul constructible_two constructible_P1.2.1)
    (constructible_add constructible_P1.2.2 constructible_one)

lemma p15_constructible : ∀ i k, Constructible (p15 i k) := by
  intro i k
  have hP := constructible_P i.val
  fin_cases k
  · simp only [p15, pt]
    exact constructible_sub (constructible_sq hP.2.1) (constructible_sq hP.1)
  · simp only [p15, pt]
    exact constructible_mul (constructible_mul constructible_two hP.1) hP.2.1

lemma inner_pt_add (A B : JPoint) :
    inner ℝ (pt A + pt B) (pt B - pt A) = 0 := by
  rw [real_inner_comm]
  have hA := pt_norm_sq A
  have hB := pt_norm_sq B
  have h1 : inner ℝ (pt B - pt A) (pt A + pt B) = ‖pt B‖ ^ 2 - ‖pt A‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (pt B) (pt A)]
    ring
  rw [h1, hA, hB]
  ring

lemma norm_pt_add (A B : JPoint) :
    ‖pt A + pt B‖ ^ 2 = 4 * (A.c * B.c + A.s * B.s) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, pt, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have ha2 : A.c ^ 2 = 1 - A.s ^ 2 := by linarith [A.hc]
  have hb2 : B.c ^ 2 = 1 - B.s ^ 2 := by linarith [B.hc]
  have ha4 : A.c ^ 4 = (1 - A.s ^ 2) ^ 2 := by rw [show A.c ^ 4 = (A.c ^ 2) ^ 2 by ring, ha2]
  have hb4 : B.c ^ 4 = (1 - B.s ^ 2) ^ 2 := by rw [show B.c ^ 4 = (B.c ^ 2) ^ 2 by ring, hb2]
  ring_nf
  simp only [ha2, hb2, ha4, hb4]
  ring

lemma tangency_dot_eq (Q : JPoint) :
    let Q' := jadd Q P1
    1 + inner ℝ (pt Q) (pt Q') - inner ℝ (pt Q + pt Q') c15 =
      2 * (Q.c * Q'.c + Q.s * Q'.s) * r15 := by
  intro Q'
  have hden := Q.den_ne_zero P1
  have hcQ2 : Q.c ^ 2 = 1 - Q.s ^ 2 := by linarith [Q.hc]
  have hcQ3 : Q.c ^ 3 = Q.c * (1 - Q.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination Q.c * hcQ2
  have hcQ4 : Q.c ^ 4 = (1 - Q.s ^ 2) ^ 2 := by rw [show Q.c ^ 4 = (Q.c ^ 2) ^ 2 by ring, hcQ2]
  have hdQ2 : Q.d ^ 2 = 1 - Q.s ^ 2 / 2 := by linarith [Q.hd]
  have hdQ3 : Q.d ^ 3 = Q.d * (1 - Q.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination Q.d * hdQ2
  have hdQ4 : Q.d ^ 4 = (1 - Q.s ^ 2 / 2) ^ 2 := by rw [show Q.d ^ 4 = (Q.d ^ 2) ^ 2 by ring, hdQ2]
  have hc12 : P1.c ^ 2 = 1 - P1.s ^ 2 := by linarith [P1.hc]
  have hc13 : P1.c ^ 3 = P1.c * (1 - P1.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination P1.c * hc12
  have hc14 : P1.c ^ 4 = (1 - P1.s ^ 2) ^ 2 := by rw [show P1.c ^ 4 = (P1.c ^ 2) ^ 2 by ring, hc12]
  have hd12 : P1.d ^ 2 = 1 - P1.s ^ 2 / 2 := by linarith [P1.hd]
  have hd13 : P1.d ^ 3 = P1.d * (1 - P1.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination P1.d * hd12
  have hd14 : P1.d ^ 4 = (1 - P1.s ^ 2 / 2) ^ 2 := by rw [show P1.d ^ 4 = (P1.d ^ 2) ^ 2 by ring, hd12]
  have hd1_pos : P1.d + 1 ≠ 0 := by linarith [P1_bounds]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, pt, c15, dCen, r15, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  dsimp [Q', jadd]
  set D : ℝ := 1 - Q.s ^ 2 * P1.s ^ 2 / 2
  have hD : D ≠ 0 := hden
  field_simp [hD, hd1_pos]
  dsimp [D]
  ring_nf
  simp only [hcQ2, hcQ3, hcQ4, hdQ2, hc12, hd12, hd13]
  ring

lemma tangency_cross_eq (Q : JPoint) :
    let Q' := jadd Q P1
    cross (pt Q' - pt Q) (c15 - pt Q) = 2 * (Q'.s * Q.c - Q.s * Q'.c) * r15 := by
  intro Q'
  have hden := Q.den_ne_zero P1
  have hcQ2 : Q.c ^ 2 = 1 - Q.s ^ 2 := by linarith [Q.hc]
  have hcQ3 : Q.c ^ 3 = Q.c * (1 - Q.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination Q.c * hcQ2
  have hcQ4 : Q.c ^ 4 = (1 - Q.s ^ 2) ^ 2 := by rw [show Q.c ^ 4 = (Q.c ^ 2) ^ 2 by ring, hcQ2]
  have hdQ2 : Q.d ^ 2 = 1 - Q.s ^ 2 / 2 := by linarith [Q.hd]
  have hdQ3 : Q.d ^ 3 = Q.d * (1 - Q.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination Q.d * hdQ2
  have hdQ4 : Q.d ^ 4 = (1 - Q.s ^ 2 / 2) ^ 2 := by rw [show Q.d ^ 4 = (Q.d ^ 2) ^ 2 by ring, hdQ2]
  have hc12 : P1.c ^ 2 = 1 - P1.s ^ 2 := by linarith [P1.hc]
  have hc13 : P1.c ^ 3 = P1.c * (1 - P1.s ^ 2) := by rw [pow_succ, pow_two]; linear_combination P1.c * hc12
  have hc14 : P1.c ^ 4 = (1 - P1.s ^ 2) ^ 2 := by rw [show P1.c ^ 4 = (P1.c ^ 2) ^ 2 by ring, hc12]
  have hd12 : P1.d ^ 2 = 1 - P1.s ^ 2 / 2 := by linarith [P1.hd]
  have hd13 : P1.d ^ 3 = P1.d * (1 - P1.s ^ 2 / 2) := by rw [pow_succ, pow_two]; linear_combination P1.d * hd12
  have hd14 : P1.d ^ 4 = (1 - P1.s ^ 2 / 2) ^ 2 := by rw [show P1.d ^ 4 = (P1.d ^ 2) ^ 2 by ring, hd12]
  have hd1_pos : P1.d + 1 ≠ 0 := by linarith [P1_bounds]
  simp only [cross, PiLp.sub_apply, pt, c15, dCen, r15, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp [Q', jadd]
  set D : ℝ := 1 - Q.s ^ 2 * P1.s ^ 2 / 2
  have hD : D ≠ 0 := hden
  field_simp [hD, hd1_pos]
  dsimp [D]
  ring_nf
  simp only [hcQ2, hcQ3, hcQ4, hdQ2, hc12, hd12, hd13]
  ring

lemma p15_infDist (i : Fin 15) :
    Metric.infDist c15 (affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) : Set Plane) = r15 := by
  have hne : (affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) : Set Plane).Nonempty :=
    ⟨p15 i, subset_affineSpan ℝ _ (by simp)⟩
  let Q := P i.val
  let Q' := jadd Q P1
  have hp0 : p15 i = pt Q := rfl
  have hp1 : p15 (i + 1) = pt Q' := p15_succ i
  have hdot_pos : 0 < Q.c * Q'.c + Q.s * Q'.s := P_step_dot_pos i
  have hnorm_n : ‖pt Q + pt Q'‖ = 2 * (Q.c * Q'.c + Q.s * Q'.s) := by
    have hn2 := norm_pt_add Q Q'
    have h0 : 0 ≤ ‖pt Q + pt Q'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖pt Q + pt Q'‖ - 2 * (Q.c * Q'.c + Q.s * Q'.s))]
  have hnorm_pos : 0 < ‖pt Q + pt Q'‖ := by linarith
  have hdiff_ne : pt Q' - pt Q ≠ 0 := by
    intro h
    have heq : pt Q = pt Q' := sub_eq_zero.mp h |>.symm
    have hinj := p15_injective
    have hi_ne : i ≠ i + 1 := by
      intro h0
      have : (i.val + 1) % 15 = i.val := congrArg Fin.val h0 |>.symm
      omega
    exact hi_ne (hinj (by rw [hp0, hp1, heq]))
  let n := pt Q + pt Q'
  have hn_val : ∀ y ∈ affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane),
      inner ℝ n y = 1 + inner ℝ (pt Q) (pt Q') := by
    intro y hy
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hy
    rcases hy with ⟨t, rfl⟩
    rw [hp0, hp1, AffineMap.lineMap_apply_module']
    rw [inner_add_right, inner_smul_right, inner_pt_add, mul_zero, zero_add]
    rw [inner_add_left, real_inner_self_eq_norm_sq, pt_norm_sq, real_inner_comm (pt Q') (pt Q)]
  have h_le : r15 ≤ Metric.infDist c15 (affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) : Set Plane) := by
    rw [Metric.le_infDist hne]
    intro y hy
    have h1 : inner ℝ n (y - c15) = ‖n‖ * r15 := by
      rw [inner_sub_right, hn_val y hy, tangency_dot_eq Q, hnorm_n]
    have hcs := abs_real_inner_le_norm n (y - c15)
    rw [h1, abs_of_pos (mul_pos hnorm_pos r15_pos)] at hcs
    have hd : dist c15 y = ‖y - c15‖ := by rw [dist_comm, dist_eq_norm]
    rw [hd]
    nlinarith
  let y0 := c15 + (r15 / ‖n‖) • n
  have hnorm_n_ne : ‖n‖ ≠ 0 := ne_of_gt hnorm_pos
  have hy0_mem : y0 ∈ affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) := by
    have horth : inner ℝ n (y0 - pt Q) = 0 := by
      dsimp [y0]
      rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hdiv : r15 / ‖n‖ * ‖n‖ ^ 2 = ‖n‖ * r15 := by
        field_simp [hnorm_n_ne]
      have hnorm_n' : ‖n‖ = 2 * (Q.c * Q'.c + Q.s * Q'.s) := hnorm_n
      rw [hdiv, hnorm_n', ← tangency_dot_eq Q]
      rw [inner_add_left (pt Q) (pt Q') (pt Q), real_inner_self_eq_norm_sq, pt_norm_sq,
        real_inner_comm (pt Q') (pt Q)]
      ring
    let v := pt Q' - pt Q
    have hv_orth : inner ℝ n v = 0 := inner_pt_add Q Q'
    have hvn : n 0 * v 1 - n 1 * v 0 ≠ 0 := by
      intro h0
      have hnorm2 : ‖n‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ n v) ^ 2 + (n 0 * v 1 - n 1 * v 0) ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Fin.isValue]
        ring
      rw [hv_orth, h0] at hnorm2
      have hnv_pos : 0 < ‖n‖ ^ 2 * ‖v‖ ^ 2 :=
        mul_pos (sq_pos_of_pos hnorm_pos) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiff_ne))
      linarith
    have hcol : ∃ t : ℝ, y0 - pt Q = t • v := by
      let t := (n 0 * (y0 - pt Q) 1 - n 1 * (y0 - pt Q) 0) / (n 0 * v 1 - n 1 * v 0)
      refine ⟨t, ?_⟩
      have horth' : (y0 0 - (pt Q) 0) * n 0 + (y0 1 - (pt Q) 1) * n 1 = 0 := by
        simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Fin.isValue, PiLp.sub_apply] using horth
      have hv_orth' : v 0 * n 0 + v 1 * n 1 = 0 := by
        simpa only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Fin.isValue] using hv_orth
      ext k
      fin_cases k
      · change y0 0 - (pt Q) 0 = t * v 0
        dsimp [t]
        change y0 0 - (pt Q) 0 =
          (n 0 * (y0 1 - (pt Q) 1) - n 1 * (y0 0 - (pt Q) 0)) / (n 0 * v 1 - n 1 * v 0) * v 0
        field_simp [hvn]
        linear_combination v 1 * horth' - (y0 1 - (pt Q) 1) * hv_orth'
      · change y0 1 - (pt Q) 1 = t * v 1
        dsimp [t]
        change y0 1 - (pt Q) 1 =
          (n 0 * (y0 1 - (pt Q) 1) - n 1 * (y0 0 - (pt Q) 0)) / (n 0 * v 1 - n 1 * v 0) * v 1
        field_simp [hvn]
        linear_combination (y0 0 - (pt Q) 0) * hv_orth' - v 0 * horth'
    rcases hcol with ⟨t, ht⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [hp0, hp1, AffineMap.lineMap_apply_module']
    rw [sub_eq_iff_eq_add.mp ht, add_comm]
  have h_ge : Metric.infDist c15 (affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) : Set Plane) ≤ r15 := by
    calc
      Metric.infDist c15 (affineSpan ℝ ({p15 i, p15 (i + 1)} : Set Plane) : Set Plane)
        ≤ dist c15 y0 := Metric.infDist_le_dist_of_mem hy0_mem
      _ = ‖y0 - c15‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖(r15 / ‖n‖) • n‖ := by simp [y0]
      _ = |r15 / ‖n‖| * ‖n‖ := norm_smul _ _
      _ = r15 := by
        rw [abs_of_pos (div_pos r15_pos hnorm_pos)]
        have hnorm_eq : ‖pt Q + pt Q'‖ = ‖n‖ := rfl
        rw [hnorm_eq]
        field_simp [hnorm_n_ne]
  exact le_antisymm h_ge h_le

lemma cross_sq_le (u v : Plane) : cross u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [cross, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]

lemma ball_sub_hull : Metric.closedBall c15 r15 ⊆ convexHull ℝ (Set.range p15) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hedge : ∀ i : Fin 15, 0 ≤ cross (p15 (i + 1) - p15 i) (x - p15 i) := by
    intro i
    let Q := P i.val
    let Q' := jadd Q P1
    have hp0 : p15 i = pt Q := rfl
    have hp1 : p15 (i + 1) = pt Q' := p15_succ i
    have hsplit : cross (p15 (i + 1) - p15 i) (x - p15 i) =
        cross (p15 (i + 1) - p15 i) (c15 - p15 i) + cross (p15 (i + 1) - p15 i) (x - c15) := by
      simp only [cross, PiLp.sub_apply]
      ring
    have hc_val : cross (p15 (i + 1) - p15 i) (c15 - p15 i) = ‖p15 (i + 1) - p15 i‖ * r15 := by
      rw [hp0, hp1, tangency_cross_eq Q]
      have hdist : ‖pt Q' - pt Q‖ = 2 * (Q'.s * Q.c - Q.s * Q'.c) := by
        have h2 : ‖pt Q' - pt Q‖ ^ 2 = (2 * (Q'.s * Q.c - Q.s * Q'.c)) ^ 2 := by
          rw [← dist_eq_norm, dist_comm, pt_dist_sq]
          ring
        have hpos := P_step_cross_pos i
        have hn : 0 ≤ ‖pt Q' - pt Q‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖pt Q' - pt Q‖ - 2 * (Q'.s * Q.c - Q.s * Q'.c))]
      rw [hdist]
    have hcs : |cross (p15 (i + 1) - p15 i) (x - c15)| ≤ ‖p15 (i + 1) - p15 i‖ * r15 := by
      have hsq_x : ‖x - c15‖ ^ 2 ≤ r15 ^ 2 := by nlinarith [norm_nonneg (x - c15)]
      have hsq : cross (p15 (i + 1) - p15 i) (x - c15) ^ 2 ≤
          (‖p15 (i + 1) - p15 i‖ * r15) ^ 2 := by
        have hcs2 := cross_sq_le (p15 (i + 1) - p15 i) (x - c15)
        nlinarith [sq_nonneg ‖p15 (i + 1) - p15 i‖]
      have hnonneg : 0 ≤ ‖p15 (i + 1) - p15 i‖ * r15 := mul_nonneg (norm_nonneg _) (le_of_lt r15_pos)
      rw [← abs_of_nonneg hnonneg, ← sq_le_sq]
      exact hsq
    rw [hsplit, hc_val]
    linarith [neg_abs_le (cross (p15 (i + 1) - p15 i) (x - c15))]
  let g : ℕ → ℝ := fun k => cross (p15 ⟨k % 15, Nat.mod_lt _ (by norm_num)⟩ - p15 0) (x - p15 0)
  have hg1 : 0 ≤ g 1 := by
    simpa [g] using hedge 0
  have hg14 : g 14 ≤ 0 := by
    have h14 := hedge 14
    have h0 : (14 : Fin 15) + 1 = 0 := by decide
    rw [h0] at h14
    have hshift : cross (p15 0 - p15 14) (x - p15 14) = -g 14 := by
      dsimp [g]
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  have hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 13 ∧ 0 ≤ g i ∧ g (i + 1) ≤ 0 := by
    have hstep : ∀ n, 1 ≤ n → n ≤ 13 → 0 ≤ g n ∨ ∃ i, 1 ≤ i ∧ i < n ∧ 0 ≤ g i ∧ g (i + 1) ≤ 0 := by
      intro n hn1 hn13
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn1'
        · left; exact hg1
        · rcases ih hn1' (by omega) with hgn | ⟨i, hi1, hi2, hgi, hgi1⟩
          · by_cases hgsucc : 0 ≤ g (n + 1)
            · left; exact hgsucc
            · right; exact ⟨n, by omega, Nat.lt_succ_self n, hgn, le_of_not_ge hgsucc⟩
          · right; exact ⟨i, hi1, Nat.lt_succ_of_lt hi2, hgi, hgi1⟩
    rcases hstep 13 (by norm_num) (le_refl 13) with hg13 | ⟨i, hi1, hi2, hgi, hgi1⟩
    · exact ⟨13, by norm_num, le_refl 13, hg13, hg14⟩
    · exact ⟨i, hi1, by omega, hgi, hgi1⟩
  rcases hex with ⟨i, hi1, hi13, hgi, hgi1⟩
  let fi : Fin 15 := ⟨i, by omega⟩
  let fi1 : Fin 15 := ⟨i + 1, by omega⟩
  have hfi1_succ : fi + 1 = fi1 := by
    ext
    change (i + 1) % 15 = i + 1
    exact Nat.mod_eq_of_lt (by omega)
  let a := p15 0
  let b := p15 fi
  let d := p15 fi1
  let Δ := cross (d - b) (a - b)
  have hΔ : 0 < Δ := by
    change 0 < cross (pt (P (i + 1)) - pt (P i)) (pt (P 0) - pt (P i))
    rw [cross_pt_triple]
    have h1 := P_cross_pos (Nat.lt_succ_self i) (by omega)
    have h2 : (P 0).s * (P (i + 1)).c - (P (i + 1)).s * (P 0).c < 0 := by
      have h0 := P_cross_pos (by omega : 0 < i + 1) (by omega)
      linarith
    have h3 : (P 0).s * (P i).c - (P i).s * (P 0).c < 0 := by
      have h0 := P_cross_pos (by omega : 0 < i) (by omega)
      linarith
    have h23 : 0 < ((P 0).s * (P (i + 1)).c - (P (i + 1)).s * (P 0).c) *
        ((P 0).s * (P i).c - (P i).s * (P 0).c) := by nlinarith
    nlinarith
  have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
  have hhedge : 0 ≤ cross (d - b) (x - b) := by
    simpa [d, b, hfi1_succ] using hedge fi
  have hgi' : 0 ≤ cross (b - a) (x - a) := by
    have hidx : (⟨i % 15, Nat.mod_lt i (by norm_num)⟩ : Fin 15) = fi := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    dsimp [g] at hgi
    rw [hidx] at hgi
    exact hgi
  have hgi1' : cross (d - a) (x - a) ≤ 0 := by
    have hidx : (⟨(i + 1) % 15, Nat.mod_lt (i + 1) (by norm_num)⟩ : Fin 15) = fi1 := by
      ext; exact Nat.mod_eq_of_lt (by omega)
    dsimp [g] at hgi1
    rw [hidx] at hgi1
    exact hgi1
  let w : Fin 3 → ℝ := fun k =>
    if k.val = 0 then cross (d - b) (x - b) / Δ
    else if k.val = 1 then -cross (d - a) (x - a) / Δ
    else cross (b - a) (x - a) / Δ
  let z : Fin 3 → Plane := fun k =>
    if k.val = 0 then a else if k.val = 1 then b else d
  refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
  · intro k
    fin_cases k
    · dsimp [w]; exact div_nonneg hhedge (le_of_lt hΔ)
    · dsimp [w]; exact div_nonneg (neg_nonneg.mpr hgi1') (le_of_lt hΔ)
    · dsimp [w]; exact div_nonneg hgi' (le_of_lt hΔ)
  · rw [Fin.sum_univ_three]
    dsimp [w]
    field_simp [hΔ_ne]
    simp only [cross, PiLp.sub_apply, Δ]
    ring
  · intro k
    fin_cases k
    · dsimp [z]; exact ⟨0, rfl⟩
    · dsimp [z]; exact ⟨fi, rfl⟩
    · dsimp [z]; exact ⟨fi1, rfl⟩
  · rw [Fin.sum_univ_three]
    dsimp [w, z]
    have hx0 : ((cross (d - b) (x - b) / Δ) • a + (-cross (d - a) (x - a) / Δ) • b +
        (cross (b - a) (x - a) / Δ) • d) 0 = x 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      simp only [cross, PiLp.sub_apply, Δ]
      ring
    have hx1 : ((cross (d - b) (x - b) / Δ) • a + (-cross (d - a) (x - a) / Δ) • b +
        (cross (b - a) (x - a) / Δ) • d) 1 = x 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      simp only [cross, PiLp.sub_apply, Δ]
      ring
    ext k
    fin_cases k
    · exact hx0
    · exact hx1

lemma p15_nonreg : ∃ i j : Fin 15, dist (p15 i) (p15 (i + 1)) ≠ dist (p15 j) (p15 (j + 1)) := by
  refine ⟨0, 7, ?_⟩
  intro h
  have hsq : dist (p15 0) (p15 1) ^ 2 = dist (p15 7) (p15 8) ^ 2 := by
    rw [show (0 : Fin 15) + 1 = 1 by decide, show (7 : Fin 15) + 1 = 8 by decide] at h
    rw [h]
  have h01 : dist (p15 0) (p15 1) ^ 2 = 4 * P1.s ^ 2 := by
    dsimp [p15]
    rw [pt_dist_sq]
    simp [P, jnsmul_zero, jnsmul_one, jzero]
  have h78 : dist (p15 7) (p15 8) ^ 2 = 16 * (P 7).s ^ 2 * (P 7).c ^ 2 := by
    dsimp [p15]
    rw [pt_dist_sq]
    have h8 := P_symm 7 (by omega)
    rw [show (15 - 7 : ℕ) = 8 by rfl] at h8
    rw [h8]
    simp only
    ring
  have hp1 := P1_bounds
  have hp6 := P5_2_bounds
  have hP7_c_ub : (P 7).c < 105 / 1000 := by
    have hP7 : P 7 = jadd (P 6) P1 := rfl
    rw [hP7]
    simp only [jadd]
    rw [div_lt_iff₀ ((P 6).den_pos P1)]
    have hden_lb : (96 : ℝ) / 100 < 1 - (P 6).s ^ 2 * P1.s ^ 2 / 2 := by
      have hss := mul_bounds (by norm_num) (by norm_num) ⟨hp6.1, hp6.2.1⟩ ⟨hp1.1, hp1.2.1⟩
      have hss2 := mul_bounds (by norm_num) (by norm_num) hss hss
      rw [show (P 6).s ^ 2 * P1.s ^ 2 = ((P 6).s * P1.s) * ((P 6).s * P1.s) by ring]
      linarith
    have hcc := mul_bounds (by norm_num) (by norm_num) ⟨hp6.2.2.1, hp6.2.2.2.1⟩ ⟨hp1.2.2.1, hp1.2.2.2.1⟩
    have hss := mul_bounds (by norm_num) (by norm_num) ⟨hp6.1, hp6.2.1⟩ ⟨hp1.1, hp1.2.1⟩
    have hdd := mul_bounds (by norm_num) (by norm_num) ⟨hp6.2.2.2.2.1, hp6.2.2.2.2.2⟩ ⟨hp1.2.2.2.2.1, hp1.2.2.2.2.2⟩
    have hsd := mul_bounds (by norm_num) (by norm_num) hss hdd
    rw [show (P 6).s * P1.s * (P 6).d * P1.d = ((P 6).s * P1.s) * ((P 6).d * P1.d) by ring]
    linarith
  have hP7_c_pos : 0 < (P 7).c := P7_c_pos
  have hP7_s_sq : (P 7).s ^ 2 ≤ 1 := (P 7).s_sq_le_one
  have hc_sq : (P 7).c ^ 2 < (105 / 1000) ^ 2 := by nlinarith
  have h78_ub : 16 * (P 7).s ^ 2 * (P 7).c ^ 2 ≤ 16 * (P 7).c ^ 2 := by
    have hcsq : 0 ≤ (P 7).c ^ 2 := sq_nonneg _
    rw [show 16 * (P 7).s ^ 2 * (P 7).c ^ 2 = 16 * ((P 7).s ^ 2 * (P 7).c ^ 2) by ring]
    nlinarith
  have hp1_sq : (2350 / 10000) ^ 2 < P1.s ^ 2 := by nlinarith
  linarith

end OMA.P_mo_386051

theorem OMA.solution : type_of% @OMA.S_mo_386051.main := by
  refine ⟨OMA.P_mo_386051.p15, OMA.P_mo_386051.c15, OMA.P_mo_386051.r15, ?_⟩
  exact ⟨OMA.P_mo_386051.p15_injective, OMA.P_mo_386051.p15_norm,
    OMA.P_mo_386051.p15_cross_nonneg, OMA.P_mo_386051.p15_constructible,
    OMA.P_mo_386051.c15_constructible, OMA.P_mo_386051.r15_constructible,
    OMA.P_mo_386051.r15_pos, OMA.P_mo_386051.ball_sub_hull,
    OMA.P_mo_386051.p15_infDist, OMA.P_mo_386051.p15_nonreg⟩
