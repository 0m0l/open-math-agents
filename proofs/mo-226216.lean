import OMAStatements.S_mo_226216

/-!
# Proof of the Conjugate Bailey Lemma (MO 226216)

Proves both the analytic conjugate Bailey lemma over `ℂ` and the algebraic bounded conjugate
Bailey lemma with Bailey-transform duality over any field `K`, via an elementary proof of the
terminating `q`-Saalschutz identity from `q`-Pascal inductions.
-/

namespace OMA.S_mo_226216.Proof

open scoped BigOperators
open OMA.S_mo_226216

section Algebraic

variable {K : Type*} [Field K]

private lemma qPoch_zero (q b : K) : qPoch q b 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ (q b : K) (n : ℕ) :
    qPoch q b (n + 1) = qPoch q b n * (1 - b * q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_succ' (q b : K) (n : ℕ) :
    qPoch q b (n + 1) = (1 - b) * qPoch q (b * q) n := by
  unfold qPoch
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one, mul_comm (∏ i ∈ Finset.range n, _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma qPoch_add (q b : K) (s k : ℕ) :
    qPoch q b (s + k) = qPoch q b s * qPoch q (b * q ^ s) k := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 1
    ring

private lemma qPoch_shift_ne_zero {q c : K} (hc : ∀ k : ℕ, qPoch q c k ≠ 0) (s k : ℕ) :
    qPoch q (c * q ^ s) k ≠ 0 := by
  have h := hc (s + k)
  rw [qPoch_add] at h
  exact right_ne_zero_of_mul h

/-- `q`-binomial coefficient defined via `qPoch q q`. -/
private def qbinom (q : K) (N l : ℕ) : K :=
  qPoch q q N / (qPoch q q l * qPoch q q (N - l))

private lemma qbinom_zero (q : K) (N : ℕ) (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) :
    qbinom q N 0 = 1 := by
  simp [qbinom, qPoch_zero, div_self (hqq N)]

private lemma qbinom_self (q : K) (N : ℕ) (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) :
    qbinom q N N = 1 := by
  simp [qbinom, qPoch_zero, div_self (hqq N)]

private lemma qbinom_pascal1 {q : K} (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) (N l : ℕ) (hl : l ≤ N + 1) :
    qbinom q (N + 1) l =
      (if l ≤ N then q ^ l * qbinom q N l else 0) +
      (if 1 ≤ l then qbinom q N (l - 1) else 0) := by
  cases l with
  | zero => simp [qbinom_zero q _ hqq]
  | succ i =>
    rcases eq_or_lt_of_le hl with heq | hlt
    · have hiN : i = N := Nat.succ.inj heq
      subst hiN
      simp [qbinom_self q _ hqq]
    · have hiN : i + 1 ≤ N := Nat.lt_succ_iff.mp hlt
      have hsub : N - i = (N - (i + 1)) + 1 := by omega
      simp only [hiN, ↓reduceIte, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      unfold qbinom
      have hNsub : N + 1 - (i + 1) = N - i := by omega
      rw [hNsub]
      have h1 : qPoch q q (N + 1) = qPoch q q N * (1 - q ^ (N + 1)) := by
        rw [qPoch_succ]; ring
      have h2 : qPoch q q (i + 1) = qPoch q q i * (1 - q ^ (i + 1)) := by
        rw [qPoch_succ]; ring
      have h3 : qPoch q q (N - i) = qPoch q q (N - (i + 1)) * (1 - q ^ (N - i)) := by
        conv_lhs => rw [hsub, qPoch_succ]
        rw [← pow_succ', ← hsub]
      have hne1 : qPoch q q (i + 1) ≠ 0 := hqq _
      have hne2 : qPoch q q (N - i) ≠ 0 := hqq _
      have hne3 : qPoch q q (N - (i + 1)) ≠ 0 := hqq _
      have hne4 : qPoch q q i ≠ 0 := hqq _
      have hexp : q ^ (i + 1) * q ^ (N - i) = q ^ (N + 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hne1, hne2, hne3, hne4]
      rw [h1, h2, h3, ← hexp]
      ring

private lemma qbinom_pascal2 {q : K} (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) (N l : ℕ) (hl : l ≤ N + 1) :
    qbinom q (N + 1) l =
      (if l ≤ N then qbinom q N l else 0) +
      (if 1 ≤ l then q ^ (N + 1 - l) * qbinom q N (l - 1) else 0) := by
  cases l with
  | zero => simp [qbinom_zero q _ hqq]
  | succ i =>
    rcases eq_or_lt_of_le hl with heq | hlt
    · have hiN : i = N := Nat.succ.inj heq
      subst hiN
      simp [qbinom_self q _ hqq]
    · have hiN : i + 1 ≤ N := Nat.lt_succ_iff.mp hlt
      have hsub : N - i = (N - (i + 1)) + 1 := by omega
      have hNsub : N + 1 - (i + 1) = N - i := by omega
      simp only [hiN, ↓reduceIte, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel, hNsub]
      unfold qbinom
      rw [hNsub]
      have h1 : qPoch q q (N + 1) = qPoch q q N * (1 - q ^ (N + 1)) := by
        rw [qPoch_succ]; ring
      have h2 : qPoch q q (i + 1) = qPoch q q i * (1 - q ^ (i + 1)) := by
        rw [qPoch_succ]; ring
      have h3 : qPoch q q (N - i) = qPoch q q (N - (i + 1)) * (1 - q ^ (N - i)) := by
        conv_lhs => rw [hsub, qPoch_succ]
        rw [← pow_succ', ← hsub]
      have hne1 : qPoch q q (i + 1) ≠ 0 := hqq _
      have hne2 : qPoch q q (N - i) ≠ 0 := hqq _
      have hne3 : qPoch q q (N - (i + 1)) ≠ 0 := hqq _
      have hne4 : qPoch q q i ≠ 0 := hqq _
      have hexp : q ^ (N - i) * q ^ (i + 1) = q ^ (N + 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hne1, hne2, hne3, hne4]
      rw [h1, h2, h3, ← hexp]
      ring

/-- Lemma A (Cauchy `q`-convolution, polynomial form). -/
private lemma q_cauchy_conv_poly {q : K} (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) :
    ∀ (N : ℕ) (X Y : K),
      ∑ l ∈ Finset.range (N + 1),
        qbinom q N l * qPoch q X l * qPoch q Y (N - l) * Y ^ l =
      qPoch q (X * Y) N := by
  intro N
  induction N with
  | zero =>
    intro X Y
    simp [qbinom_zero q 0 hqq, qPoch_zero]
  | succ N ih =>
    intro X Y
    have hsplit :
        ∑ l ∈ Finset.range (N + 2),
          qbinom q (N + 1) l * qPoch q X l * qPoch q Y (N + 1 - l) * Y ^ l =
        (∑ l ∈ Finset.range (N + 2),
          (if l ≤ N then q ^ l * qbinom q N l else 0) *
            qPoch q X l * qPoch q Y (N + 1 - l) * Y ^ l) +
        (∑ l ∈ Finset.range (N + 2),
          (if 1 ≤ l then qbinom q N (l - 1) else 0) *
            qPoch q X l * qPoch q Y (N + 1 - l) * Y ^ l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [qbinom_pascal1 hqq N l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
      ring
    rw [hsplit]
    have hsum1 :
        ∑ l ∈ Finset.range (N + 2),
          (if l ≤ N then q ^ l * qbinom q N l else 0) *
            qPoch q X l * qPoch q Y (N + 1 - l) * Y ^ l =
        (1 - Y) * qPoch q (X * (Y * q)) N := by
      rw [Finset.sum_range_succ]
      simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
      rw [← ih X (Y * q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hsub : N + 1 - l = (N - l) + 1 := by omega
      simp only [hlN, ↓reduceIte]
      rw [hsub, qPoch_succ', mul_pow]
      ring
    have hsum2 :
        ∑ l ∈ Finset.range (N + 2),
          (if 1 ≤ l then qbinom q N (l - 1) else 0) *
            qPoch q X l * qPoch q Y (N + 1 - l) * Y ^ l =
        (1 - X) * Y * qPoch q ((X * q) * Y) N := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      rw [← ih (X * q) Y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : N + 1 - (i + 1) = N - i := by omega
      rw [hsub, qPoch_succ', pow_succ]
      ring
    rw [hsum1, hsum2]
    have hxy : X * (Y * q) = (X * Y) * q := by ring
    have hxy' : (X * q) * Y = (X * Y) * q := by ring
    rw [hxy, hxy', qPoch_succ']
    ring

/-- Lemma A (Cauchy `q`-convolution, fractional form). -/
private lemma q_cauchy_conv {q : K} (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) (N : ℕ) (X Y : K) :
    ∑ l ∈ Finset.range (N + 1),
      (qPoch q X l * qPoch q Y (N - l) * Y ^ l) / (qPoch q q l * qPoch q q (N - l)) =
    qPoch q (X * Y) N / qPoch q q N := by
  have h := congrArg (· / qPoch q q N) (q_cauchy_conv_poly hqq N X Y)
  rw [Finset.sum_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold qbinom
  have hne : qPoch q q N ≠ 0 := hqq N
  have hne1 : qPoch q q l ≠ 0 := hqq l
  have hne2 : qPoch q q (N - l) ≠ 0 := hqq (N - l)
  field_simp [hne, hne1, hne2]

/-- Homogeneous bivariate `q`-Pochhammer `∏_{i < j} (D - E * q^i)`, avoiding `D ≠ 0`. -/
private def qPoch2 (q D E : K) (j : ℕ) : K :=
  ∏ i ∈ Finset.range j, (D - E * q ^ i)

private lemma qPoch2_zero (q D E : K) : qPoch2 q D E 0 = 1 := by
  simp [qPoch2]

private lemma qPoch2_succ' (q D E : K) (j : ℕ) :
    qPoch2 q D E (j + 1) = (D - E) * qPoch2 q D (E * q) j := by
  unfold qPoch2
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one, mul_comm (∏ i ∈ Finset.range j, _)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma qPoch2_eq_pow_mul_qPoch (q D E : K) (hD : D ≠ 0) (j : ℕ) :
    qPoch2 q D E j = D ^ j * qPoch q (E / D) j := by
  unfold qPoch2 qPoch
  have hpow : D ^ j = ∏ _i ∈ Finset.range j, D := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp [hD]

private lemma qPoch2_div (q A B : K) (hB : B ≠ 0) (j : ℕ) :
    qPoch2 q (A * q / B) (A * q) j = (A * q / B) ^ j * qPoch q B j := by
  unfold qPoch2 qPoch
  have hpow : (A * q / B) ^ j = ∏ _i ∈ Finset.range j, (A * q / B) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp [hB]

private lemma tri_add_sub (m i : ℕ) (hi : i ≤ m) :
    (i + 1) * i / 2 + (m - i) = m + i * (i - 1) / 2 := by
  have htri : (i + 1) * i / 2 = i * (i - 1) / 2 + i := by
    cases i with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h, Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- Lemma B (Twisted `q`-Vandermonde, polynomial form, uniform in `D`). -/
private lemma q_vandermonde_poly {q : K} (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) :
    ∀ (m : ℕ) (D E : K),
      ∑ j ∈ Finset.range (m + 1),
        qbinom q m j * (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
          qPoch2 q D E j * qPoch q (E * q ^ j) (m - j) =
      qPoch q D m := by
  intro m
  induction m with
  | zero =>
    intro D E
    simp [qbinom_zero q 0 hqq, qPoch_zero, qPoch2_zero]
  | succ m ih =>
    intro D E
    have hsplit :
        ∑ j ∈ Finset.range (m + 2),
          qbinom q (m + 1) j * (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
            qPoch2 q D E j * qPoch q (E * q ^ j) (m + 1 - j) =
        (∑ j ∈ Finset.range (m + 2),
          (if j ≤ m then qbinom q m j else 0) * (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
            qPoch2 q D E j * qPoch q (E * q ^ j) (m + 1 - j)) +
        (∑ j ∈ Finset.range (m + 2),
          (if 1 ≤ j then q ^ (m + 1 - j) * qbinom q m (j - 1) else 0) *
            (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
            qPoch2 q D E j * qPoch q (E * q ^ j) (m + 1 - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [qbinom_pascal2 hqq m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      ring
    rw [hsplit]
    have hsum1 :
        ∑ j ∈ Finset.range (m + 2),
          (if j ≤ m then qbinom q m j else 0) * (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
            qPoch2 q D E j * qPoch q (E * q ^ j) (m + 1 - j) =
        (1 - E * q ^ m) * qPoch q D m := by
      rw [Finset.sum_range_succ]
      simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
      rw [← ih D E, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      have hexp : q ^ j * q ^ (m - j) = q ^ m := by
        rw [← pow_add]; congr 1; omega
      simp only [hjm, ↓reduceIte]
      rw [hsub, qPoch_succ]
      have hfac : 1 - E * q ^ j * q ^ (m - j) = 1 - E * q ^ m := by
        rw [mul_assoc, hexp]
      rw [hfac]
      ring
    have hsum2 :
        ∑ j ∈ Finset.range (m + 2),
          (if 1 ≤ j then q ^ (m + 1 - j) * qbinom q m (j - 1) else 0) *
            (-1 : K) ^ j * q ^ (j * (j - 1) / 2) *
            qPoch2 q D E j * qPoch q (E * q ^ j) (m + 1 - j) =
        (-q ^ m * (D - E)) * qPoch q D m := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      rw [← ih D (E * q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]
      have hqexp : q ^ (m - i) * q ^ ((i + 1) * i / 2) = q ^ m * q ^ (i * (i - 1) / 2) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have := tri_add_sub m i him
        omega
      have harg : E * q ^ (i + 1) = (E * q) * q ^ i := by
        rw [pow_succ']; ring
      rw [qPoch2_succ', harg, pow_succ]
      calc q ^ (m - i) * qbinom q m i * ((-1 : K) ^ i * -1) * q ^ ((i + 1) * i / 2) *
            ((D - E) * qPoch2 q D (E * q) i) * qPoch q (E * q * q ^ i) (m - i)
          = -(q ^ (m - i) * q ^ ((i + 1) * i / 2)) * (D - E) *
            (qbinom q m i * (-1 : K) ^ i * qPoch2 q D (E * q) i *
              qPoch q (E * q * q ^ i) (m - i)) := by ring
        _ = -(q ^ m * q ^ (i * (i - 1) / 2)) * (D - E) *
            (qbinom q m i * (-1 : K) ^ i * qPoch2 q D (E * q) i *
              qPoch q (E * q * q ^ i) (m - i)) := by rw [hqexp]
        _ = -q ^ m * (D - E) *
            (qbinom q m i * (-1 : K) ^ i * q ^ (i * (i - 1) / 2) *
              qPoch2 q D (E * q) i * qPoch q (E * q * q ^ i) (m - i)) := by ring
    rw [hsum1, hsum2, qPoch_succ]
    ring

/-- Lemma B divided by `qPoch q q m * qPoch q E m`. -/
private lemma q_vandermonde_div {q E : K}
    (hqq : ∀ k : ℕ, qPoch q q k ≠ 0) (hE : ∀ k : ℕ, qPoch q E k ≠ 0) (D : K) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
      ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * qPoch2 q D E j) /
        (qPoch q q j * qPoch q q (m - j) * qPoch q E j) =
    qPoch q D m / (qPoch q q m * qPoch q E m) := by
  have h := congrArg (· / (qPoch q q m * qPoch q E m)) (q_vandermonde_poly hqq m D E)
  rw [Finset.sum_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit : qPoch q E m = qPoch q E j * qPoch q (E * q ^ j) (m - j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjm, qPoch_add]
  have hne_qm : qPoch q q m ≠ 0 := hqq m
  have hne_qj : qPoch q q j ≠ 0 := hqq j
  have hne_qmj : qPoch q q (m - j) ≠ 0 := hqq (m - j)
  have hne_Em : qPoch q E m ≠ 0 := hE m
  have hne_Ej : qPoch q E j ≠ 0 := hE j
  unfold qbinom
  rw [hsplit]
  have hne_shift : qPoch q (E * q ^ j) (m - j) ≠ 0 := by
    rw [hsplit] at hne_Em
    exact right_ne_zero_of_mul hne_Em
  field_simp [hne_qm, hne_qj, hne_qmj, hne_Ej, hne_shift]

/-- Core terminating `q`-Saalschutz identity (`s = 0`). -/
private lemma q_saalschutz {q A B C : K}
    (hB : B ≠ 0) (hC : C ≠ 0)
    (hqq : ∀ k : ℕ, qPoch q q k ≠ 0)
    (hAq : ∀ k : ℕ, qPoch q (A * q) k ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (qPoch q B k * qPoch q C k * qPoch q (A * q / (B * C)) (m - k) *
        (A * q / (B * C)) ^ k) /
        (qPoch q q k * qPoch q q (m - k) * qPoch q (A * q) k) =
    (qPoch q (A * q / B) m * qPoch q (A * q / C) m) /
      (qPoch q q m * qPoch q (A * q) m) := by
  set U : K := A * q / (B * C)
  -- Step 1: Expand `qPoch q C k / (qPoch q q k * qPoch q (A * q) k)` via Lemma B.
  have hstep1 :
      ∑ k ∈ Finset.range (m + 1),
        (qPoch q B k * qPoch q C k * qPoch q U (m - k) * U ^ k) /
          (qPoch q q k * qPoch q q (m - k) * qPoch q (A * q) k) =
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * C ^ j * qPoch q (A * q / C) j *
          qPoch q B k * qPoch q U (m - k) * U ^ k) /
          (qPoch q q j * qPoch q q (k - j) * qPoch q (A * q) j * qPoch q q (m - k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hv := q_vandermonde_div hqq hAq C k
    have hrew :
        (qPoch q B k * qPoch q C k * qPoch q U (m - k) * U ^ k) /
          (qPoch q q k * qPoch q q (m - k) * qPoch q (A * q) k) =
        (qPoch q B k * qPoch q U (m - k) * U ^ k / qPoch q q (m - k)) *
          (qPoch q C k / (qPoch q q k * qPoch q (A * q) k)) := by
      have h1 := hqq k; have h2 := hqq (m - k); have h3 := hAq k
      field_simp [h1, h2, h3]
    rw [hrew, ← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qPoch2_eq_pow_mul_qPoch q C (A * q) hC j]
    have h1 := hqq j; have h2 := hqq (k - j); have h3 := hAq j; have h4 := hqq (m - k)
    field_simp [h1, h2, h3, h4]
  rw [hstep1]
  -- Step 2: Swap sums `(k ≤ m, j ≤ k)` ↔ `(j ≤ m, l ≤ m - j)` with `k = j + l`.
  have hswap :
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * C ^ j * qPoch q (A * q / C) j *
          qPoch q B k * qPoch q U (m - k) * U ^ k) /
          (qPoch q q j * qPoch q q (k - j) * qPoch q (A * q) j * qPoch q q (m - k)) =
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
        ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * C ^ j * qPoch q (A * q / C) j *
          qPoch q B (j + l) * qPoch q U (m - j - l) * U ^ (j + l)) /
          (qPoch q q j * qPoch q q l * qPoch q (A * q) j * qPoch q q (m - j - l)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁; cases p₂
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hsub⟩
      congr 1; omega
    · intro b hb
      rcases b with ⟨b1, b2⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hb
      refine ⟨⟨b1 + b2, b1⟩, ?_, by simp⟩
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : p.2 + (p.1 - p.2) = p.1 := by omega
      have h2 : m - p.2 - (p.1 - p.2) = m - p.1 := by omega
      rw [h1, h2]
  rw [hswap]
  -- Step 3: Evaluate inner `l`-sum via Lemma A.
  have hinner :
      ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
        ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * C ^ j * qPoch q (A * q / C) j *
          qPoch q B (j + l) * qPoch q U (m - j - l) * U ^ (j + l)) /
          (qPoch q q j * qPoch q q l * qPoch q (A * q) j * qPoch q q (m - j - l)) =
      qPoch q (A * q / C) m *
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * qPoch2 q (A * q / B) (A * q) j) /
          (qPoch q q j * qPoch q q (m - j) * qPoch q (A * q) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfactor :
        ∑ l ∈ Finset.range (m - j + 1),
          ((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * C ^ j * qPoch q (A * q / C) j *
            qPoch q B (j + l) * qPoch q U (m - j - l) * U ^ (j + l)) /
            (qPoch q q j * qPoch q q l * qPoch q (A * q) j * qPoch q q (m - j - l)) =
        (((-1 : K) ^ j * q ^ (j * (j - 1) / 2) * (C * U) ^ j * qPoch q (A * q / C) j *
          qPoch q B j) / (qPoch q q j * qPoch q (A * q) j)) *
        ∑ l ∈ Finset.range (m - j + 1),
          (qPoch q (B * q ^ j) l * qPoch q U (m - j - l) * U ^ l) /
            (qPoch q q l * qPoch q q (m - j - l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [qPoch_add, pow_add, mul_pow]
      ring
    rw [hfactor, q_cauchy_conv hqq (m - j) (B * q ^ j) U]
    have hBU : B * q ^ j * U = (A * q / C) * q ^ j := by
      simp only [U]
      field_simp [hB, hC]
    have hCU : C * U = A * q / B := by
      simp only [U]
      field_simp [hB, hC]
    have hmerge :
        qPoch q (A * q / C) j * qPoch q ((A * q / C) * q ^ j) (m - j) =
        qPoch q (A * q / C) m := by
      rw [← qPoch_add, Nat.add_sub_of_le hjm]
    rw [hBU, hCU, qPoch2_div q A B hB j, ← hmerge]
    ring
  rw [hinner, q_vandermonde_div hqq hAq (A * q / B) m]
  ring

/-- Shifted `q`-Saalschutz kernel (used by Bailey's lemma, bounded conjugate Bailey lemma, and
    analytic conjugate Bailey lemma). -/
private lemma q_saalschutz_shifted {q a ρ₁ ρ₂ : K}
    (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ k : ℕ, qPoch q q k ≠ 0)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    (hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
    (hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
    (s m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (qPoch q ρ₁ (s + k) * qPoch q ρ₂ (s + k) *
        qPoch q (a * q / (ρ₁ * ρ₂)) (m - k) * (a * q / (ρ₁ * ρ₂)) ^ (s + k)) /
        (qPoch q q k * qPoch q q (m - k) * qPoch q (a * q) (2 * s + k) *
          qPoch q (a * q / ρ₁) (s + m) * qPoch q (a * q / ρ₂) (s + m)) =
    (qPoch q ρ₁ s * qPoch q ρ₂ s * (a * q / (ρ₁ * ρ₂)) ^ s) /
      (qPoch q (a * q / ρ₁) s * qPoch q (a * q / ρ₂) s *
        qPoch q q m * qPoch q (a * q) (2 * s + m)) := by
  set u : K := a * q / (ρ₁ * ρ₂)
  set A' : K := a * q ^ (2 * s)
  set B' : K := ρ₁ * q ^ s
  set C' : K := ρ₂ * q ^ s
  have hqs : q ^ s ≠ 0 := pow_ne_zero s hq0
  have hB' : B' ≠ 0 := mul_ne_zero hρ₁ hqs
  have hC' : C' ≠ 0 := mul_ne_zero hρ₂ hqs
  have hA'q_eq : A' * q = (a * q) * q ^ (2 * s) := by simp only [A']; ring
  have hA'q : ∀ k : ℕ, qPoch q (A' * q) k ≠ 0 := by
    intro k; rw [hA'q_eq]; exact qPoch_shift_ne_zero haq (2 * s) k
  have hU_eq : A' * q / (B' * C') = u := by
    simp only [A', B', C', u]
    have hq2 : q ^ (2 * s) = q ^ s * q ^ s := by rw [two_mul, pow_add]
    rw [hq2]
    field_simp [hρ₁, hρ₂, hqs]
  have hAB_eq : A' * q / B' = (a * q / ρ₁) * q ^ s := by
    simp only [A', B']
    have hq2 : q ^ (2 * s) = q ^ s * q ^ s := by rw [two_mul, pow_add]
    rw [hq2]
    field_simp [hρ₁, hqs]
  have hAC_eq : A' * q / C' = (a * q / ρ₂) * q ^ s := by
    simp only [A', C']
    have hq2 : q ^ (2 * s) = q ^ s * q ^ s := by rw [two_mul, pow_add]
    rw [hq2]
    field_simp [hρ₂, hqs]
  have hfac :
      ∑ k ∈ Finset.range (m + 1),
        (qPoch q ρ₁ (s + k) * qPoch q ρ₂ (s + k) * qPoch q u (m - k) * u ^ (s + k)) /
          (qPoch q q k * qPoch q q (m - k) * qPoch q (a * q) (2 * s + k) *
            qPoch q (a * q / ρ₁) (s + m) * qPoch q (a * q / ρ₂) (s + m)) =
      ((qPoch q ρ₁ s * qPoch q ρ₂ s * u ^ s) /
        (qPoch q (a * q) (2 * s) * qPoch q (a * q / ρ₁) (s + m) *
          qPoch q (a * q / ρ₂) (s + m))) *
      ∑ k ∈ Finset.range (m + 1),
        (qPoch q B' k * qPoch q C' k * qPoch q (A' * q / (B' * C')) (m - k) *
          (A' * q / (B' * C')) ^ k) /
          (qPoch q q k * qPoch q q (m - k) * qPoch q (A' * q) k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hU_eq, qPoch_add q ρ₁ s k, qPoch_add q ρ₂ s k, qPoch_add q (a * q) (2 * s) k,
      ← hA'q_eq, pow_add]
    dsimp only [B', C']
    ring
  rw [hfac, q_saalschutz hB' hC' hqq hA'q m, hAB_eq, hAC_eq, hA'q_eq]
  have hd1_split : qPoch q (a * q / ρ₁) (s + m) =
      qPoch q (a * q / ρ₁) s * qPoch q ((a * q / ρ₁) * q ^ s) m := qPoch_add q (a * q / ρ₁) s m
  have hd2_split : qPoch q (a * q / ρ₂) (s + m) =
      qPoch q (a * q / ρ₂) s * qPoch q ((a * q / ρ₂) * q ^ s) m := qPoch_add q (a * q / ρ₂) s m
  have haq_split : qPoch q (a * q) (2 * s + m) =
      qPoch q (a * q) (2 * s) * qPoch q ((a * q) * q ^ (2 * s)) m :=
    qPoch_add q (a * q) (2 * s) m
  have hne_aq2s := haq (2 * s)
  have hne_aqsh := qPoch_shift_ne_zero haq (2 * s) m
  have hne_d1s := hd₁ s
  have hne_d1sh := qPoch_shift_ne_zero hd₁ s m
  have hne_d2s := hd₂ s
  have hne_d2sh := qPoch_shift_ne_zero hd₂ s m
  have hne_qm := hqq m
  rw [hd1_split, hd2_split, haq_split]
  set X₁ := qPoch q ((a * q / ρ₁) * q ^ s) m
  set X₂ := qPoch q ((a * q / ρ₂) * q ^ s) m
  set Y := qPoch q ((a * q) * q ^ (2 * s)) m
  field_simp [hne_aq2s, hne_aqsh, hne_d1s, hne_d1sh, hne_d2s, hne_d2sh, hne_qm]

/-- Ordinary Bailey's lemma over any field `K`. -/
private lemma bailey_lemma {q a ρ₁ ρ₂ : K}
    (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ k : ℕ, qPoch q q k ≠ 0)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    (hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
    (hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
    {α β : ℕ → K} (hαβ : IsBaileyPair q a α β) :
    IsBaileyPair q a (baileyAlpha q a ρ₁ ρ₂ α) (baileyBeta q a ρ₁ ρ₂ β) := by
  intro n
  unfold baileyBeta
  have hβ : ∀ r, β r = ∑ s ∈ Finset.range (r + 1),
      α s / (qPoch q q (r - s) * qPoch q (a * q) (r + s)) := hαβ
  simp_rw [hβ, Finset.mul_sum]
  -- Swap sums `(r ≤ n, s ≤ r)` ↔ `(s ≤ n, k ≤ n - s)` with `r = s + k`.
  have hswap :
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (r + 1),
        (qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (n - r) *
          (a * q / (ρ₁ * ρ₂)) ^ r) /
          (qPoch q q (n - r) * qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (α s / (qPoch q q (r - s) * qPoch q (a * q) (r + s))) =
      ∑ s ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - s + 1),
        (qPoch q ρ₁ (s + k) * qPoch q ρ₂ (s + k) *
          qPoch q (a * q / (ρ₁ * ρ₂)) (n - s - k) * (a * q / (ρ₁ * ρ₂)) ^ (s + k)) /
          (qPoch q q k * qPoch q q (n - s - k) * qPoch q (a * q) (2 * s + k) *
            qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) * α s := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      cases p₁; cases p₂
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hsub⟩
      congr 1; omega
    · intro b hb
      rcases b with ⟨b1, b2⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hb
      refine ⟨⟨b1 + b2, b1⟩, ?_, by simp⟩
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : p.2 + (p.1 - p.2) = p.1 := by omega
      have h2 : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
      have h3 : 2 * p.2 + (p.1 - p.2) = p.1 + p.2 := by omega
      rw [h1, h2, h3]
      ring
  rw [hswap]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [← Finset.sum_mul]
  have hker := q_saalschutz_shifted hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ s (n - s)
  have hsm : s + (n - s) = n := Nat.add_sub_of_le hsn
  have h2sm : 2 * s + (n - s) = n + s := by omega
  rw [hsm, h2sm] at hker
  rw [hker]
  unfold baileyAlpha
  ring

/-- Bounded conjugate Bailey lemma over any field `K`. -/
private lemma bounded_conj_bailey_lemma {q a ρ₁ ρ₂ : K}
    (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hqq : ∀ k : ℕ, qPoch q q k ≠ 0)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    (hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
    (hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
    (N : ℕ) {γ δ : ℕ → K} (hγδ : IsBoundedConjugateBaileyPair q a N γ δ) :
    IsBoundedConjugateBaileyPair q a N
      (conjBaileyGammaBounded q a ρ₁ ρ₂ N γ) (conjBaileyDelta q a ρ₁ ρ₂ δ) := by
  constructor
  · intro r hr
    unfold conjBaileyGammaBounded
    rw [Finset.Ico_eq_empty_of_le hr, Finset.sum_empty]
  · intro n
    unfold conjBaileyDelta conjBaileyGammaBounded
    rw [hγδ.2 n, Finset.mul_sum]
    simp_rw [Finset.sum_div]
    -- Swap sums `(r ∈ Ico n N, t ∈ Ico r N)` ↔ `(t ∈ Ico n N, k ∈ range (t - n + 1))` with `r = n + k`.
    have hswap :
        ∑ r ∈ Finset.Ico n N, ∑ t ∈ Finset.Ico r N,
          ((qPoch q ρ₁ r * qPoch q ρ₂ r * qPoch q (a * q / (ρ₁ * ρ₂)) (t - r) *
            (a * q / (ρ₁ * ρ₂)) ^ r) /
            (qPoch q q (t - r) * qPoch q (a * q / ρ₁) t * qPoch q (a * q / ρ₂) t) * γ t) /
            (qPoch q q (r - n) * qPoch q (a * q) (r + n)) =
        ∑ t ∈ Finset.Ico n N, ∑ k ∈ Finset.range (t - n + 1),
          (qPoch q ρ₁ (n + k) * qPoch q ρ₂ (n + k) *
            qPoch q (a * q / (ρ₁ * ρ₂)) (t - n - k) * (a * q / (ρ₁ * ρ₂)) ^ (n + k)) /
            (qPoch q q k * qPoch q q (t - n - k) * qPoch q (a * q) (2 * n + k) *
              qPoch q (a * q / ρ₁) t * qPoch q (a * q / ρ₂) t) * γ t := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - n⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        cases p₁; cases p₂
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hp₁ hp₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨rfl, hsub⟩
        congr 1; omega
      · intro b hb
        rcases b with ⟨b1, b2⟩
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hb
        refine ⟨⟨n + b2, b1⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_Ico]; omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Ico] at hp
        have h1 : n + (p.1 - n) = p.1 := by omega
        have h2 : p.2 - n - (p.1 - n) = p.2 - p.1 := by omega
        have h3 : 2 * n + (p.1 - n) = p.1 + n := by omega
        rw [h1, h2, h3]
        ring
    rw [hswap]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hnt : n ≤ t := (Finset.mem_Ico.mp ht).1
    rw [← Finset.sum_mul]
    have hker := q_saalschutz_shifted hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ n (t - n)
    have hsm : n + (t - n) = t := Nat.add_sub_of_le hnt
    have h2sm : 2 * n + (t - n) = t + n := by omega
    rw [hsm, h2sm] at hker
    rw [hker]
    ring

/-- General finite Bailey-transform duality on `Finset.range N`. -/
private lemma bailey_duality {q a : K} {N : ℕ} {α β γ δ : ℕ → K}
    (hαβ : IsBaileyPair q a α β) (hγδ : IsBoundedConjugateBaileyPair q a N γ δ) :
    ∑ n ∈ Finset.range N, α n * δ n = ∑ n ∈ Finset.range N, β n * γ n := by
  have hβ : ∀ r, β r = ∑ s ∈ Finset.range (r + 1),
      α s / (qPoch q q (r - s) * qPoch q (a * q) (r + s)) := hαβ
  simp_rw [hγδ.2, Finset.mul_sum, hβ, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    refine ⟨⟨b.2, b.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
    omega
  · intro p _
    ring

/-- Duality between `baileyBeta` and `conjBaileyGammaBounded`. -/
private lemma bailey_beta_gamma_duality {q a ρ₁ ρ₂ : K} {N : ℕ} (β γ : ℕ → K) :
    ∑ n ∈ Finset.range N, baileyBeta q a ρ₁ ρ₂ β n * γ n =
      ∑ n ∈ Finset.range N, β n * conjBaileyGammaBounded q a ρ₁ ρ₂ N γ n := by
  unfold baileyBeta conjBaileyGammaBounded
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rfl
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hb
    refine ⟨⟨b.2, b.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro p _
    ring

end Algebraic

section Analytic

private lemma qPoch_q_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) (k : ℕ) : qPoch q q k ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro i _ hzero
  have heq : q * q ^ i = 1 := sub_eq_zero.mp hzero |>.symm
  have hnorm : ‖q‖ ^ (i + 1) = 1 := by
    have := congrArg norm heq
    simpa [pow_succ'] using this
  have hlt : ‖q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero i)
  linarith

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [div_eq_mul_inv]
  have : (r ^ k - 1) * (r - 1)⁻¹ = (1 - r ^ k) * (1 - r)⁻¹ := by
    have hrne : r - 1 ≠ 0 := by linarith
    have hrne' : 1 - r ≠ 0 := by linarith
    field_simp [hrne, hrne']
    ring
  rw [this]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1.le) (by linarith)

private lemma qPoch_norm_upper {q : ℂ} (hq1 : ‖q‖ < 1) (b : ℂ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖qPoch q b k‖ ≤ M := by
  refine ⟨Real.exp (‖b‖ * (1 - ‖q‖)⁻¹), Real.exp_pos _, fun k => ?_⟩
  unfold qPoch
  rw [norm_prod]
  calc ∏ i ∈ Finset.range k, ‖1 - b * q ^ i‖
      ≤ ∏ i ∈ Finset.range k, Real.exp (‖b‖ * ‖q‖ ^ i) := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        calc ‖1 - b * q ^ i‖
            ≤ ‖(1 : ℂ)‖ + ‖b * q ^ i‖ := norm_sub_le _ _
          _ = 1 + ‖b‖ * ‖q‖ ^ i := by simp
          _ ≤ Real.exp (‖b‖ * ‖q‖ ^ i) := by linarith [Real.add_one_le_exp (‖b‖ * ‖q‖ ^ i)]
    _ = Real.exp (∑ i ∈ Finset.range k, ‖b‖ * ‖q‖ ^ i) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (‖b‖ * (1 - ‖q‖)⁻¹) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geom_sum_le_inv (norm_nonneg q) hq1 k) (norm_nonneg b)

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h2 : (1 + 2 * x) * (1 - x) ≤ Real.exp (2 * x) * (1 - x) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    linarith [Real.add_one_le_exp (2 * x)]
  have h3 : 1 ≤ Real.exp (2 * x) * (1 - x) := le_trans h1 h2
  have hpos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at h4
  simpa using h4

private lemma qPoch_norm_lower {q : ℂ} (hq1 : ‖q‖ < 1) {b : ℂ}
    (hb : ∀ k : ℕ, qPoch q b k ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c ≤ ‖qPoch q b k‖ := by
  have htend : Filter.Tendsto (fun i : ℕ => ‖b‖ * ‖q‖ ^ i) Filter.atTop (nhds 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
    simpa using hq.const_mul ‖b‖
  have hev := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := hev
  have hsmall : ∀ i : ℕ, K ≤ i → ‖b‖ * ‖q‖ ^ i ≤ 1 / 2 := by
    intro i hi
    have := hK i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg b) (pow_nonneg (norm_nonneg q) i))] at this
    exact le_of_lt this
  set c_tail : ℝ := ‖qPoch q b K‖ * Real.exp (-2 * (‖b‖ * (1 - ‖q‖)⁻¹))
  have hc_tail_pos : 0 < c_tail :=
    mul_pos (norm_pos_iff.mpr (hb K)) (Real.exp_pos _)
  have hgeK : ∀ k : ℕ, K ≤ k → c_tail ≤ ‖qPoch q b k‖ := by
    intro k hk
    have hsplit : qPoch q b k = qPoch q b K * ∏ i ∈ Finset.Ico K k, (1 - b * q ^ i) := by
      unfold qPoch
      rw [← Finset.prod_range_mul_prod_Ico _ hk]
    rw [hsplit, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc Real.exp (-2 * (‖b‖ * (1 - ‖q‖)⁻¹))
        ≤ Real.exp (-2 * ∑ i ∈ Finset.Ico K k, ‖b‖ * ‖q‖ ^ i) := by
          apply Real.exp_le_exp.mpr
          have hsum_le : ∑ i ∈ Finset.Ico K k, ‖b‖ * ‖q‖ ^ i ≤ ‖b‖ * (1 - ‖q‖)⁻¹ := by
            calc ∑ i ∈ Finset.Ico K k, ‖b‖ * ‖q‖ ^ i
                ≤ ∑ i ∈ Finset.range k, ‖b‖ * ‖q‖ ^ i := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ =>
                    mul_nonneg (norm_nonneg b) (pow_nonneg (norm_nonneg q) i))
                  intro i hi
                  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
              _ = ‖b‖ * ∑ i ∈ Finset.range k, ‖q‖ ^ i := by rw [← Finset.mul_sum]
              _ ≤ ‖b‖ * (1 - ‖q‖)⁻¹ :=
                  mul_le_mul_of_nonneg_left (geom_sum_le_inv (norm_nonneg q) hq1 k) (norm_nonneg b)
          linarith
      _ = Real.exp (∑ i ∈ Finset.Ico K k, (-2 * (‖b‖ * ‖q‖ ^ i))) := by
          congr 1
          rw [Finset.mul_sum]
      _ = ∏ i ∈ Finset.Ico K k, Real.exp (-2 * (‖b‖ * ‖q‖ ^ i)) := by
          rw [Real.exp_sum]
      _ ≤ ∏ i ∈ Finset.Ico K k, ‖1 - b * q ^ i‖ := by
          refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
          have hiK : K ≤ i := (Finset.mem_Ico.mp hi).1
          calc Real.exp (-2 * (‖b‖ * ‖q‖ ^ i))
              ≤ 1 - ‖b‖ * ‖q‖ ^ i :=
                exp_neg_two_le_one_sub
                  (mul_nonneg (norm_nonneg b) (pow_nonneg (norm_nonneg q) i))
                  (hsmall i hiK)
            _ = ‖(1 : ℂ)‖ - ‖b * q ^ i‖ := by simp
            _ ≤ ‖1 - b * q ^ i‖ := norm_sub_norm_le _ _
  set S : Finset ℝ := insert c_tail ((Finset.range K).image (fun k => ‖qPoch q b k‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, fun k => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hc_tail_pos
    · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩
      exact norm_pos_iff.mpr (hb j)
  · by_cases hk : K ≤ k
    · exact le_trans (Finset.min'_le S c_tail (Finset.mem_insert_self _ _)) (hgeK k hk)
    · apply Finset.min'_le
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

private lemma summable_gamma_norm {q a : ℂ} (hq1 : ‖q‖ < 1)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    {γ δ : ℕ → ℂ} (hγδ : IsConjugateBaileyPair q a γ δ) :
    Summable (fun k : ℕ => ‖γ k‖) := by
  have h0 : Summable (fun k : ℕ => γ k / (qPoch q q k * qPoch q (a * q) k)) := by
    simpa using (hγδ 0).summable
  have h0norm : Summable (fun k : ℕ => ‖γ k / (qPoch q q k * qPoch q (a * q) k)‖) :=
    h0.norm
  obtain ⟨Mq, hMq_pos, hMq⟩ := qPoch_norm_upper hq1 q
  obtain ⟨Maq, hMaq_pos, hMaq⟩ := qPoch_norm_upper hq1 (a * q)
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (h0norm.mul_left (Mq * Maq))
  have hqq : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq1 k
  have hden : ‖qPoch q q k‖ * ‖qPoch q (a * q) k‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hqq) (norm_ne_zero_iff.mpr (haq k))
  have heq : ‖γ k‖ = ‖γ k / (qPoch q q k * qPoch q (a * q) k)‖ *
      (‖qPoch q q k‖ * ‖qPoch q (a * q) k‖) := by
    rw [norm_div, norm_mul, div_mul_cancel₀ _ hden]
  rw [heq, mul_comm (Mq * Maq)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hMq k) (hMaq k) (norm_nonneg _) hMq_pos.le) (norm_nonneg _)

/-- Analytic conjugate Bailey lemma over `ℂ`. -/
private lemma analytic_conj_bailey_lemma (q a ρ₁ ρ₂ : ℂ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (habs : ‖a * q / (ρ₁ * ρ₂)‖ < 1)
    (haq : ∀ k : ℕ, qPoch q (a * q) k ≠ 0)
    (hd₁ : ∀ k : ℕ, qPoch q (a * q / ρ₁) k ≠ 0)
    (hd₂ : ∀ k : ℕ, qPoch q (a * q / ρ₂) k ≠ 0)
    (γ δ : ℕ → ℂ) (hγδ : IsConjugateBaileyPair q a γ δ) :
    (∀ n : ℕ, Summable (fun k : ℕ =>
      (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q (a * q / (ρ₁ * ρ₂)) k *
        (a * q / (ρ₁ * ρ₂)) ^ n) /
        (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) *
        γ (n + k))) ∧
    IsConjugateBaileyPair q a
      (conjBaileyGamma q a ρ₁ ρ₂ γ) (conjBaileyDelta q a ρ₁ ρ₂ δ) := by
  set u : ℂ := a * q / (ρ₁ * ρ₂)
  have hqq : ∀ k : ℕ, qPoch q q k ≠ 0 := qPoch_q_ne_zero hq1
  have hγ_sum : Summable (fun k : ℕ => ‖γ k‖) := summable_gamma_norm hq1 haq hγδ
  obtain ⟨Mρ₁, hMρ₁_pos, hMρ₁⟩ := qPoch_norm_upper hq1 ρ₁
  obtain ⟨Mρ₂, hMρ₂_pos, hMρ₂⟩ := qPoch_norm_upper hq1 ρ₂
  obtain ⟨Mu, hMu_pos, hMu⟩ := qPoch_norm_upper hq1 u
  obtain ⟨cq, hcq_pos, hcq⟩ := qPoch_norm_lower hq1 hqq
  obtain ⟨caq, hcaq_pos, hcaq⟩ := qPoch_norm_lower hq1 haq
  obtain ⟨cd₁, hcd₁_pos, hcd₁⟩ := qPoch_norm_lower hq1 hd₁
  obtain ⟨cd₂, hcd₂_pos, hcd₂⟩ := qPoch_norm_lower hq1 hd₂
  -- Part 1: Summability of the `conjBaileyGamma` series for every `n`.
  have hsumm_g : ∀ n : ℕ, Summable (fun k : ℕ =>
      (qPoch q ρ₁ n * qPoch q ρ₂ n * qPoch q u k * u ^ n) /
        (qPoch q q k * qPoch q (a * q / ρ₁) (n + k) * qPoch q (a * q / ρ₂) (n + k)) *
        γ (n + k)) := by
    intro n
    apply Summable.of_norm
    set Cn : ℝ := (Mρ₁ * Mρ₂ * Mu * ‖u‖ ^ n) / (cq * cd₁ * cd₂)
    have hshift : Summable (fun k : ℕ => ‖γ (n + k)‖) := by
      simpa [add_comm] using (summable_nat_add_iff n).mpr hγ_sum
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hshift.mul_left Cn)
    simp only [norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (hMρ₁ n) (hMρ₂ n) (norm_nonneg _) hMρ₁_pos.le)
          (hMu k) (norm_nonneg _) (mul_nonneg hMρ₁_pos.le hMρ₂_pos.le))
        (pow_nonneg (norm_nonneg u) n)
    · exact mul_le_mul
        (mul_le_mul (hcq k) (hcd₁ (n + k)) hcd₁_pos.le (norm_nonneg _))
        (hcd₂ (n + k)) hcd₂_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨hsumm_g, ?_⟩
  -- Part 2: `IsConjugateBaileyPair` via unconditional Fubini on `ℕ × ℕ`.
  intro n
  let F : ℕ × ℕ → ℂ := fun p =>
    ((qPoch q ρ₁ (n + p.1) * qPoch q ρ₂ (n + p.1) * qPoch q u p.2 * u ^ (n + p.1)) /
      (qPoch q q p.2 * qPoch q (a * q / ρ₁) (n + p.1 + p.2) *
        qPoch q (a * q / ρ₂) (n + p.1 + p.2)) * γ (n + p.1 + p.2)) /
      (qPoch q q p.1 * qPoch q (a * q) (2 * n + p.1))
  -- Prove `Summable F` on `ℕ × ℕ` by norm comparison with `C * ‖u‖^p.1 * ‖γ (n + p.1 + p.2)‖`.
  set C : ℝ := (Mρ₁ * Mρ₂ * Mu * ‖u‖ ^ n) / (cq * cd₁ * cd₂ * cq * caq)
  have hC_nonneg : 0 ≤ C := by positivity
  have hF_norm_le : ∀ p : ℕ × ℕ, ‖F p‖ ≤ C * (‖u‖ ^ p.1 * ‖γ (n + p.1 + p.2)‖) := by
    intro ⟨l, k⟩
    simp only [F, norm_div, norm_mul, norm_pow, pow_add]
    have hnum :
        ‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ * ‖qPoch q u k‖ * (‖u‖ ^ n * ‖u‖ ^ l) ≤
        Mρ₁ * Mρ₂ * Mu * ‖u‖ ^ n * ‖u‖ ^ l := by
      have h12 : ‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ ≤ Mρ₁ * Mρ₂ :=
        mul_le_mul (hMρ₁ _) (hMρ₂ _) (norm_nonneg _) hMρ₁_pos.le
      have h123 : ‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ * ‖qPoch q u k‖ ≤ Mρ₁ * Mρ₂ * Mu :=
        mul_le_mul h12 (hMu k) (norm_nonneg _) (mul_nonneg hMρ₁_pos.le hMρ₂_pos.le)
      calc ‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ * ‖qPoch q u k‖ * (‖u‖ ^ n * ‖u‖ ^ l)
          ≤ (Mρ₁ * Mρ₂ * Mu) * (‖u‖ ^ n * ‖u‖ ^ l) :=
            mul_le_mul_of_nonneg_right h123 (by positivity)
        _ = Mρ₁ * Mρ₂ * Mu * ‖u‖ ^ n * ‖u‖ ^ l := by ring
    have hden1 : cq * cd₁ * cd₂ ≤
        ‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + l + k)‖ *
          ‖qPoch q (a * q / ρ₂) (n + l + k)‖ :=
      mul_le_mul
        (mul_le_mul (hcq k) (hcd₁ _) hcd₁_pos.le (norm_nonneg _))
        (hcd₂ _) hcd₂_pos.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hden2 : cq * caq ≤ ‖qPoch q q l‖ * ‖qPoch q (a * q) (2 * n + l)‖ :=
      mul_le_mul (hcq l) (hcaq _) hcaq_pos.le (norm_nonneg _)
    have hden : cq * cd₁ * cd₂ * cq * caq ≤
        (‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + l + k)‖ *
          ‖qPoch q (a * q / ρ₂) (n + l + k)‖) *
        (‖qPoch q q l‖ * ‖qPoch q (a * q) (2 * n + l)‖) := by
      have := mul_le_mul hden1 hden2 (by positivity) (by positivity)
      linarith
    have hrew :
        (‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ * ‖qPoch q u k‖ * (‖u‖ ^ n * ‖u‖ ^ l) /
          (‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + l + k)‖ *
            ‖qPoch q (a * q / ρ₂) (n + l + k)‖) * ‖γ (n + l + k)‖) /
          (‖qPoch q q l‖ * ‖qPoch q (a * q) (2 * n + l)‖) =
        (‖qPoch q ρ₁ (n + l)‖ * ‖qPoch q ρ₂ (n + l)‖ * ‖qPoch q u k‖ * (‖u‖ ^ n * ‖u‖ ^ l)) /
          ((‖qPoch q q k‖ * ‖qPoch q (a * q / ρ₁) (n + l + k)‖ *
            ‖qPoch q (a * q / ρ₂) (n + l + k)‖) *
          (‖qPoch q q l‖ * ‖qPoch q (a * q) (2 * n + l)‖)) * ‖γ (n + l + k)‖ := by ring
    rw [hrew]
    calc _ ≤ (Mρ₁ * Mρ₂ * Mu * ‖u‖ ^ n * ‖u‖ ^ l) / (cq * cd₁ * cd₂ * cq * caq) *
            ‖γ (n + l + k)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C * (‖u‖ ^ l * ‖γ (n + l + k)‖) := by simp only [C]; ring
  have hG_summ : Summable (fun p : ℕ × ℕ => ‖u‖ ^ p.1 * ‖γ (n + p.1 + p.2)‖) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (pow_nonneg (norm_nonneg u) p.1) (norm_nonneg _))]
    refine ⟨fun l => ?_, ?_⟩
    · have hsh : Summable (fun k : ℕ => ‖γ (n + l + k)‖) := by
        simpa [add_comm] using (summable_nat_add_iff (n + l)).mpr hγ_sum
      exact hsh.mul_left (‖u‖ ^ l)
    · have hgeom : Summable (fun l : ℕ => ‖u‖ ^ l * ∑' r : ℕ, ‖γ r‖) :=
        (summable_geometric_of_lt_one (norm_nonneg u) habs).mul_right _
      refine Summable.of_nonneg_of_le (fun l => tsum_nonneg fun k =>
        mul_nonneg (pow_nonneg (norm_nonneg u) l) (norm_nonneg _)) (fun l => ?_) hgeom
      dsimp only
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg u) l)
      have htail := hγ_sum.sum_add_tsum_nat_add (n + l)
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range (n + l), ‖γ i‖ :=
        Finset.sum_nonneg fun i _ => norm_nonneg _
      have hcomm : (∑' k : ℕ, ‖γ (n + l + k)‖) = ∑' k : ℕ, ‖γ (k + (n + l))‖ := by
        congr 1; funext k; rw [add_comm]
      linarith
  have hF_summ : Summable F :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _) hF_norm_le
      (hG_summ.mul_left C))
  -- Sum over `k` first to relate `∑' p, F p` to the target `HasSum`.
  have hrow : ∀ l : ℕ,
      HasSum (fun k : ℕ => F (l, k))
        (conjBaileyGamma q a ρ₁ ρ₂ γ (n + l) / (qPoch q q l * qPoch q (a * q) (2 * n + l))) := by
    intro l
    unfold conjBaileyGamma
    exact (hsumm_g (n + l)).hasSum.div_const (qPoch q q l * qPoch q (a * q) (2 * n + l))
  have hhas_target :
      HasSum (fun l : ℕ =>
        conjBaileyGamma q a ρ₁ ρ₂ γ (n + l) / (qPoch q q l * qPoch q (a * q) (2 * n + l)))
        (∑' p : ℕ × ℕ, F p) :=
    hF_summ.hasSum.prod_fiberwise hrow
  -- Reindex `ℕ × ℕ` by antidiagonals `e : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ`.
  let e : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨m, l⟩ => (l.1, m - l.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := by
        rintro ⟨m, ⟨l, hl⟩⟩
        dsimp only
        have hm : l + (m - l) = m := by omega
        exact Sigma.ext hm ((Fin.heq_ext_iff (congrArg (· + 1) hm)).mpr rfl)
      right_inv := by
        rintro ⟨l, k⟩
        simp }
  have hFe_has : HasSum (F ∘ e) (∑' p : ℕ × ℕ, F p) :=
    (e.hasSum_iff).mpr hF_summ.hasSum
  -- Evaluate each antidiagonal fiber sum via `q_saalschutz_shifted`.
  have hanti : ∀ m : ℕ,
      HasSum (fun l : Fin (m + 1) => (F ∘ e) ⟨m, l⟩)
        ((qPoch q ρ₁ n * qPoch q ρ₂ n * u ^ n) /
          (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (γ (n + m) / (qPoch q q m * qPoch q (a * q) (2 * n + m)))) := by
    intro m
    have heq :
        ∑ l : Fin (m + 1), (F ∘ e) ⟨m, l⟩ =
        (qPoch q ρ₁ n * qPoch q ρ₂ n * u ^ n) /
          (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (γ (n + m) / (qPoch q q m * qPoch q (a * q) (2 * n + m))) := by
      change ∑ l : Fin (m + 1), F (l.1, m - l.1) = _
      rw [Fin.sum_univ_eq_sum_range (fun l => F (l, m - l))]
      have hrewrite :
          ∑ l ∈ Finset.range (m + 1), F (l, m - l) =
          (∑ l ∈ Finset.range (m + 1),
            (qPoch q ρ₁ (n + l) * qPoch q ρ₂ (n + l) * qPoch q u (m - l) * u ^ (n + l)) /
              (qPoch q q l * qPoch q q (m - l) * qPoch q (a * q) (2 * n + l) *
                qPoch q (a * q / ρ₁) (n + m) * qPoch q (a * q / ρ₂) (n + m))) * γ (n + m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hadd : n + l + (m - l) = n + m := by omega
        simp only [F, hadd]
        ring
      rw [hrewrite, q_saalschutz_shifted hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ n m]
      ring
    rw [← heq]
    exact hasSum_fintype _
  have hdiag :
      HasSum (fun m : ℕ =>
        (qPoch q ρ₁ n * qPoch q ρ₂ n * u ^ n) /
          (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (γ (n + m) / (qPoch q q m * qPoch q (a * q) (2 * n + m))))
        (∑' p : ℕ × ℕ, F p) :=
    hFe_has.sigma hanti
  have hdiag_val :
      HasSum (fun m : ℕ =>
        (qPoch q ρ₁ n * qPoch q ρ₂ n * u ^ n) /
          (qPoch q (a * q / ρ₁) n * qPoch q (a * q / ρ₂) n) *
          (γ (n + m) / (qPoch q q m * qPoch q (a * q) (2 * n + m))))
        (conjBaileyDelta q a ρ₁ ρ₂ δ n) :=
    (hγδ n).mul_left _
  have hsum_eq : ∑' p : ℕ × ℕ, F p = conjBaileyDelta q a ρ₁ ρ₂ δ n :=
    hdiag.unique hdiag_val
  rwa [hsum_eq] at hhas_target

end Analytic

end OMA.S_mo_226216.Proof

theorem OMA.solution : type_of% @OMA.S_mo_226216.main := by
  constructor
  · intro q a ρ₁ ρ₂ hq0 hq1 hρ₁ hρ₂ habs haq hd₁ hd₂ γ δ hγδ
    exact OMA.S_mo_226216.Proof.analytic_conj_bailey_lemma
      q a ρ₁ ρ₂ hq0 hq1 hρ₁ hρ₂ habs haq hd₁ hd₂ γ δ hγδ
  · intro K _ q a ρ₁ ρ₂ hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ N α β γ δ hαβ hγδ
    have hconj := OMA.S_mo_226216.Proof.bounded_conj_bailey_lemma
      hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ N hγδ
    have hbailey := OMA.S_mo_226216.Proof.bailey_lemma
      hq0 hρ₁ hρ₂ hqq haq hd₁ hd₂ hαβ
    refine ⟨hconj, hbailey, ?_, ?_, ?_⟩
    · refine Finset.sum_congr rfl fun n _ => ?_
      unfold OMA.S_mo_226216.conjBaileyDelta OMA.S_mo_226216.baileyAlpha
      ring
    · exact OMA.S_mo_226216.Proof.bailey_duality hbailey hγδ
    · exact OMA.S_mo_226216.Proof.bailey_beta_gamma_duality β γ
