import OMAReductions.R_arxiv_2610_01216_R2
import Mathlib

open Matrix BigOperators Filter OMA.S_arxiv_2610_01216 OMA.R_arxiv_2610_01216_R2
open scoped Kronecker Topology

namespace OMA_H1_Proof

section Poly2Z

def add1 : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: add1 xs ys

def neg1 : List ℤ → List ℤ
  | [] => []
  | x :: xs => (-x) :: neg1 xs

def scale1 (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: scale1 c xs

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => add1 (scale1 x ys) (0 :: mul1 xs ys)

def eval1 : List ℤ → ℝ → ℝ
  | [], _ => 0
  | x :: xs, b => (x : ℝ) + b * eval1 xs b

lemma eval1_add (xs ys : List ℤ) (b : ℝ) : eval1 (add1 xs ys) b = eval1 xs b + eval1 ys b := by
  induction xs generalizing ys with
  | nil => simp [add1, eval1]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add1, eval1]
    | cons y ys => simp [add1, eval1, ih]; ring

lemma eval1_neg (xs : List ℤ) (b : ℝ) : eval1 (neg1 xs) b = -eval1 xs b := by
  induction xs with
  | nil => simp [neg1, eval1]
  | cons x xs ih => simp [neg1, eval1, ih]; ring

lemma eval1_scale (c : ℤ) (xs : List ℤ) (b : ℝ) : eval1 (scale1 c xs) b = (c : ℝ) * eval1 xs b := by
  induction xs with
  | nil => simp [scale1, eval1]
  | cons x xs ih => simp [scale1, eval1, ih]; ring

lemma eval1_mul (xs ys : List ℤ) (b : ℝ) : eval1 (mul1 xs ys) b = eval1 xs b * eval1 ys b := by
  induction xs with
  | nil => simp [mul1, eval1]
  | cons x xs ih => simp [mul1, eval1_add, eval1_scale, eval1, ih]; ring

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add1 x y :: add2 xs ys

def neg2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | x :: xs => neg1 x :: neg2 xs

def sub2 (xs ys : List (List ℤ)) : List (List ℤ) := add2 xs (neg2 ys)

def scale2 (c : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | x :: xs => mul1 c x :: scale2 c xs

def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | x :: xs, ys => add2 (scale2 x ys) ([] :: mul2 xs ys)

def eval2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, a, b => eval1 row b + a * eval2 rows a b

lemma eval2_add (xs ys : List (List ℤ)) (a b : ℝ) :
    eval2 (add2 xs ys) a b = eval2 xs a b + eval2 ys a b := by
  induction xs generalizing ys with
  | nil => simp [add2, eval2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add2, eval2]
    | cons y ys => simp [add2, eval2, eval1_add, ih]; ring

lemma eval2_neg (xs : List (List ℤ)) (a b : ℝ) :
    eval2 (neg2 xs) a b = -eval2 xs a b := by
  induction xs with
  | nil => simp [neg2, eval2]
  | cons x xs ih => simp [neg2, eval2, eval1_neg, ih]; ring

lemma eval2_sub (xs ys : List (List ℤ)) (a b : ℝ) :
    eval2 (sub2 xs ys) a b = eval2 xs a b - eval2 ys a b := by
  rw [sub2, eval2_add, eval2_neg, sub_eq_add_neg]

lemma eval2_scale (c : List ℤ) (xs : List (List ℤ)) (a b : ℝ) :
    eval2 (scale2 c xs) a b = eval1 c b * eval2 xs a b := by
  induction xs with
  | nil => simp [scale2, eval2]
  | cons x xs ih => simp [scale2, eval2, eval1_mul, ih]; ring

lemma eval2_mul (xs ys : List (List ℤ)) (a b : ℝ) :
    eval2 (mul2 xs ys) a b = eval2 xs a b * eval2 ys a b := by
  induction xs with
  | nil => simp [mul2, eval2]
  | cons x xs ih => simp [mul2, eval2_add, eval2_scale, eval2, eval1, ih]; ring

def sq2 (xs : List (List ℤ)) : List (List ℤ) := mul2 xs xs
def cube2 (xs : List (List ℤ)) : List (List ℤ) := mul2 xs (sq2 xs)
def const2 (c : ℤ) : List (List ℤ) := [[c]]

lemma eval2_sq (xs : List (List ℤ)) (a b : ℝ) : eval2 (sq2 xs) a b = (eval2 xs a b) ^ 2 := by
  rw [sq2, eval2_mul, sq]

lemma eval2_cube (xs : List (List ℤ)) (a b : ℝ) : eval2 (cube2 xs) a b = (eval2 xs a b) ^ 3 := by
  rw [cube2, eval2_mul, eval2_sq]; ring

lemma eval2_const (c : ℤ) (a b : ℝ) : eval2 (const2 c) a b = (c : ℝ) := by
  simp [const2, eval2, eval1]

def coeff1 (xs : List ℤ) (l : ℕ) : ℤ := xs.getD l 0
def coeff2 (ps : List (List ℤ)) (k l : ℕ) : ℤ := coeff1 (ps.getD k []) l

lemma eval1_eq_sum (xs : List ℤ) (d : ℕ) (hd : xs.length ≤ d + 1) (b : ℝ) :
    eval1 xs b = ∑ l ∈ Finset.range (d + 1), (coeff1 xs l : ℝ) * b ^ l := by
  induction xs generalizing d with
  | nil => simp [eval1, coeff1]
  | cons x xs ih =>
    cases d with
    | zero =>
      simp only [List.length_cons, Nat.zero_add] at hd
      have hlen : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hlen
      simp [eval1, coeff1]
    | succ d' =>
      rw [eval1, ih d' (by simp only [List.length_cons] at hd; omega)]
      symm
      rw [Finset.sum_range_succ']
      simp only [coeff1, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one,
        pow_succ', Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring

lemma eval2_eq_sum (ps : List (List ℤ)) (da db : ℕ)
    (hda : ps.length ≤ da + 1) (hdb : ∀ row ∈ ps, row.length ≤ db + 1) (a b : ℝ) :
    eval2 ps a b = ∑ k ∈ Finset.range (da + 1), ∑ l ∈ Finset.range (db + 1),
      (coeff2 ps k l : ℝ) * a ^ k * b ^ l := by
  induction ps generalizing da with
  | nil => simp [eval2, coeff2, coeff1]
  | cons row rows ih =>
    have hrow : row.length ≤ db + 1 := hdb row (by simp)
    have hrows : ∀ r ∈ rows, r.length ≤ db + 1 := fun r hr => hdb r (by simp [hr])
    cases da with
    | zero =>
      simp only [List.length_cons, Nat.zero_add] at hda
      have hlen : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hlen
      simp [eval2, eval1_eq_sum row db hrow, coeff2]
    | succ da' =>
      rw [eval2, eval1_eq_sum row db hrow,
        ih da' (by simp only [List.length_cons] at hda; omega) hrows]
      symm
      rw [Finset.sum_range_succ']
      simp only [coeff2, List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one,
        pow_succ', Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma bern_expand_1d (d : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range (d + 1), f k * t ^ k =
      ∑ i ∈ Finset.range (d + 1),
        (∑ k ∈ Finset.range (i + 1), f k * (Nat.choose (d - k) (i - k) : ℝ)) *
          t ^ i * (1 - t) ^ (d - i) := by
  have h1 : ∀ k ∈ Finset.range (d + 1),
      f k * t ^ k = ∑ m ∈ Finset.range (d - k + 1),
        f k * (Nat.choose (d - k) m : ℝ) * t ^ (k + m) * (1 - t) ^ (d - k - m) := by
    intro k _
    have hbin : (t + (1 - t)) ^ (d - k) =
        ∑ m ∈ Finset.range (d - k + 1),
          t ^ m * (1 - t) ^ (d - k - m) * (Nat.choose (d - k) m : ℝ) := by
      rw [add_pow]
    have h1' : (t + (1 - t)) ^ (d - k) = 1 := by ring_nf
    calc f k * t ^ k = f k * t ^ k * (t + (1 - t)) ^ (d - k) := by rw [h1', mul_one]
      _ = f k * t ^ k * ∑ m ∈ Finset.range (d - k + 1),
            t ^ m * (1 - t) ^ (d - k - m) * (Nat.choose (d - k) m : ℝ) := by rw [hbin]
      _ = ∑ m ∈ Finset.range (d - k + 1),
            f k * (Nat.choose (d - k) m : ℝ) * t ^ (k + m) * (1 - t) ^ (d - k - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_add]; ring
  rw [Finset.sum_congr rfl h1]
  have hswap :
      ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d - k + 1),
        f k * (Nat.choose (d - k) m : ℝ) * t ^ (k + m) * (1 - t) ^ (d - k - m) =
      ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (i + 1),
        f k * (Nat.choose (d - k) (i - k) : ℝ) * t ^ i * (1 - t) ^ (d - i) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨k1, m1⟩ _ ⟨k2, m2⟩ _ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hsum, hk⟩ := heq
      have hk' : k1 = k2 := by simpa using hk
      subst hk'
      have hm' : m1 = m2 := by omega
      subst hm'
      rfl
    · intro ⟨i, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨k, i - k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext
        · simp; omega
        · simp
    · intro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have h1 : k + m - k = m := by omega
      have h2 : d - (k + m) = d - k - m := by omega
      simp [h1, h2]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

def bernCoeff (da db : ℕ) (ps : List (List ℤ)) (i j : ℕ) : ℤ :=
  (List.range (i + 1)).foldl (fun acc k =>
    acc + (List.range (j + 1)).foldl (fun acc2 l =>
      acc2 + coeff2 ps k l * (Nat.choose (da - k) (i - k) : ℤ) *
        (Nat.choose (db - l) (j - l) : ℤ)) 0) 0

lemma foldl_add_range (n : ℕ) (g : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc k => acc + g k) init = init + ∑ k ∈ Finset.range n, g k := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    ring

lemma bernCoeff_eq_sum (da db : ℕ) (ps : List (List ℤ)) (i j : ℕ) :
    (bernCoeff da db ps i j : ℝ) =
      ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        (coeff2 ps k l : ℝ) * (Nat.choose (da - k) (i - k) : ℝ) *
          (Nat.choose (db - l) (j - l) : ℝ) := by
  unfold bernCoeff
  rw [foldl_add_range, zero_add]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [foldl_add_range, zero_add]
  push_cast
  rfl

def degOk (da db : ℕ) (ps : List (List ℤ)) : Bool :=
  ps.length ≤ da + 1 && ps.all (fun row => row.length ≤ db + 1)

def bernAllPos (da db : ℕ) (ps : List (List ℤ)) : Bool :=
  degOk da db ps &&
  (List.range (da + 1)).all (fun i =>
    (List.range (db + 1)).all (fun j => 0 < bernCoeff da db ps i j))

lemma exists_bern_term_pos (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ i ∈ Finset.range (d + 1), 0 < t ^ i * (1 - t) ^ (d - i) := by
  by_cases h : t = 0
  · refine ⟨0, by simp, ?_⟩
    subst h; norm_num
  · refine ⟨d, by simp, ?_⟩
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    simp [pow_pos htpos]

theorem eval2_pos_of_bernAllPos {da db : ℕ} {ps : List (List ℤ)}
    (h : bernAllPos da db ps = true) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 < eval2 ps a b := by
  simp only [bernAllPos, degOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hda, hdb⟩, hpos⟩ := h
  rw [eval2_eq_sum ps da db hda (fun r hr => hdb r hr)]
  have h1 : ∑ k ∈ Finset.range (da + 1), ∑ l ∈ Finset.range (db + 1),
        (coeff2 ps k l : ℝ) * a ^ k * b ^ l =
      ∑ k ∈ Finset.range (da + 1),
        (∑ l ∈ Finset.range (db + 1), (coeff2 ps k l : ℝ) * b ^ l) * a ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [h1, bern_expand_1d da]
  have h2 : ∀ i ∈ Finset.range (da + 1),
      (∑ k ∈ Finset.range (i + 1),
          (∑ l ∈ Finset.range (db + 1), (coeff2 ps k l : ℝ) * b ^ l) *
            (Nat.choose (da - k) (i - k) : ℝ)) * a ^ i * (1 - a) ^ (da - i) =
      ∑ j ∈ Finset.range (db + 1),
        (bernCoeff da db ps i j : ℝ) * a ^ i * (1 - a) ^ (da - i) * b ^ j * (1 - b) ^ (db - j) := by
    intro i _
    have hinner : ∑ k ∈ Finset.range (i + 1),
        (∑ l ∈ Finset.range (db + 1), (coeff2 ps k l : ℝ) * b ^ l) *
          (Nat.choose (da - k) (i - k) : ℝ) =
        ∑ l ∈ Finset.range (db + 1),
          (∑ k ∈ Finset.range (i + 1),
            (coeff2 ps k l : ℝ) * (Nat.choose (da - k) (i - k) : ℝ)) * b ^ l := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hinner, bern_expand_1d db]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bernCoeff_eq_sum]
    have hcomm : ∑ k ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
        (coeff2 ps k l : ℝ) * (Nat.choose (da - k) (i - k) : ℝ) *
          (Nat.choose (db - l) (j - l) : ℝ) =
        ∑ l ∈ Finset.range (j + 1),
          (∑ k ∈ Finset.range (i + 1),
            (coeff2 ps k l : ℝ) * (Nat.choose (da - k) (i - k) : ℝ)) *
          (Nat.choose (db - l) (j - l) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    rw [hcomm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl h2]
  have ha' : 0 ≤ 1 - a := by linarith
  have hb' : 0 ≤ 1 - b := by linarith
  obtain ⟨i0, hi0, hia⟩ := exists_bern_term_pos da ha0 ha1
  obtain ⟨j0, hj0, hjb⟩ := exists_bern_term_pos db hb0 hb1
  have hterm_nonneg : ∀ i ∈ Finset.range (da + 1), ∀ j ∈ Finset.range (db + 1),
      0 ≤ (bernCoeff da db ps i j : ℝ) * a ^ i * (1 - a) ^ (da - i) *
        b ^ j * (1 - b) ^ (db - j) := by
    intro i hi j hj
    have hc : (0 : ℝ) < (bernCoeff da db ps i j : ℝ) := by
      exact_mod_cast hpos i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    positivity
  have hrow_nonneg : ∀ i ∈ Finset.range (da + 1),
      0 ≤ ∑ j ∈ Finset.range (db + 1),
        (bernCoeff da db ps i j : ℝ) * a ^ i * (1 - a) ^ (da - i) *
          b ^ j * (1 - b) ^ (db - j) := fun i hi =>
    Finset.sum_nonneg (fun j hj => hterm_nonneg i hi j hj)
  have hterm_pos : 0 < (bernCoeff da db ps i0 j0 : ℝ) * a ^ i0 * (1 - a) ^ (da - i0) *
      b ^ j0 * (1 - b) ^ (db - j0) := by
    have hc : (0 : ℝ) < (bernCoeff da db ps i0 j0 : ℝ) := by
      exact_mod_cast hpos i0 (Finset.mem_range.mp hi0) j0 (Finset.mem_range.mp hj0)
    have hmul : 0 < (a ^ i0 * (1 - a) ^ (da - i0)) * (b ^ j0 * (1 - b) ^ (db - j0)) :=
      mul_pos hia hjb
    have hprod : 0 < (bernCoeff da db ps i0 j0 : ℝ) *
        ((a ^ i0 * (1 - a) ^ (da - i0)) * (b ^ j0 * (1 - b) ^ (db - j0))) :=
      mul_pos hc hmul
    linarith [show (bernCoeff da db ps i0 j0 : ℝ) *
        ((a ^ i0 * (1 - a) ^ (da - i0)) * (b ^ j0 * (1 - b) ^ (db - j0))) =
        (bernCoeff da db ps i0 j0 : ℝ) * a ^ i0 * (1 - a) ^ (da - i0) *
          b ^ j0 * (1 - b) ^ (db - j0) by ring]
  have hrow_pos : 0 < ∑ j ∈ Finset.range (db + 1),
      (bernCoeff da db ps i0 j : ℝ) * a ^ i0 * (1 - a) ^ (da - i0) *
        b ^ j * (1 - b) ^ (db - j) :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun j hj => hterm_nonneg i0 hi0 j hj) hj0)
  exact lt_of_lt_of_le hrow_pos (Finset.single_le_sum hrow_nonneg hi0)

end Poly2Z

section RectHelpers

noncomputable def phi (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2
noncomputable def psi (y : ℝ) : ℝ := 2 * Real.cos (Real.arccos (-y) / 3)

lemma psi_spec {y : ℝ} (lo : -1 ≤ y) (hi : y ≤ 1) :
    1 ≤ psi y ∧ psi y ≤ 2 ∧ phi (psi y) = y := by
  let z := Real.arccos (-y) / 3
  have hz : 0 ≤ z := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hz' : z ≤ Real.pi / 3 := by dsimp [z]; linarith [Real.arccos_le_pi (-y)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hz
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hz'
  rw [Real.cos_pi_div_three] at hcos
  refine ⟨by dsimp [psi, z] at *; linarith, by dsimp [psi, z]; linarith [Real.cos_le_one z], ?_⟩
  have h := Real.cos_three_mul z
  rw [show 3 * z = Real.arccos (-y) by dsimp [z]; ring,
    Real.cos_arccos (by linarith) (by linarith)] at h
  dsimp [phi, psi, z] at *
  nlinarith

lemma phi_order {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : phi a < phi b) : b < a := by
  by_contra! hab
  have mm {y z : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) : 1 ≤ y * z := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ y * z := mul_le_mul hy hz (by norm_num) (by linarith)
  have prod := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ a * a + a * b + b * b - 3 by linarith [mm ha ha, mm ha hb, mm hb hb])
  unfold phi at h
  nlinarith only [prod, h]

lemma phi_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : phi b ≤ phi a := by
  have h : 0 ≤ (b - a) * (b * b + a * b + a * a - 3) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ b - 1 by linarith) (show 0 ≤ b + 1 by linarith),
      mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ b by linarith),
      mul_nonneg (show 0 ≤ a - 1 by linarith) (show 0 ≤ a + 1 by linarith)]
  unfold phi
  nlinarith only [h]

lemma psi_gt_of_phi {y pE : ℝ} (lo : -1 ≤ y) (hi : y ≤ 1) (hpE : 1 ≤ pE) (h : y < phi pE) :
    pE < psi y := by
  have hs := psi_spec lo hi
  exact phi_order hs.1 hpE (by rw [hs.2.2]; exact h)

lemma psi_lt_of_phi {y pE : ℝ} (lo : -1 ≤ y) (hi : y ≤ 1) (hpE : 1 ≤ pE) (h : phi pE < y) :
    psi y < pE := by
  have hs := psi_spec lo hi
  exact phi_order hpE hs.1 (by rw [hs.2.2]; exact h)

lemma psi_hasDerivAt {v : ℝ} (lo : -1 < v) (hi : v < 1) :
    HasDerivAt psi (2 / (3 - 3 * (psi v) ^ 2)) v := by
  have hsmooth : ContDiffAt ℝ 1 psi v := by
    have h := Real.contDiffAt_arccos (n := 1) (x := -v) (by linarith) (by linarith)
    unfold psi
    fun_prop (disch := first | assumption | linarith)
  have hb : HasDerivAt psi (deriv psi v) v :=
    (hsmooth.differentiableAt (by norm_num)).hasDerivAt
  have hphi : HasDerivAt phi ((3 - 3 * (psi v) ^ 2) / 2) (psi v) := by
    have h1 := (((hasDerivAt_id (psi v)).const_mul 3).sub ((hasDerivAt_id (psi v)).pow 3)).div_const 2
    exact h1.congr_deriv (by norm_num)
  have comp := hphi.comp v hb
  have localId : (fun y => phi (psi y)) =ᶠ[𝓝 v] id := by
    filter_upwards [lt_mem_nhds lo, gt_mem_nhds hi] with y yl yu
    exact (psi_spec yl.le yu.le).2.2
  have hval : (3 - 3 * (psi v) ^ 2) / 2 * deriv psi v = 1 :=
    (comp.congr_of_eventuallyEq localId.symm).unique (hasDerivAt_id v)
  have hp1 : 1 < psi v := by
    have h1 : phi (psi v) < phi 1 := by
      rw [(psi_spec lo.le hi.le).2.2]
      norm_num [phi]; linarith
    exact phi_order (psi_spec lo.le hi.le).1 le_rfl h1
  have hne : 3 - 3 * (psi v) ^ 2 ≠ 0 := by nlinarith
  have hd : deriv psi v = 2 / (3 - 3 * (psi v) ^ 2) := by
    rw [eq_div_iff hne]
    linarith
  rwa [hd] at hb

set_option maxHeartbeats 4000000 in
lemma rect_matrix {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x y lam t d p s r u v w : ℝ}
    (hmx : ((m : ℝ) - 1) * x = 1) (hny : ((n : ℝ) - 1) * y = 1)
    (hlam : lam = ((n : ℝ) - 1) * x)
    (hu : (1 + x) * u = (1 - x * y - x * d) / 2 + t)
    (hv : (1 + y) * v = (1 - x * y - x * d) / 2 - t)
    (hw : w = -x * u - y * v - x * y)
    (hpc : u = (3 * p - p ^ 3) / 2) (hsc : v = (3 * s - s ^ 3) / 2) (hrc : w = (3 * r - r ^ 3) / 2)
    (hp : 1 < p) (hs : 1 < s) (hpr : p < r) (hsr : s < r) (hr : r < 2)
    (hd : 0 < d) (hD : (1 - p - s + r) ≠ 0)
    (hBR : x * (1 - p - s + r) + (lam + x) * (p - r) ≠ 0)
    (hBC : x * (1 - p - s + r) + (1 + x) * (s - r) ≠ 0)
    (hR : ((1 - p - s + r)) ^ 2 * (x ^ 2 * d + (lam + x) * (u - w)) /
      (x * (1 - p - s + r) + (lam + x) * (p - r)) ^ 2 = d)
    (hC : ((1 - p - s + r)) ^ 2 * (x ^ 2 * d + (1 + x) * (v - w)) /
      (x * (1 - p - s + r) + (1 + x) * (s - r)) ^ 2 = d) :
    ∃ T : ShapeMatrix (m * n - 1), HasRegularMorley T ∧ NoReflection T := by
  classical
  let center (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
    (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)
  have center_apply (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
      ((center ι).mulVec v) i = v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j := by
    dsimp only [center]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change v i - (∑ j, (Fintype.card ι : ℝ)⁻¹ * v j) = _
    rw [Finset.mul_sum]
  have center_ker (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      (center ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ j, v j, ?_⟩
      funext i
      have hi := congrFun hv i
      rw [center_apply] at hi
      simpa using (sub_eq_zero.mp hi).symm
    · rintro ⟨c, rfl⟩
      funext i
      rw [center_apply]
      have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul, hc]
  have center_rank (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      (center ι).rank = Fintype.card ι - 1 := by
    have H := (center ι).mulVecLin.finrank_range_add_finrank_ker
    rw [center_ker, finrank_span_singleton (by exact one_ne_zero),
      Module.finrank_fintype_fun_eq_card] at H
    change Module.finrank ℝ (LinearMap.range _) = _
    omega
  have center_symm {ι : Type} [Fintype ι] [DecidableEq ι] :
      (center ι).conjTranspose = center ι := by
    ext i j
    simp [center, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have center_idem {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      center ι * center ι = center ι := by
    let A : Matrix ι ι ℝ := Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hA : A * A = A := by
      ext i j
      rw [Matrix.mul_apply]
      simp [A, nsmul_eq_mul, hc]
    change (1 - A) * (1 - A) = 1 - A
    rw [sub_mul, mul_sub A, one_mul, mul_one, hA, sub_self, sub_zero]
  have center_psd {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      (center ι).PosSemidef := by
    simpa only [center_symm, center_idem] using
      Matrix.posSemidef_conjTranspose_mul_self (center ι)
  have gram_psd_rank {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {K H : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
      (hsym : K.conjTranspose = K) (hdet : K.det ≠ 0)
      (hgram : H = c • (K * center ι * K)) :
      H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
    rw [hgram]
    constructor
    · have h := (center_psd (ι := ι)).conjTranspose_mul_mul_same K
      rw [hsym] at h
      exact h.smul hc.le
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero hc.ne'),
          Matrix.rank_mul_eq_left_of_det_ne_zero K _ hdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero K _ hdet,
          center_rank]
  let avg (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun _ _ => (q : ℝ)⁻¹
  let dev (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := 1 - avg q
  let spectral (m n : ℕ) (a b c d : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    a • (avg m ⊗ₖ avg n) + b • (dev m ⊗ₖ avg n) +
      c • (avg m ⊗ₖ dev n) + d • (dev m ⊗ₖ dev n)
  have avg_sq (q : ℕ) [NeZero q] : avg q * avg q = avg q := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    ext i j; rw [Matrix.mul_apply]; simp [avg, nsmul_eq_mul, hq]
  have avg_dev (q : ℕ) [NeZero q] : avg q * dev q = 0 := by
    dsimp only [dev]; rw [mul_sub, mul_one, avg_sq, sub_self]
  have dev_avg (q : ℕ) [NeZero q] : dev q * avg q = 0 := by
    dsimp only [dev]; rw [sub_mul, one_mul, avg_sq, sub_self]
  have dev_sq (q : ℕ) [NeZero q] : dev q * dev q = dev q := by
    dsimp only [dev]; rw [sub_mul, one_mul, mul_sub, mul_one, avg_sq, sub_self, sub_zero]
  have spectral_mul (m n : ℕ) [NeZero m] [NeZero n] (a b c d e f g h : ℝ) :
      spectral m n a b c d * spectral m n e f g h =
        spectral m n (a * e) (b * f) (c * g) (d * h) := by
    simp only [spectral, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.mul_kronecker_mul, avg_sq, avg_dev, dev_avg, dev_sq,
      Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, zero_add, add_zero]
    rw [mul_comm e a, mul_comm f b, mul_comm g c, mul_comm h d]
  have spectral_smul (m n : ℕ) (z a b c d : ℝ) :
      z • spectral m n a b c d = spectral m n (z * a) (z * b) (z * c) (z * d) := by
    simp only [spectral, smul_add, smul_smul]
  have spectral_one (m n : ℕ) : spectral m n 1 1 1 1 = 1 := by
    calc
      _ = (avg m + dev m) ⊗ₖ (avg n + dev n) := by
        simp only [spectral, one_smul, Matrix.add_kronecker, Matrix.kronecker_add]; abel
      _ = 1 := by
        have ha (q : ℕ) : avg q + dev q = 1 := by unfold dev; abel
        rw [ha m, ha n, Matrix.one_kronecker_one]
  have spectral_det_ne_zero (m n : ℕ) [NeZero m] [NeZero n] {a b c d : ℝ}
      (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      (spectral m n a b c d).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := spectral m n a⁻¹ b⁻¹ c⁻¹ d⁻¹)
    simp [spectral_mul, ha, hb, hc, hd, spectral_one]
  let entry {m n : ℕ} (p s r : ℝ) (i j : Fin m × Fin n) : ℝ :=
    if i = j then 1 else if i.1 = j.1 then p else if i.2 = j.2 then s else r
  let rectMatrix (m n : ℕ) (p s r : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    Matrix.of (entry p s r)
  let eigConstant (m n : ℕ) (p s r : ℝ) : ℝ :=
    1 + ((n : ℝ) - 1) * p + ((m : ℝ) - 1) * s + ((m : ℝ) - 1) * ((n : ℝ) - 1) * r
  let eigTensor (p s r : ℝ) : ℝ := 1 - p - s + r
  let eigRow (n : ℕ) (p s r : ℝ) : ℝ := eigTensor p s r + n * (p - r)
  let eigColumn (m : ℕ) (p s r : ℝ) : ℝ := eigTensor p s r + m * (s - r)
  have spEntry (m n : ℕ) (a b c d : ℝ) (i k : Fin m) (j l : Fin n) :
      spectral m n a b c d (i, j) (k, l) =
        let x := (m : ℝ)⁻¹
        let y := (n : ℝ)⁻¹
        let u := (if i = k then (1 : ℝ) else 0) - x
        let v := (if j = l then (1 : ℝ) else 0) - y
        a * (x * y) + b * (u * y) + c * (x * v) + d * (u * v) := by rfl
  have entry_spectral {m n : ℕ} [NeZero m] [NeZero n] (p s r : ℝ) :
      rectMatrix m n p s r =
        spectral m n (eigConstant m n p s r) (eigRow n p s r)
          (eigColumn m p s r) (eigTensor p s r) := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [spEntry]
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [rectMatrix, entry, eigConstant, eigRow, eigColumn, eigTensor, hi, hj] <;>
      field_simp [hm, hn] <;> ring
  have center_spectral (m n : ℕ) [NeZero m] [NeZero n] :
      center (Fin m × Fin n) = spectral m n 0 1 1 1 := by
    have h : spectral m n 0 1 1 1 = spectral m n 1 1 1 1 - (avg m ⊗ₖ avg n) := by
      simp only [spectral, zero_smul, one_smul, zero_add]; abel
    rw [h, spectral_one]
    dsimp only [center]
    congr 1
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [avg, Fintype.card_prod, mul_comm]; rfl
  have centered_gram {m n : ℕ} [NeZero m] [NeZero n] {p s r u v w L : ℝ}
      (h0 : eigConstant m n u v w = 0)
      (hR : eigRow n u v w = L * (eigRow n p s r) ^ 2)
      (hC : eigColumn m u v w = L * (eigColumn m p s r) ^ 2)
      (hT : eigTensor u v w = L * (eigTensor p s r) ^ 2) :
      rectMatrix m n u v w =
        L • (rectMatrix m n p s r * center (Fin m × Fin n) * rectMatrix m n p s r) := by
    rw [entry_spectral u v w, entry_spectral p s r, center_spectral,
      spectral_mul, spectral_mul, spectral_smul, h0, hR, hC, hT]
    simp [pow_two]
  have rectangle_det_ne_zero {m n : ℕ} [NeZero m] [NeZero n] {p s r : ℝ}
      (h0 : eigConstant m n p s r ≠ 0) (hR : eigRow n p s r ≠ 0)
      (hC : eigColumn m p s r ≠ 0) (hT : eigTensor p s r ≠ 0) :
      (rectMatrix m n p s r).det ≠ 0 := by
    rw [entry_spectral]
    exact spectral_det_ne_zero m n h0 hR hC hT
  have mean_mulVec_one {m n : ℕ} [NeZero m] [NeZero n] :
      (spectral m n 1 0 0 0) *ᵥ (1 : (Fin m × Fin n) → ℝ) = 1 := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    funext i
    change (∑ j, spectral m n 1 0 0 0 i j * 1) = 1
    simp only [spectral, zero_smul, add_zero, one_smul, mul_one]
    change (∑ _ : (Fin m × Fin n), (m : ℝ)⁻¹ * (n : ℝ)⁻¹) = 1
    simp [Fintype.card_prod, nsmul_eq_mul]
    field_simp
  have ones_kernel {m n : ℕ} [NeZero m] [NeZero n] {u v w : ℝ}
      (h0 : eigConstant m n u v w = 0) :
      rectMatrix m n u v w *ᵥ (1 : (Fin m × Fin n) → ℝ) = 0 := by
    rw [entry_spectral, h0]
    conv_lhs => rw [← mean_mulVec_one (m := m) (n := n)]
    rw [Matrix.mulVec_mulVec, spectral_mul]
    simp [spectral]
  have spare {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
      ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    have h : ∃ j : ℕ, j < 3 ∧ j ≠ a.val ∧ j ≠ b.val := by
      by_cases h₀ : 0 ≠ a.val ∧ 0 ≠ b.val
      · exact ⟨0, by decide, h₀⟩
      by_cases h₁ : 1 ≠ a.val ∧ 1 ≠ b.val
      · exact ⟨1, by decide, h₁⟩
      exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨j, hj, ha, hb⟩ := h
    exact ⟨⟨j, by omega⟩, fun e => ha (congrArg Fin.val e), fun e => hb (congrArg Fin.val e)⟩
  have distinguish {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {p s r : ℝ}
      (hpr : p ≠ r) (hsr : s ≠ r) (i j : Fin m × Fin n) (hij : i ≠ j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ entry p s r i k ≠ entry p s r j k := by
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    by_cases hac : a = c
    · subst c
      have hbd : b ≠ d := fun e => hij (by rw [e])
      obtain ⟨z, hza, _⟩ := spare hm a a
      refine ⟨(z, b), ?_, ?_, ?_⟩
      · simp [hza]
      · simp [hza]
      · simpa [entry, Ne.symm hza, Ne.symm hbd] using hsr
    · obtain ⟨z, hzb, hzd⟩ := spare hn b d
      refine ⟨(a, z), ?_, ?_, ?_⟩
      · simp [hzb]
      · simp [hac]
      · simpa [entry, Ne.symm hzb, Ne.symm hzd, Ne.symm hac] using hpr
  let ScalarConditions (m n : ℕ) (p s r u v w L : ℝ) : Prop :=
    1 < p ∧ 1 < s ∧ p < r ∧ s < r ∧ r < 2 ∧ 0 < L ∧
    u = (3 * p - p ^ 3) / 2 ∧ v = (3 * s - s ^ 3) / 2 ∧ w = (3 * r - r ^ 3) / 2 ∧
    eigRow n p s r ≠ 0 ∧ eigColumn m p s r ≠ 0 ∧ eigTensor p s r ≠ 0 ∧
    eigConstant m n u v w = 0 ∧
    eigRow n u v w = L * (eigRow n p s r) ^ 2 ∧
    eigColumn m u v w = L * (eigColumn m p s r) ^ 2 ∧
    eigTensor u v w = L * (eigTensor p s r) ^ 2
  have of_spectral_conditions {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
      {p s r u v w L : ℝ} (h : ScalarConditions m n p s r u v w L) :
      ∃ T : ShapeMatrix (m * n - 1), HasRegularMorley T ∧ NoReflection T := by
    rcases h with ⟨h_p_gt, h_s_gt, h_p_lt, h_s_lt, h_r_lt, h_scale_pos, h_cubic_p, h_cubic_s,
      h_cubic_r, h_row_ne, h_column_ne, h_tensor_ne, h_constant_eq, h_row_eq, h_column_eq,
      h_tensor_eq⟩
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : 0 < (m : ℝ) - 1 := by linarith
    have hn' : 0 < (n : ℝ) - 1 := by linarith
    have hp0 : 0 < p := by linarith [h_p_gt]
    have hs0 : 0 < s := by linarith [h_s_gt]
    have hr0 : 0 < r := hp0.trans h_p_lt
    have hpos : 0 < eigConstant m n p s r := by unfold eigConstant; positivity
    have hdet := rectangle_det_ne_zero hpos.ne' h_row_ne h_column_ne h_tensor_ne
    have hgram := centered_gram h_constant_eq h_row_eq h_column_eq h_tensor_eq
    have hsym : (rectMatrix m n p s r).conjTranspose = rectMatrix m n p s r := by
      ext i j; simp [rectMatrix, Matrix.conjTranspose_apply, entry, eq_comm]
    obtain ⟨hpsd, hrank⟩ := gram_psd_rank h_scale_pos hsym hdet hgram
    have hsize : m * n - 1 + 1 = m * n := by
      have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
      omega
    let e : Fin (m * n - 1 + 1) ≃ (Fin m × Fin n) := (finCongr hsize).trans finProdFinEquiv.symm
    apply assemble_reindex e (rectMatrix m n p s r) (rectMatrix m n u v w)
      (center (Fin m × Fin n)) h_scale_pos
    · intro i j
      by_cases hdiag : i = j
      · subst j; norm_num [rectMatrix, entry]
      · by_cases hrow : i.1 = j.1 <;> by_cases hcol : i.2 = j.2 <;>
          simp [rectMatrix, entry, hdiag, hrow, hcol, h_cubic_p, h_cubic_s, h_cubic_r]
    · intro i j; simp [rectMatrix, entry, eq_comm]
    · intro i; simp [rectMatrix, entry]
    · intro i j hij
      by_cases hrow : i.1 = j.1 <;> by_cases hcol : i.2 = j.2 <;>
        simp [rectMatrix, entry, hij, hrow, hcol] <;> constructor <;>
        linarith [h_p_gt, h_s_gt, h_p_lt, h_s_lt, h_r_lt]
    · exact hpsd
    · simpa [Fintype.card_prod] using hrank
    · exact ones_kernel h_constant_eq
    · intro i j; simp [center, Matrix.one_apply]
    · exact hgram
    · intro i j hij
      obtain ⟨k, hki, hkj, hk⟩ :=
        distinguish hm hn h_p_lt.ne h_s_lt.ne (e i) (e j) (e.injective.ne hij)
      refine ⟨e.symm k, fun H => hki (by simpa using congrArg e H),
        fun H => hkj (by simpa using congrArg e H), ?_⟩
      simpa [rectMatrix] using hk
  have unscale {x d D H K : ℝ} (hx : x ≠ 0) (hD : D ≠ 0)
      (hK : x * K ≠ 0) (h : D ^ 2 * (x * H) / (x * K) ^ 2 = d) :
      H = (x * d / D ^ 2) * K ^ 2 := by
    have raw := (div_eq_iff (pow_ne_zero 2 hK)).mp h
    calc
      H = D ^ 2 * (x * H) / (x * D ^ 2) := by field_simp
      _ = d * (x * K) ^ 2 / (x * D ^ 2) := by rw [raw]
      _ = (x * d / D ^ 2) * K ^ 2 := by field_simp
  change eigTensor p s r ≠ 0 at hD
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m : ℝ) - 1 := by linarith
  have hx : 0 < x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hden.le h
    linarith
  have hxm : x * (m : ℝ) = 1 + x := by linarith only [hmx]
  have hxn : x * (n : ℝ) = lam + x := by rw [hlam]; ring
  have he : eigTensor u v w = x * d := by unfold eigTensor; rw [hw]; linarith only [hu, hv]
  have h0 : eigConstant m n u v w = 0 := by
    unfold eigConstant; rw [hw]
    calc
      _ = 1 + ((n : ℝ) - 1) * u + ((m : ℝ) - 1) * v
          - (((m : ℝ) - 1) * x) * ((n : ℝ) - 1) * u
          - (((n : ℝ) - 1) * y) * ((m : ℝ) - 1) * v
          - (((m : ℝ) - 1) * x) * (((n : ℝ) - 1) * y) := by ring
      _ = 0 := by rw [hmx, hny]; ring
  have scaledR (a b c : ℝ) : x * eigRow n a b c = x * eigTensor a b c + (lam + x) * (a - c) := by
    unfold eigRow; rw [mul_add, ← mul_assoc, hxn]
  have scaledC (a b c : ℝ) : x * eigColumn m a b c = x * eigTensor a b c + (1 + x) * (b - c) := by
    unfold eigColumn; rw [mul_add, ← mul_assoc, hxm]
  have hR0 : x * eigRow n p s r ≠ 0 := by rwa [scaledR]
  have hC0 : x * eigColumn m p s r ≠ 0 := by rwa [scaledC]
  have hdig : x * eigTensor u v w = x ^ 2 * d := by rw [he]; ring
  have hrEq : x * eigRow n u v w = x ^ 2 * d + (lam + x) * (u - w) := by rw [scaledR, hdig]
  have hcEq : x * eigColumn m u v w = x ^ 2 * d + (1 + x) * (v - w) := by rw [scaledC, hdig]
  rw [← hrEq, ← scaledR p s r] at hR
  rw [← hcEq, ← scaledC p s r] at hC
  apply of_spectral_conditions hm hn (p := p) (s := s) (r := r) (u := u) (v := v) (w := w)
    (L := x * d / (eigTensor p s r) ^ 2)
  refine ⟨hp, hs, hpr, hsr, hr, div_pos (mul_pos hx hd) (sq_pos_of_ne_zero hD),
    hpc, hsc, hrc, right_ne_zero_of_mul hR0, right_ne_zero_of_mul hC0, hD, h0,
    unscale hx.ne' hD hR0 hR, unscale hx.ne' hD hC0 hC, ?_⟩
  rw [he]; field_simp

end RectHelpers

section RectGeSeven

-- Functions on consecutive rectangles: y = x/(1+x), lam = 1+x.
noncomputable def rY (x : ℝ) : ℝ := x / (1 + x)
noncomputable def rU (x t d : ℝ) : ℝ := ((1 - x * rY x - x * d) / 2 + t) / (1 + x)
noncomputable def rV (x t d : ℝ) : ℝ := ((1 - x * rY x - x * d) / 2 - t) / (1 + rY x)
noncomputable def rW (x t d : ℝ) : ℝ := -x * rU x t d - rY x * rV x t d - x * rY x
noncomputable def rP (x t d : ℝ) : ℝ := psi (rU x t d)
noncomputable def rS (x t d : ℝ) : ℝ := psi (rV x t d)
noncomputable def rR (x t d : ℝ) : ℝ := psi (rW x t d)
noncomputable def rD (x t d : ℝ) : ℝ := 1 - rP x t d - rS x t d + rR x t d
noncomputable def rBR (x t d : ℝ) : ℝ := x * rD x t d + (1 + 2 * x) * (rP x t d - rR x t d)
noncomputable def rBC (x t d : ℝ) : ℝ := x * rD x t d + (1 + x) * (rS x t d - rR x t d)
noncomputable def rRow (x t d : ℝ) : ℝ :=
  (x ^ 2 * d + (1 + 2 * x) * (rU x t d - rW x t d)) / (rBR x t d) ^ 2
noncomputable def rCol (x t d : ℝ) : ℝ :=
  (x ^ 2 * d + (1 + x) * (rV x t d - rW x t d)) / (rBC x t d) ^ 2
noncomputable def rF1 (x t d : ℝ) : ℝ := rRow x t d - rCol x t d
noncomputable def rF2s (x t d : ℝ) : ℝ :=
  (rD x t d) ^ 2 * ((rRow x t d + rCol x t d) / 2) - d

noncomputable def tLo (x : ℝ) : ℝ := -(11 / 100 : ℝ) * x - 3 / 200
noncomputable def tHi (x : ℝ) : ℝ := -(11 / 100 : ℝ) * x + 3 / 200

lemma rBR_eq (x t d : ℝ) :
    rBR x t d = -(x * (rS x t d - 1) + (1 + x) * (rR x t d - rP x t d)) := by
  unfold rBR rD; ring

lemma rBC_eq (x t d : ℝ) :
    rBC x t d = -(x * (rP x t d - 1) + (rR x t d - rS x t d)) := by
  unfold rBC rD; ring

lemma rD_eq (x t d : ℝ) :
    rD x t d = -(rP x t d + rS x t d - 1 - rR x t d) := by
  unfold rD; ring

lemma box_ranges {x t d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6)
    (ht0 : tLo x ≤ t) (ht1 : t ≤ tHi x) (hd0 : 1 ≤ d) (hd1 : d ≤ 53 / 20) :
    (1 / 5 ≤ rU x t d ∧ rU x t d ≤ 52 / 100) ∧
    (23 / 100 ≤ rV x t d ∧ rV x t d ≤ 52 / 100) ∧
    (-19 / 100 ≤ rW x t d ∧ rW x t d ≤ 0) ∧
    (152 / 100 ≤ rP x t d ∧ rP x t d ≤ 1665 / 1000) ∧
    (152 / 100 ≤ rS x t d ∧ rS x t d ≤ 165 / 100) ∧
    (1732 / 1000 ≤ rR x t d ∧ rR x t d ≤ 18 / 10) ∧
    (8 / 100 ≤ rR x t d - rP x t d) ∧
    (95 / 1000 ≤ rR x t d - rS x t d) := by
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hy_nonneg : 0 ≤ rY x := div_nonneg hx0 h1x.le
  have hy_le_x : rY x ≤ x := by
    unfold rY; rw [div_le_iff₀ h1x]; nlinarith
  have hy_le : rY x ≤ 1 / 7 := by
    unfold rY; rw [div_le_iff₀ h1x]; linarith
  have h1y : 1 + rY x = (1 + 2 * x) / (1 + x) := by
    unfold rY; field_simp [h1x.ne']; ring
  have h1y_pos : 0 < 1 + rY x := by linarith
  have hu_lo : 1 / 5 ≤ rU x t d := by
    unfold rU; rw [le_div_iff₀ h1x]
    unfold tLo at ht0
    nlinarith [mul_le_mul_of_nonneg_left hy_le hx0, mul_le_mul_of_nonneg_left hd1 hx0]
  have hu_hi : rU x t d ≤ 52 / 100 := by
    unfold rU; rw [div_le_iff₀ h1x]
    unfold tHi at ht1
    nlinarith [mul_nonneg hx0 hy_nonneg, mul_le_mul_of_nonneg_left hd0 hx0]
  have hv_lo : 23 / 100 ≤ rV x t d := by
    unfold rV; rw [le_div_iff₀ h1y_pos]
    unfold tHi at ht1
    nlinarith [mul_le_mul_of_nonneg_left hy_le hx0, mul_le_mul_of_nonneg_left hd1 hx0]
  have hv_hi : rV x t d ≤ 52 / 100 := by
    unfold rV; rw [div_le_iff₀ h1y_pos]
    unfold tLo at ht0
    nlinarith [mul_nonneg hx0 hy_nonneg, mul_le_mul_of_nonneg_left hd0 hx0]
  have hw_hi : rW x t d ≤ 0 := by
    unfold rW
    nlinarith [mul_nonneg hx0 (show 0 ≤ rU x t d by linarith),
      mul_nonneg hy_nonneg (show 0 ≤ rV x t d by linarith),
      mul_nonneg hx0 hy_nonneg]
  have hw_lo : -19 / 100 ≤ rW x t d := by
    unfold rW
    nlinarith [mul_le_mul_of_nonneg_left hu_hi hx0,
      mul_le_mul_of_nonneg_left hv_hi hy_nonneg,
      mul_le_mul_of_nonneg_left hy_le hx0]
  have hp_lo : 152 / 100 ≤ rP x t d :=
    (psi_gt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hp_hi : rP x t d ≤ 1665 / 1000 :=
    (psi_lt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hs_lo : 152 / 100 ≤ rS x t d :=
    (psi_gt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hs_hi : rS x t d ≤ 165 / 100 :=
    (psi_lt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hr_lo : 1732 / 1000 ≤ rR x t d :=
    (psi_gt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hr_hi : rR x t d ≤ 18 / 10 :=
    (psi_lt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
  have hrps : 8 / 100 ≤ rR x t d - rP x t d ∧ 95 / 1000 ≤ rR x t d - rS x t d := by
    by_cases hmid : x ≤ 1 / 12
    · have hu_m : 32 / 100 ≤ rU x t d := by
        unfold rU; rw [le_div_iff₀ h1x]
        unfold tLo at ht0
        nlinarith [mul_le_mul_of_nonneg_left hy_le_x hx0, mul_le_mul_of_nonneg_left hd1 hx0]
      have hp_m : rP x t d ≤ 162 / 100 :=
        (psi_lt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
      have hv_m : 32 / 100 ≤ rV x t d := by
        unfold rV; rw [le_div_iff₀ h1y_pos]
        unfold tHi at ht1
        nlinarith [mul_le_mul_of_nonneg_left hy_le_x hx0, mul_le_mul_of_nonneg_left hd1 hx0]
      have hs_m : rS x t d ≤ 162 / 100 :=
        (psi_lt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
      exact ⟨by linarith, by linarith⟩
    · push Not at hmid
      have hy_m : 1 / 13 ≤ rY x := by
        unfold rY; rw [le_div_iff₀ h1x]; linarith
      have hw_m : rW x t d ≤ -4 / 100 := by
        unfold rW
        nlinarith [mul_le_mul (show 1 / 12 ≤ x by linarith) hu_lo (by norm_num) hx0,
          mul_le_mul hy_m hv_lo (by norm_num) hy_nonneg,
          mul_le_mul (show 1 / 12 ≤ x by linarith) hy_m (by norm_num) hx0]
      have hr_m : 1745 / 1000 ≤ rR x t d :=
        (psi_gt_of_phi (by linarith) (by linarith) (by norm_num) (by norm_num [phi]; linarith)).le
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩, ⟨hw_lo, hw_hi⟩, ⟨hp_lo, hp_hi⟩,
    ⟨hs_lo, hs_hi⟩, ⟨hr_lo, hr_hi⟩, hrps.1, hrps.2⟩

lemma box_signs {x t d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6)
    (ht0 : tLo x ≤ t) (ht1 : t ≤ tHi x) (hd0 : 1 ≤ d) (hd1 : d ≤ 53 / 20) :
    rD x t d < 0 ∧ rBR x t d < 0 ∧ rBC x t d < 0 := by
  obtain ⟨_, _, _, ⟨hp0, _⟩, ⟨hs0, _⟩, ⟨_, hr1⟩, hrp, hrs⟩ :=
    box_ranges hx0 hx1 ht0 ht1 hd0 hd1
  refine ⟨?_, ?_, ?_⟩
  · rw [rD_eq]; linarith
  · rw [rBR_eq]; nlinarith
  · rw [rBC_eq]; nlinarith

lemma rF1_strictAntiOn {x d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) (hd0 : 1 ≤ d) (hd1 : d ≤ 53 / 20) :
    StrictAntiOn (fun t => rF1 x t d) (Set.Icc (tLo x) (tHi x)) := by
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have h1y : 1 + rY x = (1 + 2 * x) / (1 + x) := by unfold rY; field_simp [h1x.ne']; ring
  have h1y_pos : 0 < 1 + rY x := by rw [h1y]; positivity
  have hderiv : ∀ t ∈ Set.Icc (tLo x) (tHi x),
      ∃ dF < 0, HasDerivAt (fun t => rF1 x t d) dF t := by
    intro t ht
    obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, ⟨hp0, hp1⟩, ⟨hs0, hs1⟩, ⟨hr0, hr1⟩, hrp, hrs⟩ :=
      box_ranges hx0 hx1 ht.1 ht.2 hd0 hd1
    obtain ⟨_, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 ht.1 ht.2 hd0 hd1
    let du : ℝ := 1 / (1 + x)
    let dv : ℝ := -(1 / (1 + rY x))
    let dw : ℝ := -(x ^ 2 / ((1 + x) * (1 + 2 * x)))
    have hdu : HasDerivAt (fun t => rU x t d) du t := by
      have h : HasDerivAt (fun z : ℝ => ((1 - x * rY x - x * d) / 2 + z) / (1 + x))
          (1 / (1 + x)) t :=
        ((hasDerivAt_id t).const_add ((1 - x * rY x - x * d) / 2)).div_const (1 + x)
      exact h
    have hdv : HasDerivAt (fun t => rV x t d) dv t := by
      have h : HasDerivAt (fun z : ℝ => ((1 - x * rY x - x * d) / 2 - z) / (1 + rY x))
          ((-1) / (1 + rY x)) t :=
        ((hasDerivAt_id t).const_sub ((1 - x * rY x - x * d) / 2)).div_const (1 + rY x)
      exact h.congr_deriv (by dsimp [dv]; ring)
    have hdw_eq : -x * du - rY x * dv = dw := by
      dsimp [du, dv, dw, rY]; field_simp [h1x.ne', h12x.ne']; ring
    have hdw : HasDerivAt (fun t => rW x t d) dw t := by
      have h : HasDerivAt (fun z : ℝ => -x * rU x z d - rY x * rV x z d - x * rY x)
          (-x * du - rY x * dv) t :=
        ((hdu.const_mul (-x)).sub (hdv.const_mul (rY x))).sub_const (x * rY x)
      exact h.congr_deriv hdw_eq
    let p := rP x t d
    let s := rS x t d
    let r := rR x t d
    let dp : ℝ := 2 / (3 - 3 * p ^ 2) * du
    let ds : ℝ := 2 / (3 - 3 * s ^ 2) * dv
    let dr : ℝ := 2 / (3 - 3 * r ^ 2) * dw
    have hdp : HasDerivAt (fun t => rP x t d) dp t :=
      (psi_hasDerivAt (by linarith) (by linarith)).comp t hdu
    have hds : HasDerivAt (fun t => rS x t d) ds t :=
      (psi_hasDerivAt (by linarith) (by linarith)).comp t hdv
    have hdr : HasDerivAt (fun t => rR x t d) dr t :=
      (psi_hasDerivAt (by linarith) (by linarith)).comp t hdw
    let dBR : ℝ := -x * ds + (1 + x) * (dp - dr)
    let dBC : ℝ := -x * dp + (ds - dr)
    have hdBR : HasDerivAt (fun t => rBR x t d) dBR t := by
      have hfun : (fun t => rBR x t d) = fun t => -(x * (rS x t d - 1) + (1 + x) * (rR x t d - rP x t d)) := by
        funext z; exact rBR_eq x z d
      rw [hfun]
      have h := (((hds.sub_const 1).const_mul x).add ((hdr.sub hdp).const_mul (1 + x))).neg
      exact h.congr_deriv (by dsimp [dBR]; ring)
    have hdBC : HasDerivAt (fun t => rBC x t d) dBC t := by
      have hfun : (fun t => rBC x t d) = fun t => -(x * (rP x t d - 1) + (rR x t d - rS x t d)) := by
        funext z; exact rBC_eq x z d
      rw [hfun]
      have h := (((hdp.sub_const 1).const_mul x).add (hdr.sub hds)).neg
      exact h.congr_deriv (by dsimp [dBC]; ring)
    let numR := x ^ 2 * d + (1 + 2 * x) * (rU x t d - rW x t d)
    let numC := x ^ 2 * d + (1 + x) * (rV x t d - rW x t d)
    have hdnumR_eq : (1 + 2 * x) * (du - dw) = 1 + x := by
      dsimp [du, dw]; field_simp [h1x.ne', h12x.ne']; ring
    have hdnumC_eq : (1 + x) * (dv - dw) = -1 := by
      dsimp [dv, dw]; rw [h1y]; field_simp [h1x.ne', h12x.ne']; ring
    have hdnumR : HasDerivAt (fun t => x ^ 2 * d + (1 + 2 * x) * (rU x t d - rW x t d)) (1 + x) t := by
      have h := ((hdu.sub hdw).const_mul (1 + 2 * x)).const_add (x ^ 2 * d)
      exact h.congr_deriv hdnumR_eq
    have hdnumC : HasDerivAt (fun t => x ^ 2 * d + (1 + x) * (rV x t d - rW x t d)) (-1) t := by
      have h := ((hdv.sub hdw).const_mul (1 + x)).const_add (x ^ 2 * d)
      exact h.congr_deriv hdnumC_eq
    have hdRow := hdnumR.div (hdBR.pow 2) (pow_ne_zero 2 hBR_neg.ne)
    have hdCol := hdnumC.div (hdBC.pow 2) (pow_ne_zero 2 hBC_neg.ne)
    have hdF1 := hdRow.sub hdCol
    let negBR := -rBR x t d
    let negBC := -rBC x t d
    have hnegBR : 0 < negBR := neg_pos.mpr hBR_neg
    have hnegBC : 0 < negBC := neg_pos.mpr hBC_neg
    have hnegBR_eq : negBR = x * (s - 1) + (1 + x) * (r - p) := by
      dsimp [negBR, p, s, r]; rw [rBR_eq]; ring
    have hnegBC_eq : negBC = x * (p - 1) + (r - s) := by
      dsimp [negBC, p, s, r]; rw [rBC_eq]; ring
    have hpu : rU x t d = phi p := (psi_spec (by linarith) (by linarith)).2.2.symm
    have hsv : rV x t d = phi s := (psi_spec (by linarith) (by linarith)).2.2.symm
    have hrw : rW x t d = phi r := (psi_spec (by linarith) (by linarith)).2.2.symm
    have huw : rU x t d - rW x t d = (r - p) * (r ^ 2 + r * p + p ^ 2 - 3) / 2 := by
      rw [hpu, hrw]; unfold phi; ring
    have hvw : rV x t d - rW x t d = (r - s) * (r ^ 2 + r * s + s ^ 2 - 3) / 2 := by
      rw [hsv, hrw]; unfold phi; ring
    have hq_rp : 492 / 100 ≤ r ^ 2 + r * p + p ^ 2 - 3 := by nlinarith only [hp0, hr0]
    have hq_rs : 492 / 100 ≤ r ^ 2 + r * s + s ^ 2 - 3 := by nlinarith only [hs0, hr0]
    have hnumR_lb : x ^ 2 + (1 + 2 * x) * (r - p) * (246 / 100) ≤ numR := by
      dsimp [numR]; rw [huw]
      have h1 : 0 ≤ (1 + 2 * x) * (r - p) := mul_nonneg h12x.le (by linarith only [hrp])
      nlinarith only [h1, hq_rp, hd0, sq_nonneg x]
    have hnumC_lb : x ^ 2 + (1 + x) * (r - s) * (246 / 100) ≤ numC := by
      dsimp [numC]; rw [hvw]
      have h1 : 0 ≤ (1 + x) * (r - s) := mul_nonneg h1x.le (by linarith only [hrs])
      nlinarith only [h1, hq_rs, hd0, sq_nonneg x]
    have hp2 : 0 < p ^ 2 - 1 ∧ p ^ 2 - 1 ≤ 179 / 100 := ⟨by nlinarith only [hp0], by nlinarith only [hp0, hp1]⟩
    have hs2 : 0 < s ^ 2 - 1 ∧ s ^ 2 - 1 ≤ 173 / 100 := ⟨by nlinarith only [hs0], by nlinarith only [hs0, hs1]⟩
    have hr2 : 199 / 100 ≤ r ^ 2 - 1 := by nlinarith only [hr0]
    have hneg_dp_eq : -dp = 2 / (3 * (p ^ 2 - 1)) * (1 / (1 + x)) := by
      dsimp [dp, du]
      rw [show 3 - 3 * p ^ 2 = -(3 * (p ^ 2 - 1)) by ring, div_neg]
      ring
    have hds_eq : ds = 2 / (3 * (s ^ 2 - 1)) * ((1 + x) / (1 + 2 * x)) := by
      dsimp [ds, dv]; rw [h1y, show 3 - 3 * s ^ 2 = -(3 * (s ^ 2 - 1)) by ring, div_neg]
      field_simp [h1x.ne', h12x.ne', hs2.1.ne']
    have hdr_eq : dr = 2 / (3 * (r ^ 2 - 1)) * (x ^ 2 / ((1 + x) * (1 + 2 * x))) := by
      dsimp [dr, dw]; rw [show 3 - 3 * r ^ 2 = -(3 * (r ^ 2 - 1)) by ring, div_neg]
      ring
    have hneg_dp_lb : 2 / (3 * (179 / 100)) * (1 / (1 + x)) ≤ -dp := by
      rw [hneg_dp_eq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hp2.1) (by linarith [hp2.2])
    have hds_lb : 2 / (3 * (173 / 100)) * ((1 + x) / (1 + 2 * x)) ≤ ds := by
      rw [hds_eq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hs2.1) (by linarith [hs2.2])
    have hdr_nonneg : 0 ≤ dr := by rw [hdr_eq]; positivity
    have hdr_ub : dr ≤ 2 / (3 * (199 / 100)) * (x ^ 2 / ((1 + x) * (1 + 2 * x))) := by
      rw [hdr_eq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hr2])
    have hneg_dBR_lb : 2 / (3 * (179 / 100)) + x * (2 / (3 * (173 / 100)) * ((1 + x) / (1 + 2 * x))) ≤ -dBR := by
      have h1 : -dBR = x * ds + (1 + x) * (-dp) + (1 + x) * dr := by dsimp [dBR]; ring
      rw [h1]
      have h2 : 2 / (3 * (179 / 100)) ≤ (1 + x) * (-dp) := by
        have := mul_le_mul_of_nonneg_left hneg_dp_lb h1x.le
        have hcancel : (1 + x) * (2 / (3 * (179 / 100)) * (1 / (1 + x))) = 2 / (3 * (179 / 100)) := by
          field_simp [h1x.ne']
        linarith
      nlinarith only [h2, mul_le_mul_of_nonneg_left hds_lb hx0, mul_nonneg h1x.le hdr_nonneg]
    have hsigR : (1 + x) * negBR < 2 * numR * (-dBR) := by
      have hfrac : (6 / 7 : ℝ) ≤ (1 + x) / (1 + 2 * x) := by rw [div_le_div_iff₀ (by norm_num) h12x]; linarith
      have hA : 2 / (3 * (179 / 100)) + x * (2 / (3 * (173 / 100)) * (6 / 7)) ≤ -dBR := by
        nlinarith only [hneg_dBR_lb, mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ x * (2 / (3 * (173 / 100))))]
      have hnum_pos : 0 ≤ x ^ 2 + (1 + 2 * x) * (r - p) * (246 / 100) := by
        have : 0 ≤ r - p := by linarith only [hrp]
        positivity
      have hprod := mul_le_mul hnumR_lb hA (by positivity) (by linarith only [hnumR_lb, hnum_pos])
      rw [hnegBR_eq]
      have hrp' : (8 / 100 : ℝ) ≤ r - p := hrp
      nlinarith only [hprod, hx0, hx1, hs1, hrp', sq_nonneg x]
    have hdBC_lb : x * (2 / (3 * (179 / 100)) * (1 / (1 + x))) +
        2 / (3 * (173 / 100)) * ((1 + x) / (1 + 2 * x)) -
        2 / (3 * (199 / 100)) * (x ^ 2 / ((1 + x) * (1 + 2 * x))) ≤ dBC := by
      have h1 : dBC = x * (-dp) + ds - dr := by dsimp [dBC]; ring
      rw [h1]
      nlinarith only [mul_le_mul_of_nonneg_left hneg_dp_lb hx0, hds_lb, hdr_ub]
    have hsigC : negBC < 2 * numC * dBC := by
      have hfrac1 : (6 / 7 : ℝ) ≤ 1 / (1 + x) := by rw [div_le_div_iff₀ (by norm_num) h1x]; linarith
      have hfrac2 : (6 / 7 : ℝ) ≤ (1 + x) / (1 + 2 * x) := by rw [div_le_div_iff₀ (by norm_num) h12x]; linarith
      have hfrac3 : x ^ 2 / ((1 + x) * (1 + 2 * x)) ≤ 1 / 36 := by
        rw [div_le_iff₀ (mul_pos h1x h12x)]
        nlinarith only [hx0, hx1]
      have hB : x * (2 / (3 * (179 / 100)) * (6 / 7)) + 2 / (3 * (173 / 100)) * (6 / 7) -
          2 / (3 * (199 / 100)) * (1 / 36) ≤ dBC := by
        nlinarith only [hdBC_lb,
          mul_le_mul_of_nonneg_left hfrac1 (by positivity : (0 : ℝ) ≤ x * (2 / (3 * (179 / 100)))),
          mul_le_mul_of_nonneg_left hfrac2 (by positivity : (0 : ℝ) ≤ 2 / (3 * (173 / 100))),
          mul_le_mul_of_nonneg_left hfrac3 (by positivity : (0 : ℝ) ≤ 2 / (3 * (199 / 100)))]
      have hB_lin : (32 / 100 : ℝ) + (3 / 10) * x ≤ dBC := by nlinarith only [hB, hx0]
      have hnum_pos : 0 ≤ x ^ 2 + (1 + x) * (r - s) * (246 / 100) := by
        have : 0 ≤ r - s := by linarith only [hrs]
        positivity
      have hprod := mul_le_mul hnumC_lb hB_lin (by linarith only [hx0]) (by linarith only [hnumC_lb, hnum_pos])
      rw [hnegBC_eq]
      have hrs' : (95 / 1000 : ℝ) ≤ r - s := hrs
      nlinarith only [hprod, hx0, hx1, hp1, hrs', sq_nonneg x]
    have hdRow_neg : ((1 + x) * (rBR x t d) ^ 2 - numR * (2 * (rBR x t d) ^ (2 - 1) * dBR)) / ((rBR x t d) ^ 2) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (pow_ne_zero 2 hBR_neg.ne))
      have heq : (1 + x) * (rBR x t d) ^ 2 - numR * (2 * (rBR x t d) ^ (2 - 1) * dBR) =
          negBR * ((1 + x) * negBR - 2 * numR * (-dBR)) := by dsimp [negBR]; ring
      rw [heq]
      exact mul_neg_of_pos_of_neg hnegBR (by linarith)
    have hdCol_pos : 0 < ((-1) * (rBC x t d) ^ 2 - numC * (2 * (rBC x t d) ^ (2 - 1) * dBC)) / ((rBC x t d) ^ 2) ^ 2 := by
      apply div_pos _ (sq_pos_of_ne_zero (pow_ne_zero 2 hBC_neg.ne))
      have heq : (-1) * (rBC x t d) ^ 2 - numC * (2 * (rBC x t d) ^ (2 - 1) * dBC) =
          negBC * (2 * numC * dBC - negBC) := by dsimp [negBC]; ring
      rw [heq]
      exact mul_pos hnegBC (by linarith)
    exact ⟨_, sub_neg.mpr (lt_trans hdRow_neg hdCol_pos), hdF1⟩
  have hdiff : ∀ t ∈ Set.Icc (tLo x) (tHi x), DifferentiableAt ℝ (fun t => rF1 x t d) t := fun t ht =>
    let ⟨_, _, hd⟩ := hderiv t ht; hd.differentiableAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨dF, hneg, hd⟩ := hderiv t (interior_subset ht)
    rw [hd.deriv]; exact hneg

-- Exact Poly2Z certificates for B1..B4!
def aPoly : List (List ℤ) := [[0], [1]]
def p1X : List (List ℤ) := [[6], [1]]
def p12X : List (List ℤ) := [[3], [1]]
def denWPoly : List (List ℤ) := mul2 (sq2 p1X) p12X
def phiEPoly (P : List (List ℤ)) : List (List ℤ) :=
  sub2 (mul2 (const2 300000000) P) (cube2 P)
def c10Poly : List (List ℤ) := const2 10000000000

def m7200Poly (D20 : List (List ℤ)) : List (List ℤ) :=
  sub2 [[3600], [600], [-100]] (mul2 (mul2 [[0], [5]] p1X) D20)
def t7200Poly (T600 : List (List ℤ)) : List (List ℤ) :=
  mul2 (mul2 (const2 2) p1X) T600
def u7200Poly (D20 T600 : List (List ℤ)) : List (List ℤ) := add2 (m7200Poly D20) (t7200Poly T600)
def v7200Poly (D20 T600 : List (List ℤ)) : List (List ℤ) := sub2 (m7200Poly D20) (t7200Poly T600)
def w259200Poly (D20 T600 : List (List ℤ)) : List (List ℤ) :=
  sub2 (sub2 (neg2 (mul2 (mul2 [[0], [2]] p12X) (u7200Poly D20 T600)))
             (mul2 (mul2 [[0], [1]] p1X) (v7200Poly D20 T600)))
       (mul2 (mul2 [[0], [0], [400]] p1X) p12X)
def numRPoly (D20 T600 : List (List ℤ)) : List (List ℤ) :=
  add2 (mul2 [[0], [0], [10]] (mul2 D20 denWPoly))
       (mul2 p12X (sub2 (mul2 (const2 12) (mul2 p12X (u7200Poly D20 T600))) (w259200Poly D20 T600)))
def numCPoly (D20 T600 : List (List ℤ)) : List (List ℤ) :=
  add2 (mul2 [[0], [0], [20]] (mul2 D20 denWPoly))
       (mul2 p1X (sub2 (mul2 (sq2 p1X) (v7200Poly D20 T600)) (w259200Poly D20 T600)))

def negBRPoly (pP sP rP : List (List ℤ)) : List (List ℤ) :=
  add2 (mul2 aPoly (sub2 sP (const2 10000))) (mul2 p1X (sub2 rP pP))
def negBCPoly (pP sP rP : List (List ℤ)) : List (List ℤ) :=
  add2 (mul2 aPoly (sub2 pP (const2 10000))) (mul2 (const2 6) (sub2 rP sP))
def negDPoly (pP sP rP : List (List ℤ)) : List (List ℤ) :=
  sub2 (add2 pP sP) (add2 (const2 10000) rP)

-- Link evaluations of these Poly2Z expressions to rU, rV, rW, rRow, rCol!
lemma eval_rect_polys {x t d a b : ℝ} {D20 T600 : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t) :
    eval2 p1X a b = 6 * (1 + x) ∧
    eval2 p12X a b = 3 * (1 + 2 * x) ∧
    eval2 denWPoly a b = 108 * (1 + x) ^ 2 * (1 + 2 * x) ∧
    eval2 (u7200Poly D20 T600) a b = 7200 * (1 + x) ^ 2 * rU x t d ∧
    eval2 (v7200Poly D20 T600) a b = 7200 * (1 + 2 * x) * rV x t d ∧
    eval2 (w259200Poly D20 T600) a b = 259200 * (1 + x) ^ 2 * (1 + 2 * x) * rW x t d ∧
    eval2 (numRPoly D20 T600) a b = 777600 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * d + (1 + 2 * x) * (rU x t d - rW x t d)) ∧
    eval2 (numCPoly D20 T600) a b = 1555200 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * d + (1 + x) * (rV x t d - rW x t d)) := by
  have h1x : (1 + x) ≠ 0 := by linarith
  have h12x : (1 + 2 * x) ≠ 0 := by linarith
  have hp1 : eval2 p1X a b = 6 * (1 + x) := by simp [p1X, eval2, eval1, ha]; ring
  have hp12 : eval2 p12X a b = 3 * (1 + 2 * x) := by simp [p12X, eval2, eval1, ha]; ring
  have hden : eval2 denWPoly a b = 108 * (1 + x) ^ 2 * (1 + 2 * x) := by
    simp [denWPoly, eval2_mul, eval2_sq, hp1, hp12]; ring
  have hU : eval2 (u7200Poly D20 T600) a b = 7200 * (1 + x) ^ 2 * rU x t d := by
    simp only [u7200Poly, m7200Poly, t7200Poly, eval2_add, eval2_sub, eval2_mul, eval2_const,
      hp1, hD20, hT600]
    simp only [eval2, eval1, ha, rU, rY]
    field_simp [h1x]; ring
  have hV : eval2 (v7200Poly D20 T600) a b = 7200 * (1 + 2 * x) * rV x t d := by
    simp only [v7200Poly, m7200Poly, t7200Poly, eval2_sub, eval2_mul, eval2_const,
      hp1, hD20, hT600]
    simp only [eval2, eval1, ha, rV, rY]
    have h1y : 1 + x / (1 + x) = (1 + 2 * x) / (1 + x) := by field_simp [h1x]; ring
    rw [h1y]; field_simp [h1x, h12x]; ring
  have hW : eval2 (w259200Poly D20 T600) a b = 259200 * (1 + x) ^ 2 * (1 + 2 * x) * rW x t d := by
    simp only [w259200Poly, eval2_sub, eval2_neg, eval2_mul, hp1, hp12, hU, hV]
    simp only [eval2, eval1, ha, rW, rY]
    field_simp [h1x, h12x]; ring
  have hNR : eval2 (numRPoly D20 T600) a b =
      777600 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * d + (1 + 2 * x) * (rU x t d - rW x t d)) := by
    simp only [numRPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, hp12, hD20, hden, hU, hW]
    simp only [eval2, eval1, ha]; ring
  have hNC : eval2 (numCPoly D20 T600) a b =
      1555200 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * d + (1 + x) * (rV x t d - rW x t d)) := by
    simp only [numCPoly, eval2_add, eval2_sub, eval2_mul, hp1, eval2_sq, hD20, hden, hV, hW]
    simp only [eval2, eval1, ha]; ring
  exact ⟨hp1, hp12, hden, hU, hV, hW, hNR, hNC⟩

lemma env_pL {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hu_rng : -1 ≤ rU x t d ∧ rU x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 8 3 (sub2 (mul2 (phiEPoly P) (sq2 p1X)) (mul2 c10Poly (u7200Poly D20 T600))) = true) :
    eval2 P a b / 10000 < rP x t d := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨hp1, _, _, hU, _, _, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, eval2_sq, c10Poly,
    Int.cast_ofNat, hp1, hU] at h2
  apply psi_gt_of_phi hu_rng.1 hu_rng.2 (by linarith)
  unfold phi
  have h1x : 0 < 1 + x := by linarith
  have h2' : 0 < ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rU x t d) *
      (72000000000000 * (1 + x) ^ 2) := by
    have heq : ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rU x t d) *
        (72000000000000 * (1 + x) ^ 2) =
        (300000000 * eval2 P a b - eval2 P a b ^ 3) * (6 * (1 + x)) ^ 2 -
        10000000000 * (7200 * (1 + x) ^ 2 * rU x t d) := by ring
    linarith
  have hpos : 0 < 72000000000000 * (1 + x) ^ 2 := by positivity
  nlinarith only [h2', hpos]

lemma env_pU {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hu_rng : -1 ≤ rU x t d ∧ rU x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 8 3 (sub2 (mul2 c10Poly (u7200Poly D20 T600)) (mul2 (phiEPoly P) (sq2 p1X))) = true) :
    rP x t d < eval2 P a b / 10000 := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨hp1, _, _, hU, _, _, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, eval2_sq, c10Poly,
    Int.cast_ofNat, hp1, hU] at h2
  apply psi_lt_of_phi hu_rng.1 hu_rng.2 (by linarith)
  unfold phi
  have h1x : 0 < 1 + x := by linarith
  have h2' : 0 < (rU x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
      (72000000000000 * (1 + x) ^ 2) := by
    have heq : (rU x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
        (72000000000000 * (1 + x) ^ 2) =
        10000000000 * (7200 * (1 + x) ^ 2 * rU x t d) -
        (300000000 * eval2 P a b - eval2 P a b ^ 3) * (6 * (1 + x)) ^ 2 := by ring
    linarith
  have hpos : 0 < 72000000000000 * (1 + x) ^ 2 := by positivity
  nlinarith only [h2', hpos]

lemma env_sL {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hv_rng : -1 ≤ rV x t d ∧ rV x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 7 3 (sub2 (mul2 (const2 12) (mul2 (phiEPoly P) p12X)) (mul2 c10Poly (v7200Poly D20 T600))) = true) :
    eval2 P a b / 10000 < rS x t d := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨_, hp12, _, _, hV, _, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, c10Poly,
    Int.cast_ofNat, hp12, hV] at h2
  apply psi_gt_of_phi hv_rng.1 hv_rng.2 (by linarith)
  unfold phi
  have h12x : 0 < 1 + 2 * x := by linarith
  have h2' : 0 < ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rV x t d) *
      (72000000000000 * (1 + 2 * x)) := by
    have heq : ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rV x t d) *
        (72000000000000 * (1 + 2 * x)) =
        12 * ((300000000 * eval2 P a b - eval2 P a b ^ 3) * (3 * (1 + 2 * x))) -
        10000000000 * (7200 * (1 + 2 * x) * rV x t d) := by ring
    linarith
  have hpos : 0 < 72000000000000 * (1 + 2 * x) := by positivity
  nlinarith only [h2', hpos]

lemma env_sU {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hv_rng : -1 ≤ rV x t d ∧ rV x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 7 3 (sub2 (mul2 c10Poly (v7200Poly D20 T600)) (mul2 (const2 12) (mul2 (phiEPoly P) p12X))) = true) :
    rS x t d < eval2 P a b / 10000 := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨_, hp12, _, _, hV, _, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, c10Poly,
    Int.cast_ofNat, hp12, hV] at h2
  apply psi_lt_of_phi hv_rng.1 hv_rng.2 (by linarith)
  unfold phi
  have h12x : 0 < 1 + 2 * x := by linarith
  have h2' : 0 < (rV x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
      (72000000000000 * (1 + 2 * x)) := by
    have heq : (rV x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
        (72000000000000 * (1 + 2 * x)) =
        10000000000 * (7200 * (1 + 2 * x) * rV x t d) -
        12 * ((300000000 * eval2 P a b - eval2 P a b ^ 3) * (3 * (1 + 2 * x))) := by ring
    linarith
  have hpos : 0 < 72000000000000 * (1 + 2 * x) := by positivity
  nlinarith only [h2', hpos]

lemma env_rL {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hw_rng : -1 ≤ rW x t d ∧ rW x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 9 3 (sub2 (mul2 (const2 12) (mul2 (phiEPoly P) denWPoly)) (mul2 c10Poly (w259200Poly D20 T600))) = true) :
    eval2 P a b / 10000 < rR x t d := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨_, _, hden, _, _, hW, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, c10Poly,
    Int.cast_ofNat, hden, hW] at h2
  apply psi_gt_of_phi hw_rng.1 hw_rng.2 (by linarith)
  unfold phi
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have h2' : 0 < ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rW x t d) *
      (2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) := by
    have heq : ((3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2 - rW x t d) *
        (2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
        12 * ((300000000 * eval2 P a b - eval2 P a b ^ 3) * (108 * (1 + x) ^ 2 * (1 + 2 * x))) -
        10000000000 * (259200 * (1 + x) ^ 2 * (1 + 2 * x) * rW x t d) := by ring
    linarith
  have hpos : 0 < 2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
  nlinarith only [h2', hpos]

lemma env_rU {x t d a b : ℝ} {D20 T600 P : List (List ℤ)}
    (hx0 : 0 ≤ x) (ha : a = 6 * x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hD20 : eval2 D20 a b = 20 * d) (hT600 : eval2 T600 a b = 600 * t)
    (hw_rng : -1 ≤ rW x t d ∧ rW x t d ≤ 1)
    (hgt1 : bernAllPos 2 1 (sub2 P (const2 10000)) = true)
    (hcert : bernAllPos 9 3 (sub2 (mul2 c10Poly (w259200Poly D20 T600)) (mul2 (const2 12) (mul2 (phiEPoly P) denWPoly))) = true) :
    rR x t d < eval2 P a b / 10000 := by
  have h1 := eval2_pos_of_bernAllPos hgt1 ha0 ha1 hb0 hb1
  have h2 := eval2_pos_of_bernAllPos hcert ha0 ha1 hb0 hb1
  have ⟨_, _, hden, _, _, hW, _, _⟩ := eval_rect_polys hx0 ha hD20 hT600
  simp only [eval2_sub, eval2_const, Int.cast_ofNat] at h1
  simp only [eval2_sub, eval2_mul, phiEPoly, eval2_cube, eval2_const, c10Poly,
    Int.cast_ofNat, hden, hW] at h2
  apply psi_lt_of_phi hw_rng.1 hw_rng.2 (by linarith)
  unfold phi
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have h2' : 0 < (rW x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
      (2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) := by
    have heq : (rW x t d - (3 * (eval2 P a b / 10000) - (eval2 P a b / 10000) ^ 3) / 2) *
        (2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
        10000000000 * (259200 * (1 + x) ^ 2 * (1 + 2 * x) * rW x t d) -
        12 * ((300000000 * eval2 P a b - eval2 P a b ^ 3) * (108 * (1 + x) ^ 2 * (1 + 2 * x))) := by ring
    linarith
  have hpos : 0 < 2592000000000000 * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
  nlinarith only [h2', hpos]

-- Boundary polynomial definitions!
def B1_D20  : List (List ℤ) := [[20, 33]]
def B1_T600 : List (List ℤ) := [[-9], [-11]]
def B1_pL   : List (List ℤ) := [[15390], [870, 637], [-122, -173]]
def B1_sU   : List (List ℤ) := [[15257], [730, 658], [-112, -159]]
def B1_rL   : List (List ℤ) := [[17319], [536, -13], [-115, -103]]
def B1_rU   : List (List ℤ) := [[17325], [536, -13], [-115, -103]]
def B1_M    : List (List ℤ) := [[12552], [-6766, 4199], [1820, -2876]]

def B2_D20  : List (List ℤ) := [[20, 33]]
def B2_T600 : List (List ℤ) := [[9], [-11]]
def B2_pU   : List (List ℤ) := [[15256], [923, 656], [-135, -183]]
def B2_sL   : List (List ℤ) := [[15390], [684, 638], [-100, -150]]
def B2_rL   : List (List ℤ) := [[17318], [537, -13], [-114, -103]]
def B2_rU   : List (List ℤ) := [[17325], [537, -13], [-114, -103]]
def B2_M    : List (List ℤ) := [[12584], [-6773, 4185], [1819, -2868]]

def B3_D20  : List (List ℤ) := [[20]]
def B3_T600 : List (List ℤ) := [[-9, 18], [-11]]
def B3_pL   : List (List ℤ) := [[15391, -146], [880, 40], [-134]]
def B3_pU   : List (List ℤ) := [[15397, -146], [880, 40], [-134]]
def B3_sL   : List (List ℤ) := [[15245, 146], [727, -34], [-112]]
def B3_sU   : List (List ℤ) := [[15253, 146], [727, -34], [-112]]
def B3_rU   : List (List ℤ) := [[17324], [538, 2], [-117]]
def B3_M    : List (List ℤ) := [[-58, 117], [57, -59], [-24]]

def B4_D20  : List (List ℤ) := [[53]]
def B4_T600 : List (List ℤ) := [[-9, 18], [-11]]
def B4_pL   : List (List ℤ) := [[15390, -145], [1511, 49], [-303]]
def B4_pU   : List (List ℤ) := [[15403, -145], [1511, 49], [-303]]
def B4_sL   : List (List ℤ) := [[15245, 145], [1370, -44], [-258]]
def B4_sU   : List (List ℤ) := [[15259, 145], [1370, -44], [-258]]
def B4_rL   : List (List ℤ) := [[17319], [520, 2], [-217]]
def B4_M    : List (List ℤ) := [[-71, 143], [50, -20], [-53]]

lemma boundary_B1 {x d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) (hd0 : 1 ≤ d) (hd1 : d ≤ 53 / 20) :
    0 < rF1 x (tLo x) d := by
  set a : ℝ := 6 * x with ha_def
  set b : ℝ := (d - 1) / (33 / 20) with hb_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  have ha1 : a ≤ 1 := by rw [ha_def]; linarith
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith
  have hb1 : b ≤ 1 := by rw [hb_def]; linarith
  have hD20 : eval2 B1_D20 a b = 20 * d := by simp [B1_D20, eval2, eval1, hb_def]; ring
  have hT600 : eval2 B1_T600 a b = 600 * tLo x := by simp [B1_T600, eval2, eval1, ha_def, tLo]; ring
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, _, _, _, _, _⟩ :=
    box_ranges hx0 hx1 le_rfl (by unfold tLo tHi; linarith) hd0 hd1
  obtain ⟨_, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 le_rfl (by unfold tLo tHi; linarith) hd0 hd1
  have hpL := env_pL (P := B1_pL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsU := env_sU (P := B1_sU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrL := env_rL (P := B1_rL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrU := env_rU (P := B1_rU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hnegBC_lo_pos := eval2_pos_of_bernAllPos (da := 3) (db := 1)
    (ps := negBCPoly B1_pL B1_sU B1_rL) (by decide) ha0 ha1 hb0 hb1
  have hP1 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 100000000000) (numRPoly B1_D20 B1_T600))
                (mul2 (const2 200) (mul2 B1_M (mul2 denWPoly (sq2 (negBRPoly B1_pL B1_sU B1_rU))))))
    (by decide) ha0 ha1 hb0 hb1
  have hP2 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 400) (mul2 B1_M (mul2 denWPoly (sq2 (negBCPoly B1_pL B1_sU B1_rL)))))
                (mul2 (const2 100000000000) (numCPoly B1_D20 B1_T600)))
    (by decide) ha0 ha1 hb0 hb1
  have ⟨hp1, _, hden, _, _, _, hNR, hNC⟩ := eval_rect_polys hx0 ha_def hD20 hT600
  have ha_eval : eval2 aPoly a b = 6 * x := by simp [aPoly, eval2, eval1, ha_def]
  have hBR_eq_eval : eval2 (negBRPoly B1_pL B1_sU B1_rU) a b =
      6 * x * (eval2 B1_sU a b - 10000) + 6 * (1 + x) * (eval2 B1_rU a b - eval2 B1_pL a b) := by
    simp only [negBRPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval, hp1]
  have hBC_eq_eval : eval2 (negBCPoly B1_pL B1_sU B1_rL) a b =
      6 * x * (eval2 B1_pL a b - 10000) + 6 * (eval2 B1_rL a b - eval2 B1_sU a b) := by
    simp only [negBCPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval]
  have hBR_le : -rBR x (tLo x) d ≤ eval2 (negBRPoly B1_pL B1_sU B1_rU) a b / 60000 := by
    rw [rBR_eq, hBR_eq_eval]
    nlinarith only [hx0, hpL, hsU, hrU]
  have hBC_ge : eval2 (negBCPoly B1_pL B1_sU B1_rL) a b / 60000 ≤ -rBC x (tLo x) d := by
    rw [rBC_eq, hBC_eq_eval]
    nlinarith only [hx0, hpL, hsU, hrL]
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hM_pos : 0 < eval2 B1_M a b :=
    eval2_pos_of_bernAllPos (da := 2) (db := 1) (ps := B1_M) (by decide) ha0 ha1 hb0 hb1
  have hM_lt_row : eval2 B1_M a b / 1000 < rRow x (tLo x) d := by
    unfold rRow
    rw [lt_div_iff₀ (sq_pos_of_ne_zero hBR_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNR, hden] at hP1
    have hsq : (rBR x (tLo x) d) ^ 2 ≤ (eval2 (negBRPoly B1_pL B1_sU B1_rU) a b / 60000) ^ 2 := by
      rw [← neg_sq (rBR x (tLo x) d)]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hBR_neg.le) hBR_le 2
    have hP1' : eval2 B1_M a b / 1000 * (eval2 (negBRPoly B1_pL B1_sU B1_rU) a b / 60000) ^ 2 <
        x ^ 2 * d + (1 + 2 * x) * (rU x (tLo x) d - rW x (tLo x) d) := by
      have hfac : 0 < (77760000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((x ^ 2 * d + (1 + 2 * x) * (rU x (tLo x) d - rW x (tLo x) d)) -
          eval2 B1_M a b / 1000 * (eval2 (negBRPoly B1_pL B1_sU B1_rU) a b / 60000) ^ 2) *
          (77760000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          100000000000 * (777600 * (1 + x) ^ 2 * (1 + 2 * x) *
            (x ^ 2 * d + (1 + 2 * x) * (rU x (tLo x) d - rW x (tLo x) d))) -
          200 * (eval2 B1_M a b * (108 * (1 + x) ^ 2 * (1 + 2 * x) *
            eval2 (negBRPoly B1_pL B1_sU B1_rU) a b ^ 2)) := by ring
      nlinarith only [hP1, hfac, heq]
    nlinarith only [hP1', mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ eval2 B1_M a b / 1000)]
  have hcol_lt_M : rCol x (tLo x) d < eval2 B1_M a b / 1000 := by
    unfold rCol
    rw [div_lt_iff₀ (sq_pos_of_ne_zero hBC_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNC, hden] at hP2
    have hsq : (eval2 (negBCPoly B1_pL B1_sU B1_rL) a b / 60000) ^ 2 ≤ (rBC x (tLo x) d) ^ 2 := by
      rw [← neg_sq (rBC x (tLo x) d)]
      exact pow_le_pow_left₀ (by positivity) hBC_ge 2
    have hP2' : x ^ 2 * d + (1 + x) * (rV x (tLo x) d - rW x (tLo x) d) <
        eval2 B1_M a b / 1000 * (eval2 (negBCPoly B1_pL B1_sU B1_rL) a b / 60000) ^ 2 := by
      have hfac : 0 < (155520000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : (eval2 B1_M a b / 1000 * (eval2 (negBCPoly B1_pL B1_sU B1_rL) a b / 60000) ^ 2 -
          (x ^ 2 * d + (1 + x) * (rV x (tLo x) d - rW x (tLo x) d))) *
          (155520000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          400 * (eval2 B1_M a b * (108 * (1 + x) ^ 2 * (1 + 2 * x) *
            eval2 (negBCPoly B1_pL B1_sU B1_rL) a b ^ 2)) -
          100000000000 * (1555200 * (1 + x) ^ 2 * (1 + 2 * x) *
            (x ^ 2 * d + (1 + x) * (rV x (tLo x) d - rW x (tLo x) d))) := by ring
      nlinarith only [hP2, hfac, heq]
    nlinarith only [hP2', mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ eval2 B1_M a b / 1000)]
  unfold rF1; linarith

lemma boundary_B2 {x d : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) (hd0 : 1 ≤ d) (hd1 : d ≤ 53 / 20) :
    rF1 x (tHi x) d < 0 := by
  set a : ℝ := 6 * x with ha_def
  set b : ℝ := (d - 1) / (33 / 20) with hb_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  have ha1 : a ≤ 1 := by rw [ha_def]; linarith
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith
  have hb1 : b ≤ 1 := by rw [hb_def]; linarith
  have hD20 : eval2 B2_D20 a b = 20 * d := by simp [B2_D20, eval2, eval1, hb_def]; ring
  have hT600 : eval2 B2_T600 a b = 600 * tHi x := by simp [B2_T600, eval2, eval1, ha_def, tHi]; ring
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, _, _, _, _, _⟩ :=
    box_ranges hx0 hx1 (by unfold tLo tHi; linarith) le_rfl hd0 hd1
  obtain ⟨_, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 (by unfold tLo tHi; linarith) le_rfl hd0 hd1
  have hpU := env_pU (P := B2_pU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsL := env_sL (P := B2_sL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrL := env_rL (P := B2_rL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrU := env_rU (P := B2_rU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hnegBR_lo_pos := eval2_pos_of_bernAllPos (da := 3) (db := 1)
    (ps := negBRPoly B2_pU B2_sL B2_rL) (by decide) ha0 ha1 hb0 hb1
  have hP1 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 200) (mul2 B2_M (mul2 denWPoly (sq2 (negBRPoly B2_pU B2_sL B2_rL)))))
                (mul2 (const2 100000000000) (numRPoly B2_D20 B2_T600)))
    (by decide) ha0 ha1 hb0 hb1
  have hP2 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 100000000000) (numCPoly B2_D20 B2_T600))
                (mul2 (const2 400) (mul2 B2_M (mul2 denWPoly (sq2 (negBCPoly B2_pU B2_sL B2_rU))))))
    (by decide) ha0 ha1 hb0 hb1
  have ⟨hp1, _, hden, _, _, _, hNR, hNC⟩ := eval_rect_polys hx0 ha_def hD20 hT600
  have ha_eval : eval2 aPoly a b = 6 * x := by simp [aPoly, eval2, eval1, ha_def]
  have hBR_eq_eval : eval2 (negBRPoly B2_pU B2_sL B2_rL) a b =
      6 * x * (eval2 B2_sL a b - 10000) + 6 * (1 + x) * (eval2 B2_rL a b - eval2 B2_pU a b) := by
    simp only [negBRPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval, hp1]
  have hBC_eq_eval : eval2 (negBCPoly B2_pU B2_sL B2_rU) a b =
      6 * x * (eval2 B2_pU a b - 10000) + 6 * (eval2 B2_rU a b - eval2 B2_sL a b) := by
    simp only [negBCPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval]
  have hBR_ge : eval2 (negBRPoly B2_pU B2_sL B2_rL) a b / 60000 ≤ -rBR x (tHi x) d := by
    rw [rBR_eq, hBR_eq_eval]
    nlinarith only [hx0, hpU, hsL, hrL]
  have hBC_le : -rBC x (tHi x) d ≤ eval2 (negBCPoly B2_pU B2_sL B2_rU) a b / 60000 := by
    rw [rBC_eq, hBC_eq_eval]
    nlinarith only [hx0, hpU, hsL, hrU]
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hM_pos : 0 < eval2 B2_M a b :=
    eval2_pos_of_bernAllPos (da := 2) (db := 1) (ps := B2_M) (by decide) ha0 ha1 hb0 hb1
  have hrow_lt_M : rRow x (tHi x) d < eval2 B2_M a b / 1000 := by
    unfold rRow
    rw [div_lt_iff₀ (sq_pos_of_ne_zero hBR_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNR, hden] at hP1
    have hsq : (eval2 (negBRPoly B2_pU B2_sL B2_rL) a b / 60000) ^ 2 ≤ (rBR x (tHi x) d) ^ 2 := by
      rw [← neg_sq (rBR x (tHi x) d)]
      exact pow_le_pow_left₀ (by positivity) hBR_ge 2
    have hP1' : x ^ 2 * d + (1 + 2 * x) * (rU x (tHi x) d - rW x (tHi x) d) <
        eval2 B2_M a b / 1000 * (eval2 (negBRPoly B2_pU B2_sL B2_rL) a b / 60000) ^ 2 := by
      have hfac : 0 < (77760000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : (eval2 B2_M a b / 1000 * (eval2 (negBRPoly B2_pU B2_sL B2_rL) a b / 60000) ^ 2 -
          (x ^ 2 * d + (1 + 2 * x) * (rU x (tHi x) d - rW x (tHi x) d))) *
          (77760000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          200 * (eval2 B2_M a b * (108 * (1 + x) ^ 2 * (1 + 2 * x) *
            eval2 (negBRPoly B2_pU B2_sL B2_rL) a b ^ 2)) -
          100000000000 * (777600 * (1 + x) ^ 2 * (1 + 2 * x) *
            (x ^ 2 * d + (1 + 2 * x) * (rU x (tHi x) d - rW x (tHi x) d))) := by ring
      nlinarith only [hP1, hfac, heq]
    nlinarith only [hP1', mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ eval2 B2_M a b / 1000)]
  have hM_lt_col : eval2 B2_M a b / 1000 < rCol x (tHi x) d := by
    unfold rCol
    rw [lt_div_iff₀ (sq_pos_of_ne_zero hBC_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNC, hden] at hP2
    have hsq : (rBC x (tHi x) d) ^ 2 ≤ (eval2 (negBCPoly B2_pU B2_sL B2_rU) a b / 60000) ^ 2 := by
      rw [← neg_sq (rBC x (tHi x) d)]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hBC_neg.le) hBC_le 2
    have hP2' : eval2 B2_M a b / 1000 * (eval2 (negBCPoly B2_pU B2_sL B2_rU) a b / 60000) ^ 2 <
        x ^ 2 * d + (1 + x) * (rV x (tHi x) d - rW x (tHi x) d) := by
      have hfac : 0 < (155520000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((x ^ 2 * d + (1 + x) * (rV x (tHi x) d - rW x (tHi x) d)) -
          eval2 B2_M a b / 1000 * (eval2 (negBCPoly B2_pU B2_sL B2_rU) a b / 60000) ^ 2) *
          (155520000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          100000000000 * (1555200 * (1 + x) ^ 2 * (1 + 2 * x) *
            (x ^ 2 * d + (1 + x) * (rV x (tHi x) d - rW x (tHi x) d))) -
          400 * (eval2 B2_M a b * (108 * (1 + x) ^ 2 * (1 + 2 * x) *
            eval2 (negBCPoly B2_pU B2_sL B2_rU) a b ^ 2)) := by ring
      nlinarith only [hP2, hfac, heq]
    nlinarith only [hP2', mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ eval2 B2_M a b / 1000)]
  unfold rF1; linarith

lemma boundary_B3 {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) (ht0 : tLo x ≤ t) (ht1 : t ≤ tHi x) :
    0 < rF2s x t 1 := by
  set a : ℝ := 6 * x with ha_def
  set b : ℝ := (t - tLo x) / (3 / 100) with hb_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  have ha1 : a ≤ 1 := by rw [ha_def]; linarith
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith
  have hb1 : b ≤ 1 := by rw [hb_def]; unfold tLo tHi at *; linarith
  have hD20 : eval2 B3_D20 a b = 20 * 1 := by simp [B3_D20, eval2, eval1]
  have hT600 : eval2 B3_T600 a b = 600 * t := by simp [B3_T600, eval2, eval1, ha_def, hb_def, tLo]; ring
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, _, _, _, _, _⟩ :=
    box_ranges hx0 hx1 ht0 ht1 le_rfl (by norm_num)
  obtain ⟨hD_neg, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 ht0 ht1 le_rfl (by norm_num)
  have hpL := env_pL (P := B3_pL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hpU := env_pU (P := B3_pU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsL := env_sL (P := B3_sL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsU := env_sU (P := B3_sU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrU := env_rU (P := B3_rU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hnegD_lo_pos := eval2_pos_of_bernAllPos (da := 2) (db := 1)
    (ps := negDPoly B3_pL B3_sL B3_rU) (by decide) ha0 ha1 hb0 hb1
  have hDm_pos := eval2_pos_of_bernAllPos (da := 2) (db := 1)
    (ps := sub2 (mul2 (const2 1000) B3_D20) (mul2 (const2 20) B3_M)) (by decide) ha0 ha1 hb0 hb1
  have hDp_pos := eval2_pos_of_bernAllPos (da := 2) (db := 1)
    (ps := add2 (mul2 (const2 1000) B3_D20) (mul2 (const2 20) B3_M)) (by decide) ha0 ha1 hb0 hb1
  have hP1 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 1000) (mul2 (sq2 (negDPoly B3_pL B3_sL B3_rU)) (numRPoly B3_D20 B3_T600)))
                (mul2 (const2 10) (mul2 (sub2 (mul2 (const2 1000) B3_D20) (mul2 (const2 20) B3_M))
                  (mul2 denWPoly (sq2 (negBRPoly B3_pL B3_sU B3_rU))))))
    (by decide) ha0 ha1 hb0 hb1
  have hP2 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 1000) (mul2 (sq2 (negDPoly B3_pL B3_sL B3_rU)) (numCPoly B3_D20 B3_T600)))
                (mul2 (const2 20) (mul2 (add2 (mul2 (const2 1000) B3_D20) (mul2 (const2 20) B3_M))
                  (mul2 denWPoly (sq2 (negBCPoly B3_pU B3_sL B3_rU))))))
    (by decide) ha0 ha1 hb0 hb1
  have ⟨hp1, _, hden, _, _, _, hNR, hNC⟩ := eval_rect_polys hx0 ha_def hD20 hT600
  have ha_eval : eval2 aPoly a b = 6 * x := by simp [aPoly, eval2, eval1, ha_def]
  have hD_ge : eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000 ≤ -rD x t 1 := by
    rw [rD_eq]; simp only [negDPoly, eval2_add, eval2_sub, eval2_const, Int.cast_ofNat]; linarith only [hpL, hsL, hrU]
  have hBR_eq_eval : eval2 (negBRPoly B3_pL B3_sU B3_rU) a b =
      6 * x * (eval2 B3_sU a b - 10000) + 6 * (1 + x) * (eval2 B3_rU a b - eval2 B3_pL a b) := by
    simp only [negBRPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval, hp1]
  have hBC_eq_eval : eval2 (negBCPoly B3_pU B3_sL B3_rU) a b =
      6 * x * (eval2 B3_pU a b - 10000) + 6 * (eval2 B3_rU a b - eval2 B3_sL a b) := by
    simp only [negBCPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval]
  have hBR_le : -rBR x t 1 ≤ eval2 (negBRPoly B3_pL B3_sU B3_rU) a b / 60000 := by
    rw [rBR_eq, hBR_eq_eval]; nlinarith only [hx0, hpL, hsU, hrU]
  have hBC_le : -rBC x t 1 ≤ eval2 (negBCPoly B3_pU B3_sL B3_rU) a b / 60000 := by
    rw [rBC_eq, hBC_eq_eval]; nlinarith only [hx0, hpU, hsL, hrU]
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hDsq : (eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000) ^ 2 ≤ (rD x t 1) ^ 2 := by
    rw [← neg_sq (rD x t 1)]; exact pow_le_pow_left₀ (by positivity) hD_ge 2
  have hBRsq : (rBR x t 1) ^ 2 ≤ (eval2 (negBRPoly B3_pL B3_sU B3_rU) a b / 60000) ^ 2 := by
    rw [← neg_sq (rBR x t 1)]; exact pow_le_pow_left₀ (neg_nonneg.mpr hBR_neg.le) hBR_le 2
  have hBCsq : (rBC x t 1) ^ 2 ≤ (eval2 (negBCPoly B3_pU B3_sL B3_rU) a b / 60000) ^ 2 := by
    rw [← neg_sq (rBC x t 1)]; exact pow_le_pow_left₀ (neg_nonneg.mpr hBC_neg.le) hBC_le 2
  have hnumR_pos : 0 ≤ x ^ 2 * 1 + (1 + 2 * x) * (rU x t 1 - rW x t 1) := by nlinarith only [hx0, hu0, hw1, sq_nonneg x]
  have hnumC_pos : 0 ≤ x ^ 2 * 1 + (1 + x) * (rV x t 1 - rW x t 1) := by nlinarith only [hx0, hv0, hw1, sq_nonneg x]
  have hDm_val : 0 < 1 - eval2 B3_M a b / 1000 := by
    simp only [eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, hD20] at hDm_pos; linarith only [hDm_pos]
  have hDp_val : 0 < 1 + eval2 B3_M a b / 1000 := by
    simp only [eval2_add, eval2_mul, eval2_const, Int.cast_ofNat, hD20] at hDp_pos; linarith only [hDp_pos]
  have hR_gt : 1 - eval2 B3_M a b / 1000 < (rD x t 1) ^ 2 * rRow x t 1 := by
    unfold rRow; rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_ne_zero hBR_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNR, hden, hD20] at hP1
    have hP1' : (1 - eval2 B3_M a b / 1000) * (eval2 (negBRPoly B3_pL B3_sU B3_rU) a b / 60000) ^ 2 <
        (eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000) ^ 2 * (x ^ 2 * 1 + (1 + 2 * x) * (rU x t 1 - rW x t 1)) := by
      have hfac : 0 < (77760000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000) ^ 2 *
            (x ^ 2 * 1 + (1 + 2 * x) * (rU x t 1 - rW x t 1)) -
          (1 - eval2 B3_M a b / 1000) * (eval2 (negBRPoly B3_pL B3_sU B3_rU) a b / 60000) ^ 2) *
          (77760000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          1000 * (eval2 (negDPoly B3_pL B3_sL B3_rU) a b ^ 2 *
            (777600 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * 1 + (1 + 2 * x) * (rU x t 1 - rW x t 1)))) -
          10 * ((1000 * (20 * 1) - 20 * eval2 B3_M a b) *
            (108 * (1 + x) ^ 2 * (1 + 2 * x) * eval2 (negBRPoly B3_pL B3_sU B3_rU) a b ^ 2)) := by ring
      nlinarith only [hP1, hfac, heq]
    nlinarith only [hP1', mul_le_mul_of_nonneg_left hBRsq hDm_val.le, mul_le_mul_of_nonneg_right hDsq hnumR_pos]
  have hC_gt : 1 + eval2 B3_M a b / 1000 < (rD x t 1) ^ 2 * rCol x t 1 := by
    unfold rCol; rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_ne_zero hBC_neg.ne)]
    simp only [eval2_sub, eval2_add, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNC, hden, hD20] at hP2
    have hP2' : (1 + eval2 B3_M a b / 1000) * (eval2 (negBCPoly B3_pU B3_sL B3_rU) a b / 60000) ^ 2 <
        (eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000) ^ 2 * (x ^ 2 * 1 + (1 + x) * (rV x t 1 - rW x t 1)) := by
      have hfac : 0 < (155520000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((eval2 (negDPoly B3_pL B3_sL B3_rU) a b / 10000) ^ 2 *
            (x ^ 2 * 1 + (1 + x) * (rV x t 1 - rW x t 1)) -
          (1 + eval2 B3_M a b / 1000) * (eval2 (negBCPoly B3_pU B3_sL B3_rU) a b / 60000) ^ 2) *
          (155520000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          1000 * (eval2 (negDPoly B3_pL B3_sL B3_rU) a b ^ 2 *
            (1555200 * (1 + x) ^ 2 * (1 + 2 * x) * (x ^ 2 * 1 + (1 + x) * (rV x t 1 - rW x t 1)))) -
          20 * ((1000 * (20 * 1) + 20 * eval2 B3_M a b) *
            (108 * (1 + x) ^ 2 * (1 + 2 * x) * eval2 (negBCPoly B3_pU B3_sL B3_rU) a b ^ 2)) := by ring
      nlinarith only [hP2, hfac, heq]
    nlinarith only [hP2', mul_le_mul_of_nonneg_left hBCsq hDp_val.le, mul_le_mul_of_nonneg_right hDsq hnumC_pos]
  unfold rF2s; linarith

lemma boundary_B4 {x t : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) (ht0 : tLo x ≤ t) (ht1 : t ≤ tHi x) :
    rF2s x t (53 / 20) < 0 := by
  set a : ℝ := 6 * x with ha_def
  set b : ℝ := (t - tLo x) / (3 / 100) with hb_def
  have ha0 : 0 ≤ a := by rw [ha_def]; linarith
  have ha1 : a ≤ 1 := by rw [ha_def]; linarith
  have hb0 : 0 ≤ b := by rw [hb_def]; linarith
  have hb1 : b ≤ 1 := by rw [hb_def]; unfold tLo tHi at *; linarith
  have hD20 : eval2 B4_D20 a b = 20 * (53 / 20 : ℝ) := by simp [B4_D20, eval2, eval1]; norm_num
  have hT600 : eval2 B4_T600 a b = 600 * t := by simp [B4_T600, eval2, eval1, ha_def, hb_def, tLo]; ring
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, _, _, _, _, _⟩ :=
    box_ranges hx0 hx1 ht0 ht1 (by norm_num) le_rfl
  obtain ⟨hD_neg, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 ht0 ht1 (by norm_num) le_rfl
  have hpL := env_pL (P := B4_pL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hpU := env_pU (P := B4_pU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsL := env_sL (P := B4_sL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hsU := env_sU (P := B4_sU) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hrL := env_rL (P := B4_rL) hx0 ha_def ha0 ha1 hb0 hb1 hD20 hT600 ⟨by linarith, by linarith⟩ (by decide) (by decide)
  have hnegBR_lo_pos := eval2_pos_of_bernAllPos (da := 3) (db := 1)
    (ps := negBRPoly B4_pU B4_sL B4_rL) (by decide) ha0 ha1 hb0 hb1
  have hnegBC_lo_pos := eval2_pos_of_bernAllPos (da := 3) (db := 1)
    (ps := negBCPoly B4_pL B4_sU B4_rL) (by decide) ha0 ha1 hb0 hb1
  have hDm_pos := eval2_pos_of_bernAllPos (da := 2) (db := 1)
    (ps := sub2 (mul2 (const2 1000) B4_D20) (mul2 (const2 20) B4_M)) (by decide) ha0 ha1 hb0 hb1
  have hDp_pos := eval2_pos_of_bernAllPos (da := 2) (db := 1)
    (ps := add2 (mul2 (const2 1000) B4_D20) (mul2 (const2 20) B4_M)) (by decide) ha0 ha1 hb0 hb1
  have hP1 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 10) (mul2 (sub2 (mul2 (const2 1000) B4_D20) (mul2 (const2 20) B4_M))
                  (mul2 denWPoly (sq2 (negBRPoly B4_pU B4_sL B4_rL)))))
                (mul2 (const2 1000) (mul2 (sq2 (negDPoly B4_pU B4_sU B4_rL)) (numRPoly B4_D20 B4_T600))))
    (by decide) ha0 ha1 hb0 hb1
  have hP2 := eval2_pos_of_bernAllPos (da := 11) (db := 3)
    (ps := sub2 (mul2 (const2 20) (mul2 (add2 (mul2 (const2 1000) B4_D20) (mul2 (const2 20) B4_M))
                  (mul2 denWPoly (sq2 (negBCPoly B4_pL B4_sU B4_rL)))))
                (mul2 (const2 1000) (mul2 (sq2 (negDPoly B4_pU B4_sU B4_rL)) (numCPoly B4_D20 B4_T600))))
    (by decide) ha0 ha1 hb0 hb1
  have ⟨hp1, _, hden, _, _, _, hNR, hNC⟩ := eval_rect_polys hx0 ha_def hD20 hT600
  have ha_eval : eval2 aPoly a b = 6 * x := by simp [aPoly, eval2, eval1, ha_def]
  have hD_le : -rD x t (53 / 20) ≤ eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000 := by
    rw [rD_eq]; simp only [negDPoly, eval2_add, eval2_sub, eval2_const, Int.cast_ofNat]; linarith only [hpU, hsU, hrL]
  have hBR_eq_eval : eval2 (negBRPoly B4_pU B4_sL B4_rL) a b =
      6 * x * (eval2 B4_sL a b - 10000) + 6 * (1 + x) * (eval2 B4_rL a b - eval2 B4_pU a b) := by
    simp only [negBRPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval, hp1]
  have hBC_eq_eval : eval2 (negBCPoly B4_pL B4_sU B4_rL) a b =
      6 * x * (eval2 B4_pL a b - 10000) + 6 * (eval2 B4_rL a b - eval2 B4_sU a b) := by
    simp only [negBCPoly, eval2_add, eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, ha_eval]
  have hBR_ge : eval2 (negBRPoly B4_pU B4_sL B4_rL) a b / 60000 ≤ -rBR x t (53 / 20) := by
    rw [rBR_eq, hBR_eq_eval]; nlinarith only [hx0, hpU, hsL, hrL]
  have hBC_ge : eval2 (negBCPoly B4_pL B4_sU B4_rL) a b / 60000 ≤ -rBC x t (53 / 20) := by
    rw [rBC_eq, hBC_eq_eval]; nlinarith only [hx0, hpL, hsU, hrL]
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 < 1 + 2 * x := by linarith
  have hDsq : (rD x t (53 / 20)) ^ 2 ≤ (eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000) ^ 2 := by
    rw [← neg_sq (rD x t (53 / 20))]; exact pow_le_pow_left₀ (neg_nonneg.mpr hD_neg.le) hD_le 2
  have hBRsq : (eval2 (negBRPoly B4_pU B4_sL B4_rL) a b / 60000) ^ 2 ≤ (rBR x t (53 / 20)) ^ 2 := by
    rw [← neg_sq (rBR x t (53 / 20))]; exact pow_le_pow_left₀ (by positivity) hBR_ge 2
  have hBCsq : (eval2 (negBCPoly B4_pL B4_sU B4_rL) a b / 60000) ^ 2 ≤ (rBC x t (53 / 20)) ^ 2 := by
    rw [← neg_sq (rBC x t (53 / 20))]; exact pow_le_pow_left₀ (by positivity) hBC_ge 2
  have hnumR_pos : 0 ≤ x ^ 2 * (53 / 20) + (1 + 2 * x) * (rU x t (53 / 20) - rW x t (53 / 20)) := by
    nlinarith only [hx0, hu0, hw1, sq_nonneg x]
  have hnumC_pos : 0 ≤ x ^ 2 * (53 / 20) + (1 + x) * (rV x t (53 / 20) - rW x t (53 / 20)) := by
    nlinarith only [hx0, hv0, hw1, sq_nonneg x]
  have hDm_val : 0 < 53 / 20 - eval2 B4_M a b / 1000 := by
    simp only [eval2_sub, eval2_mul, eval2_const, Int.cast_ofNat, hD20] at hDm_pos; linarith only [hDm_pos]
  have hDp_val : 0 < 53 / 20 + eval2 B4_M a b / 1000 := by
    simp only [eval2_add, eval2_mul, eval2_const, Int.cast_ofNat, hD20] at hDp_pos; linarith only [hDp_pos]
  have hR_lt : (rD x t (53 / 20)) ^ 2 * rRow x t (53 / 20) < 53 / 20 - eval2 B4_M a b / 1000 := by
    unfold rRow; rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_ne_zero hBR_neg.ne)]
    simp only [eval2_sub, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNR, hden, hD20] at hP1
    have hP1' : (eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000) ^ 2 *
          (x ^ 2 * (53 / 20) + (1 + 2 * x) * (rU x t (53 / 20) - rW x t (53 / 20))) <
        (53 / 20 - eval2 B4_M a b / 1000) * (eval2 (negBRPoly B4_pU B4_sL B4_rL) a b / 60000) ^ 2 := by
      have hfac : 0 < (77760000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((53 / 20 - eval2 B4_M a b / 1000) * (eval2 (negBRPoly B4_pU B4_sL B4_rL) a b / 60000) ^ 2 -
          (eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000) ^ 2 *
            (x ^ 2 * (53 / 20) + (1 + 2 * x) * (rU x t (53 / 20) - rW x t (53 / 20)))) *
          (77760000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          10 * ((1000 * (20 * (53 / 20)) - 20 * eval2 B4_M a b) *
            (108 * (1 + x) ^ 2 * (1 + 2 * x) * eval2 (negBRPoly B4_pU B4_sL B4_rL) a b ^ 2)) -
          1000 * (eval2 (negDPoly B4_pU B4_sU B4_rL) a b ^ 2 *
            (777600 * (1 + x) ^ 2 * (1 + 2 * x) *
              (x ^ 2 * (53 / 20) + (1 + 2 * x) * (rU x t (53 / 20) - rW x t (53 / 20))))) := by ring
      nlinarith only [hP1, hfac, heq]
    nlinarith only [hP1', mul_le_mul_of_nonneg_left hBRsq hDm_val.le, mul_le_mul_of_nonneg_right hDsq hnumR_pos]
  have hC_lt : (rD x t (53 / 20)) ^ 2 * rCol x t (53 / 20) < 53 / 20 + eval2 B4_M a b / 1000 := by
    unfold rCol; rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_ne_zero hBC_neg.ne)]
    simp only [eval2_sub, eval2_add, eval2_mul, eval2_const, eval2_sq, Int.cast_ofNat, hNC, hden, hD20] at hP2
    have hP2' : (eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000) ^ 2 *
          (x ^ 2 * (53 / 20) + (1 + x) * (rV x t (53 / 20) - rW x t (53 / 20))) <
        (53 / 20 + eval2 B4_M a b / 1000) * (eval2 (negBCPoly B4_pL B4_sU B4_rL) a b / 60000) ^ 2 := by
      have hfac : 0 < (155520000000000000 : ℝ) * (1 + x) ^ 2 * (1 + 2 * x) := by positivity
      have heq : ((53 / 20 + eval2 B4_M a b / 1000) * (eval2 (negBCPoly B4_pL B4_sU B4_rL) a b / 60000) ^ 2 -
          (eval2 (negDPoly B4_pU B4_sU B4_rL) a b / 10000) ^ 2 *
            (x ^ 2 * (53 / 20) + (1 + x) * (rV x t (53 / 20) - rW x t (53 / 20)))) *
          (155520000000000000 * (1 + x) ^ 2 * (1 + 2 * x)) =
          20 * ((1000 * (20 * (53 / 20)) + 20 * eval2 B4_M a b) *
            (108 * (1 + x) ^ 2 * (1 + 2 * x) * eval2 (negBCPoly B4_pL B4_sU B4_rL) a b ^ 2)) -
          1000 * (eval2 (negDPoly B4_pU B4_sU B4_rL) a b ^ 2 *
            (1555200 * (1 + x) ^ 2 * (1 + 2 * x) *
              (x ^ 2 * (53 / 20) + (1 + x) * (rV x t (53 / 20) - rW x t (53 / 20))))) := by ring
      nlinarith only [hP2, hfac, heq]
    nlinarith only [hP2', mul_le_mul_of_nonneg_left hBCsq hDp_val.le, mul_le_mul_of_nonneg_right hDsq hnumC_pos]
  unfold rF2s; linarith

lemma rF1_rF2s_continuousOn {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) :
    ContinuousOn (fun p : ℝ × ℝ => rF1 x p.1 p.2)
      (Set.Icc (tLo x) (tHi x) ×ˢ Set.Icc (1 : ℝ) (53 / 20)) ∧
    ContinuousOn (fun p : ℝ × ℝ => rF2s x p.1 p.2)
      (Set.Icc (tLo x) (tHi x) ×ˢ Set.Icc (1 : ℝ) (53 / 20)) := by
  have hpsi : Continuous psi := by unfold psi; fun_prop
  have hU : Continuous (fun p : ℝ × ℝ => rU x p.1 p.2) := by unfold rU; fun_prop
  have hV : Continuous (fun p : ℝ × ℝ => rV x p.1 p.2) := by unfold rV; fun_prop
  have hW : Continuous (fun p : ℝ × ℝ => rW x p.1 p.2) := by unfold rW; fun_prop
  have hP : Continuous (fun p : ℝ × ℝ => rP x p.1 p.2) := hpsi.comp hU
  have hS : Continuous (fun p : ℝ × ℝ => rS x p.1 p.2) := hpsi.comp hV
  have hR : Continuous (fun p : ℝ × ℝ => rR x p.1 p.2) := hpsi.comp hW
  have hD : Continuous (fun p : ℝ × ℝ => rD x p.1 p.2) := by unfold rD; fun_prop
  have hBR : Continuous (fun p : ℝ × ℝ => rBR x p.1 p.2) := by unfold rBR; fun_prop
  have hBC : Continuous (fun p : ℝ × ℝ => rBC x p.1 p.2) := by unfold rBC; fun_prop
  have hnumR : Continuous (fun p : ℝ × ℝ => x ^ 2 * p.2 + (1 + 2 * x) * (rU x p.1 p.2 - rW x p.1 p.2)) := by
    fun_prop
  have hnumC : Continuous (fun p : ℝ × ℝ => x ^ 2 * p.2 + (1 + x) * (rV x p.1 p.2 - rW x p.1 p.2)) := by
    fun_prop
  have hRow : ∀ p ∈ Set.Icc (tLo x) (tHi x) ×ˢ Set.Icc (1 : ℝ) (53 / 20),
      ContinuousAt (fun q : ℝ × ℝ => rRow x q.1 q.2) p := fun p hp =>
    (hnumR.continuousAt).div (hBR.continuousAt.pow 2)
      (pow_ne_zero 2 (box_signs hx0 hx1 hp.1.1 hp.1.2 hp.2.1 hp.2.2).2.1.ne)
  have hCol : ∀ p ∈ Set.Icc (tLo x) (tHi x) ×ˢ Set.Icc (1 : ℝ) (53 / 20),
      ContinuousAt (fun q : ℝ × ℝ => rCol x q.1 q.2) p := fun p hp =>
    (hnumC.continuousAt).div (hBC.continuousAt.pow 2)
      (pow_ne_zero 2 (box_signs hx0 hx1 hp.1.1 hp.1.2 hp.2.1 hp.2.2).2.2.ne)
  exact ⟨fun p hp => ((hRow p hp).sub (hCol p hp)).continuousWithinAt,
    fun p hp => (((hD.continuousAt.pow 2).mul (((hRow p hp).add (hCol p hp)).div_const 2)).sub
      continuousAt_snd).continuousWithinAt⟩

lemma nested_ivt_2d {F1 F2 : ℝ → ℝ → ℝ} {t0 t1 d0 d1 : ℝ}
    (ht : t0 ≤ t1) (hd : d0 ≤ d1)
    (hc1 : ContinuousOn (fun p : ℝ × ℝ => F1 p.1 p.2) (Set.Icc t0 t1 ×ˢ Set.Icc d0 d1))
    (hc2 : ContinuousOn (fun p : ℝ × ℝ => F2 p.1 p.2) (Set.Icc t0 t1 ×ˢ Set.Icc d0 d1))
    (hanti : ∀ d ∈ Set.Icc d0 d1, StrictAntiOn (fun t => F1 t d) (Set.Icc t0 t1))
    (hB1 : ∀ d ∈ Set.Icc d0 d1, 0 < F1 t0 d)
    (hB2 : ∀ d ∈ Set.Icc d0 d1, F1 t1 d < 0)
    (hB3 : ∀ t ∈ Set.Icc t0 t1, 0 < F2 t d0)
    (hB4 : ∀ t ∈ Set.Icc t0 t1, F2 t d1 < 0) :
    ∃ t d : ℝ, t ∈ Set.Icc t0 t1 ∧ d ∈ Set.Icc d0 d1 ∧ F1 t d = 0 ∧ F2 t d = 0 := by
  classical
  have hex_t : ∀ d ∈ Set.Icc d0 d1, ∃ t ∈ Set.Icc t0 t1, F1 t d = 0 := fun d hd' =>
    intermediate_value_Icc' ht
      (hc1.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht' => ⟨ht', hd'⟩))
      ⟨(hB2 d hd').le, (hB1 d hd').le⟩
  have hex_tStar : ∃ tStar : ℝ → ℝ,
      (∀ d ∈ Set.Icc d0 d1, tStar d ∈ Set.Icc t0 t1) ∧
      (∀ d ∈ Set.Icc d0 d1, F1 (tStar d) d = 0) :=
    ⟨fun d => if hd' : d ∈ Set.Icc d0 d1 then (hex_t d hd').choose else t0,
     fun d hd' => by simp only [dif_pos hd']; exact (hex_t d hd').choose_spec.1,
     fun d hd' => by simp only [dif_pos hd']; exact (hex_t d hd').choose_spec.2⟩
  obtain ⟨tStar, htStar_mem, htStar_zero⟩ := hex_tStar
  have htStar_cont : ContinuousOn tStar (Set.Icc d0 d1) := by
    intro d hd'
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_contra! hnot
    have hseq : ∀ n : ℕ, ∃ d' ∈ Set.Icc d0 d1,
        dist d' d < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (tStar d') (tStar d) := fun n =>
      hnot (1 / ((n : ℝ) + 1)) (by positivity)
    choose ds hds_mem hds_dist hds_far using hseq
    have hds_tend : Tendsto ds atTop (𝓝 d) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
      refine ⟨N, fun n hn => lt_trans (hds_dist n) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hN' : (1 : ℝ) / r < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have := (div_lt_iff₀ hr).mp hN'
      linarith
    obtain ⟨ts, hts_mem, φ, hφ_mono, hφ_tend⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => htStar_mem (ds n) (hds_mem n))
    have hpair_tend : Tendsto (fun n => (tStar (ds (φ n)), ds (φ n))) atTop (𝓝 (ts, d)) :=
      hφ_tend.prodMk_nhds (hds_tend.comp hφ_mono.tendsto_atTop)
    have hF1_tend : Tendsto (fun n => F1 (tStar (ds (φ n))) (ds (φ n))) atTop (𝓝 (F1 ts d)) :=
      (hc1 (ts, d) ⟨hts_mem, hd'⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_tend
          (Eventually.of_forall fun n => ⟨htStar_mem _ (hds_mem _), hds_mem _⟩))
    have hF1_zero_seq : (fun n => F1 (tStar (ds (φ n))) (ds (φ n))) = fun _ => 0 := by
      funext n; exact htStar_zero _ (hds_mem _)
    rw [hF1_zero_seq] at hF1_tend
    have hts_zero : F1 ts d = 0 := tendsto_nhds_unique hF1_tend tendsto_const_nhds
    have hts_eq : ts = tStar d :=
      (hanti d hd').injOn hts_mem (htStar_mem d hd') (hts_zero.trans (htStar_zero d hd').symm)
    subst hts_eq
    have hdist_tend : Tendsto (fun n => dist (tStar (ds (φ n))) (tStar d)) atTop (𝓝 0) := by
      have h := hφ_tend.dist (tendsto_const_nhds (x := tStar d))
      rwa [dist_self] at h
    have hge_zero : ε ≤ 0 := ge_of_tendsto' hdist_tend (fun n => hds_far (φ n))
    linarith
  have hcont_g : ContinuousOn (fun d => F2 (tStar d) d) (Set.Icc d0 d1) :=
    hc2.comp (htStar_cont.prodMk continuousOn_id) (fun d hd' => ⟨htStar_mem d hd', hd'⟩)
  obtain ⟨dStar, hdStar, hg_zero⟩ := intermediate_value_Icc' hd hcont_g
    ⟨(hB4 (tStar d1) (htStar_mem d1 ⟨hd, le_rfl⟩)).le,
     (hB3 (tStar d0) (htStar_mem d0 ⟨le_rfl, hd⟩)).le⟩
  exact ⟨tStar dStar, dStar, htStar_mem dStar hdStar, hdStar, htStar_zero dStar hdStar, hg_zero⟩

lemma rect_exists_root {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 6) :
    ∃ t d : ℝ, t ∈ Set.Icc (tLo x) (tHi x) ∧ d ∈ Set.Icc (1 : ℝ) (53 / 20) ∧
      rF1 x t d = 0 ∧ rF2s x t d = 0 := by
  obtain ⟨hc1, hc2⟩ := rF1_rF2s_continuousOn hx0 hx1
  exact nested_ivt_2d (by unfold tLo tHi; linarith) (by norm_num) hc1 hc2
    (fun d hd => rF1_strictAntiOn hx0 hx1 hd.1 hd.2)
    (fun d hd => boundary_B1 hx0 hx1 hd.1 hd.2)
    (fun d hd => boundary_B2 hx0 hx1 hd.1 hd.2)
    (fun t ht => boundary_B3 hx0 hx1 ht.1 ht.2)
    (fun t ht => boundary_B4 hx0 hx1 ht.1 ht.2)

lemma rect_exists_ge_seven (q : ℕ) (hq : 7 ≤ q) :
    ∃ K : ShapeMatrix (q * (q + 1) - 1), HasRegularMorley K ∧ NoReflection K := by
  have hqR : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let x : ℝ := 1 / ((q : ℝ) - 1)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 6 := by
    dsimp [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + rY x := by unfold rY; positivity
  obtain ⟨t0, dStar, ht0, hdStar, hf1_zero, hg_zero⟩ := rect_exists_root hx0 hx1
  have hrow_eq_col : rRow x t0 dStar = rCol x t0 dStar := sub_eq_zero.mp hf1_zero
  have hD2_col : (rD x t0 dStar) ^ 2 * rCol x t0 dStar = dStar := by
    unfold rF2s at hg_zero
    rw [hrow_eq_col] at hg_zero
    linarith
  have hD2_row : (rD x t0 dStar) ^ 2 * rRow x t0 dStar = dStar := by
    rw [hrow_eq_col]; exact hD2_col
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hw0, hw1⟩, ⟨hp0, _⟩, ⟨hs0, _⟩, ⟨_, hr1⟩, hrp, hrs⟩ :=
    box_ranges hx0 hx1 ht0.1 ht0.2 hdStar.1 hdStar.2
  obtain ⟨hD_neg, hBR_neg, hBC_neg⟩ := box_signs hx0 hx1 ht0.1 ht0.2 hdStar.1 hdStar.2
  have hlam : 1 + x = (((q + 1 : ℕ) : ℝ) - 1) * x := by
    push_cast; dsimp [x]; field_simp [(show (q : ℝ) - 1 ≠ 0 by linarith)]; ring
  have hny : (((q + 1 : ℕ) : ℝ) - 1) * rY x = 1 := by
    push_cast; dsimp [rY, x]; field_simp [(show (q : ℝ) - 1 ≠ 0 by linarith), (show (q : ℝ) ≠ 0 by linarith)]; ring
  have hmx : ((q : ℝ) - 1) * x = 1 := by
    dsimp [x]; field_simp [(show (q : ℝ) - 1 ≠ 0 by linarith)]
  apply rect_matrix (by omega : 3 ≤ q) (by omega : 3 ≤ q + 1)
    hmx hny hlam (t := t0) (d := dStar)
    (p := rP x t0 dStar) (s := rS x t0 dStar) (r := rR x t0 dStar)
    (u := rU x t0 dStar) (v := rV x t0 dStar) (w := rW x t0 dStar)
  · unfold rU; field_simp [h1x.ne']
  · unfold rV; field_simp [h1y.ne']
  · rfl
  · exact (psi_spec (by linarith) (by linarith)).2.2.symm
  · exact (psi_spec (by linarith) (by linarith)).2.2.symm
  · exact (psi_spec (by linarith) (by linarith)).2.2.symm
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith [hdStar.1]
  · exact hD_neg.ne
  · have h12 : 1 + x + x = 1 + 2 * x := by ring
    rw [h12]; exact hBR_neg.ne
  · exact hBC_neg.ne
  · have h12 : 1 + x + x = 1 + 2 * x := by ring
    rw [h12]
    dsimp only [rRow, rBR, rD] at hD2_row
    rw [← mul_div_assoc] at hD2_row
    exact hD2_row
  · dsimp only [rCol, rBC, rD] at hD2_col
    rw [← mul_div_assoc] at hD2_col
    exact hD2_col

end RectGeSeven

end OMA_H1_Proof

namespace OMA_H1_Part2

noncomputable def phi (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2

section SchemeBanach

noncomputable def schemeLam {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  1 + ∑ j : Fin d, P i j.succ * x j.castSucc

noncomputable def schemeMu {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  1 + ∑ j : Fin d, P i j.succ * phi (x j.castSucc)

noncomputable def schemeF {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if i = 0 then schemeMu P x 0
  else schemeMu P x i - x (Fin.last d) * (schemeLam P x i) ^ 2

noncomputable def schemeJ {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x0 : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) : ℝ :=
  if h : j.val < d then
    let jj : Fin d := ⟨j.val, h⟩
    if i = 0 then P 0 jj.succ * ((3 - 3 * (x0 jj.castSucc) ^ 2) / 2)
    else P i jj.succ * ((3 - 3 * (x0 jj.castSucc) ^ 2) / 2) -
      2 * x0 (Fin.last d) * schemeLam P x0 i * P i jj.succ
  else
    if i = 0 then 0 else -(schemeLam P x0 i) ^ 2

noncomputable def schemeRem {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x0 : Fin (d + 1) → ℝ) (δ : ℝ) (i : Fin (d + 1)) : ℝ :=
  let phiRem := ∑ j : Fin d, |P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ)
  if i = 0 then phiRem
  else
    let S := ∑ j : Fin d, |P i j.succ|
    let l0 := |schemeLam P x0 i|
    let L0 := |x0 (Fin.last d)|
    phiRem + S * (δ * (2 * l0 + 2 * S * δ) + L0 * (2 * S * δ)) + S * δ * (2 * l0 + S * δ)

lemma phi_sub_lin_bound {a b a0 δ : ℝ} (hδ : 0 ≤ δ)
    (ha : |a - a0| ≤ δ) (hb : |b - a0| ≤ δ) :
    |phi a - phi b - ((3 - 3 * a0 ^ 2) / 2) * (a - b)| ≤
      ((3 / 2 : ℝ) * (2 * |a0| + δ) * δ) * |a - b| := by
  have heq : phi a - phi b - ((3 - 3 * a0 ^ 2) / 2) * (a - b) =
      -((a - b) / 2) * ((a - a0) * (a + a0) + ((a - a0) * b + a0 * (b - a0)) + (b - a0) * (b + a0)) := by
    unfold phi; ring
  rw [heq, abs_mul, abs_neg, abs_div, abs_two]
  have ha_abs : |a| ≤ |a0| + δ := by
    have := abs_add_le (a - a0) a0; rw [sub_add_cancel] at this; linarith
  have hb_abs : |b| ≤ |a0| + δ := by
    have := abs_add_le (b - a0) a0; rw [sub_add_cancel] at this; linarith
  have h1 : |(a - a0) * (a + a0)| ≤ δ * (2 * |a0| + δ) := by
    rw [abs_mul]
    exact mul_le_mul ha (le_trans (abs_add_le a a0) (by linarith)) (abs_nonneg _) hδ
  have h2 : |(a - a0) * b + a0 * (b - a0)| ≤ δ * (2 * |a0| + δ) := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have t1 : |a - a0| * |b| ≤ δ * (|a0| + δ) :=
      mul_le_mul ha hb_abs (abs_nonneg _) hδ
    have t2 : |a0| * |b - a0| ≤ |a0| * δ :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    linarith
  have h3 : |(b - a0) * (b + a0)| ≤ δ * (2 * |a0| + δ) := by
    rw [abs_mul]
    exact mul_le_mul hb (le_trans (abs_add_le b a0) (by linarith)) (abs_nonneg _) hδ
  have hsum : |(a - a0) * (a + a0) + ((a - a0) * b + a0 * (b - a0)) + (b - a0) * (b + a0)| ≤
      3 * (2 * |a0| + δ) * δ := by
    have t := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg (a - b)) (by norm_num : (0 : ℝ) ≤ 2))
  linarith

lemma sum_fin_succ_split {d : ℕ} (f : Fin (d + 1) → ℝ) :
    ∑ j : Fin (d + 1), f j = (∑ j : Fin d, f j.castSucc) + f (Fin.last d) :=
  Fin.sum_univ_castSucc f

lemma schemeF_sub_J_bound {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x0 x y : Fin (d + 1) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ j, |x j - x0 j| ≤ δ) (hy : ∀ j, |y j - x0 j| ≤ δ) (i : Fin (d + 1)) :
    |schemeF P x i - schemeF P y i - ∑ j, schemeJ P x0 i j * (x j - y j)| ≤
      schemeRem P x0 δ i * ‖x - y‖ := by
  have hxy : ∀ j, |x j - y j| ≤ ‖x - y‖ := fun j => by
    simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
  have hmu_diff : schemeMu P x i - schemeMu P y i -
      ∑ j : Fin d, P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc) =
      ∑ j : Fin d, P i j.succ * (phi (x j.castSucc) - phi (y j.castSucc) -
        ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc)) := by
    unfold schemeMu
    rw [show (1 + ∑ j : Fin d, P i j.succ * phi (x j.castSucc)) -
        (1 + ∑ j : Fin d, P i j.succ * phi (y j.castSucc)) -
        ∑ j : Fin d, P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc) =
        ∑ j : Fin d, (P i j.succ * phi (x j.castSucc) - P i j.succ * phi (y j.castSucc) -
          P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc)) by
      simp only [Finset.sum_sub_distrib]; ring]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hphi_bound : |schemeMu P x i - schemeMu P y i -
      ∑ j : Fin d, P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc)| ≤
      (∑ j : Fin d, |P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ)) * ‖x - y‖ := by
    rw [hmu_diff, Finset.sum_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have hb := phi_sub_lin_bound hδ (hx j.castSucc) (hy j.castSucc)
    have h1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (P i j.succ))
    have h2 : |P i j.succ| * (((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ) * |x j.castSucc - y j.castSucc|) ≤
        |P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ) * ‖x - y‖ := by
      have hc : 0 ≤ |P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ) := by positivity
      calc |P i j.succ| * (((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ) * |x j.castSucc - y j.castSucc|)
          = (|P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ)) * |x j.castSucc - y j.castSucc| := by ring
        _ ≤ (|P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (hxy j.castSucc) hc
    exact le_trans h1 h2
  by_cases hi : i = 0
  · subst hi
    have hJ : ∑ j, schemeJ P x0 0 j * (x j - y j) =
        ∑ j : Fin d, P 0 j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc) := by
      rw [sum_fin_succ_split]
      have hlast : schemeJ P x0 0 (Fin.last d) = 0 := by simp [schemeJ]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [schemeJ, j.isLt]
    simpa [schemeF, schemeRem, hJ] using hphi_bound
  · have hJ : ∑ j, schemeJ P x0 i j * (x j - y j) =
        (∑ j : Fin d, P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc)) -
        (2 * x0 (Fin.last d) * schemeLam P x0 i * (schemeLam P x i - schemeLam P y i) +
          (schemeLam P x0 i) ^ 2 * (x (Fin.last d) - y (Fin.last d))) := by
      rw [sum_fin_succ_split]
      have hlast : schemeJ P x0 i (Fin.last d) = -(schemeLam P x0 i) ^ 2 := by simp [schemeJ, hi]
      rw [hlast]
      have hcast : ∀ j : Fin d, schemeJ P x0 i j.castSucc * (x j.castSucc - y j.castSucc) =
          P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc) -
          2 * x0 (Fin.last d) * schemeLam P x0 i * (P i j.succ * (x j.castSucc - y j.castSucc)) := by
        intro j; simp [schemeJ, hi, j.isLt]; ring
      simp_rw [hcast, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hlam_diff : schemeLam P x i - schemeLam P y i =
          ∑ j : Fin d, P i j.succ * (x j.castSucc - y j.castSucc) := by
        unfold schemeLam
        rw [show (1 + ∑ j : Fin d, P i j.succ * x j.castSucc) -
            (1 + ∑ j : Fin d, P i j.succ * y j.castSucc) =
            ∑ j : Fin d, (P i j.succ * x j.castSucc - P i j.succ * y j.castSucc) by
          simp only [Finset.sum_sub_distrib]; ring]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlam_diff]; ring
    set lx := schemeLam P x i
    set ly := schemeLam P y i
    set l0 := schemeLam P x0 i
    set Lx := x (Fin.last d)
    set Ly := y (Fin.last d)
    set L0 := x0 (Fin.last d)
    set S := ∑ j : Fin d, |P i j.succ|
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hlx0 : |lx - l0| ≤ S * δ := by
      have h1 : lx - l0 = ∑ j : Fin d, P i j.succ * (x j.castSucc - x0 j.castSucc) := by
        dsimp [lx, l0, schemeLam]
        rw [show (1 + ∑ j : Fin d, P i j.succ * x j.castSucc) -
            (1 + ∑ j : Fin d, P i j.succ * x0 j.castSucc) =
            ∑ j : Fin d, (P i j.succ * x j.castSucc - P i j.succ * x0 j.castSucc) by
          simp only [Finset.sum_sub_distrib]; ring]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j.castSucc) (abs_nonneg _)
    have hly0 : |ly - l0| ≤ S * δ := by
      have h1 : ly - l0 = ∑ j : Fin d, P i j.succ * (y j.castSucc - x0 j.castSucc) := by
        dsimp [ly, l0, schemeLam]
        rw [show (1 + ∑ j : Fin d, P i j.succ * y j.castSucc) -
            (1 + ∑ j : Fin d, P i j.succ * x0 j.castSucc) =
            ∑ j : Fin d, (P i j.succ * y j.castSucc - P i j.succ * x0 j.castSucc) by
          simp only [Finset.sum_sub_distrib]; ring]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy j.castSucc) (abs_nonneg _)
    have hlxy : |lx - ly| ≤ S * ‖x - y‖ := by
      have h1 : lx - ly = ∑ j : Fin d, P i j.succ * (x j.castSucc - y j.castSucc) := by
        dsimp [lx, ly, schemeLam]
        rw [show (1 + ∑ j : Fin d, P i j.succ * x j.castSucc) -
            (1 + ∑ j : Fin d, P i j.succ * y j.castSucc) =
            ∑ j : Fin d, (P i j.succ * x j.castSucc - P i j.succ * y j.castSucc) by
          simp only [Finset.sum_sub_distrib]; ring]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxy j.castSucc) (abs_nonneg _)
    have hquad_alg : (Lx * lx ^ 2 - Ly * ly ^ 2) -
        (2 * L0 * l0 * (lx - ly) + l0 ^ 2 * (Lx - Ly)) =
        (Lx - Ly) * ((lx - l0) * (lx + l0)) +
        (lx - ly) * ((Ly - L0) * (lx + ly) + L0 * ((lx - l0) + (ly - l0))) := by ring
    have hlx_abs : |lx| ≤ |l0| + S * δ := by
      have := abs_add_le (lx - l0) l0; rw [sub_add_cancel] at this; linarith
    have hly_abs : |ly| ≤ |l0| + S * δ := by
      have := abs_add_le (ly - l0) l0; rw [sub_add_cancel] at this; linarith
    have ht1 : |(Lx - Ly) * ((lx - l0) * (lx + l0))| ≤ S * δ * (2 * |l0| + S * δ) * ‖x - y‖ := by
      rw [abs_mul, abs_mul]
      have h1 : |lx - l0| * |lx + l0| ≤ (S * δ) * (2 * |l0| + S * δ) :=
        mul_le_mul hlx0 (le_trans (abs_add_le lx l0) (by linarith)) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hxy (Fin.last d)) h1 (by positivity) (norm_nonneg _)
      linarith
    have ht2 : |(lx - ly) * ((Ly - L0) * (lx + ly) + L0 * ((lx - l0) + (ly - l0)))| ≤
        S * (δ * (2 * |l0| + 2 * S * δ) + |L0| * (2 * S * δ)) * ‖x - y‖ := by
      rw [abs_mul]
      have hmid : |(Ly - L0) * (lx + ly) + L0 * ((lx - l0) + (ly - l0))| ≤
          δ * (2 * |l0| + 2 * S * δ) + |L0| * (2 * S * δ) := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (hy (Fin.last d)) (le_trans (abs_add_le lx ly) (by linarith))
            (abs_nonneg _) hδ
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (by linarith)) (abs_nonneg _)
      have h2 := mul_le_mul hlxy hmid (abs_nonneg _) (by positivity)
      linarith
    have hsplit : schemeF P x i - schemeF P y i - ∑ j, schemeJ P x0 i j * (x j - y j) =
        (schemeMu P x i - schemeMu P y i -
          ∑ j : Fin d, P i j.succ * ((3 - 3 * (x0 j.castSucc) ^ 2) / 2) * (x j.castSucc - y j.castSucc)) -
        ((Lx * lx ^ 2 - Ly * ly ^ 2) - (2 * L0 * l0 * (lx - ly) + l0 ^ 2 * (Lx - Ly))) := by
      simp only [schemeF, hi, ↓reduceIte, hJ]; ring
    rw [hsplit]
    have hrem : schemeRem P x0 δ i =
        (∑ j : Fin d, |P i j.succ| * ((3 / 2 : ℝ) * (2 * |x0 j.castSucc| + δ) * δ)) +
        S * (δ * (2 * |l0| + 2 * S * δ) + |L0| * (2 * S * δ)) +
        S * δ * (2 * |l0| + S * δ) := by
      simp [schemeRem, hi, S, l0, L0]
    rw [hrem]
    have hquad_bound : |(Lx * lx ^ 2 - Ly * ly ^ 2) - (2 * L0 * l0 * (lx - ly) + l0 ^ 2 * (Lx - Ly))| ≤
        (S * (δ * (2 * |l0| + 2 * S * δ) + |L0| * (2 * S * δ)) + S * δ * (2 * |l0| + S * δ)) * ‖x - y‖ := by
      rw [hquad_alg]
      have := le_trans (abs_add_le _ _) (add_le_add ht1 ht2)
      linarith
    have := le_trans (abs_sub _ _) (add_le_add hphi_bound hquad_bound)
    linarith

theorem exists_scheme_root {d : ℕ} (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (x0 : Fin (d + 1) → ℝ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ i, |∑ j, A i j * schemeF P x0 j| ≤ δ / 2)
    (hIAJ : ∀ i, ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j| ≤ 1 / 10)
    (hAR : ∀ i, ∑ m, |A i m| * schemeRem P x0 δ m ≤ 2 / 5) :
    ∃ x : Fin (d + 1) → ℝ, (∀ j, |x j - x0 j| ≤ δ) ∧ ∀ i, schemeF P x i = 0 := by
  let B : Set (Fin (d + 1) → ℝ) := Metric.closedBall x0 δ
  let G : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i => x i - ∑ j, A i j * schemeF P x j
  have hmem : ∀ {x : Fin (d + 1) → ℝ}, x ∈ B ↔ ∀ j, |x j - x0 j| ≤ δ := by
    intro x
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
    simp [Pi.sub_apply, Real.norm_eq_abs]
  have hlip : ∀ x ∈ B, ∀ y ∈ B, ‖G x - G y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    have hdiff : G x i - G y i =
        (∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j) * (x j - y j)) -
        (∑ m, A i m * (schemeF P x m - schemeF P y m - ∑ j, schemeJ P x0 m j * (x j - y j))) := by
      dsimp [G]
      have hswap : (∑ j, (∑ m, A i m * schemeJ P x0 m j) * (x j - y j)) =
          ∑ m, A i m * ∑ j, schemeJ P x0 m j * (x j - y j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ m, A i m * (schemeF P x m - schemeF P y m - ∑ j, schemeJ P x0 m j * (x j - y j))) =
          (∑ m, A i m * schemeF P x m) - (∑ m, A i m * schemeF P y m) -
          (∑ m, A i m * ∑ j, schemeJ P x0 m j * (x j - y j)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h2, hswap]
      ring
    rw [hdiff]
    have ht1 : |∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j) * (x j - y j)| ≤
        (1 / 10 : ℝ) * ‖x - y‖ := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j, |((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j) * (x j - y j)| ≤
          (∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j|) * ‖x - y‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hxy : |x j - y j| ≤ ‖x - y‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
        exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
      exact le_trans hle (mul_le_mul_of_nonneg_right (hIAJ i) (norm_nonneg _))
    have ht2 : |∑ m, A i m * (schemeF P x m - schemeF P y m - ∑ j, schemeJ P x0 m j * (x j - y j))| ≤
        (2 / 5 : ℝ) * ‖x - y‖ := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ m, |A i m * (schemeF P x m - schemeF P y m - ∑ j, schemeJ P x0 m j * (x j - y j))| ≤
          (∑ m, |A i m| * schemeRem P x0 δ m) * ‖x - y‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (schemeF_sub_J_bound P x0 x y hδ.le (hmem.mp hx) (hmem.mp hy) m) (abs_nonneg _)
      exact le_trans hle (mul_le_mul_of_nonneg_right (hAR i) (norm_nonneg _))
    have htri := le_trans (abs_sub _ _) (add_le_add ht1 ht2)
    linarith
  have hmaps : ∀ x ∈ B, G x ∈ B := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hGx0 : ‖G x0 - x0‖ ≤ δ / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      simpa [G, Pi.sub_apply, Real.norm_eq_abs] using hstep i
    have hx0B : x0 ∈ B := Metric.mem_closedBall_self hδ.le
    have hxx0 : ‖x - x0‖ ≤ δ := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
    calc ‖G x - x0‖ = ‖(G x - G x0) + (G x0 - x0)‖ := by congr 1; abel
      _ ≤ ‖G x - G x0‖ + ‖G x0 - x0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖x - x0‖ + δ / 2 := add_le_add (hlip x hx x0 hx0B) hGx0
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by linarith
      _ = δ := by ring
  let g : B → B := fun z => ⟨G z.1, hmaps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) g := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    simpa [g, Subtype.dist_eq, dist_eq_norm] using hlip a.1 a.2 b.1 b.2
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨x0, Metric.mem_closedBall_self hδ.le⟩⟩
  let xB : B := hcontr.fixedPoint g
  have hfix : g xB = xB := hcontr.fixedPoint_isFixedPt
  have hAF : A.mulVec (schemeF P xB.1) = 0 := by
    funext i
    have hi := congrFun (congrArg Subtype.val hfix) i
    dsimp [g, G] at hi
    change ∑ j, A i j * schemeF P xB.1 j = 0
    linarith
  have hAJ_inj : Function.Injective ((A * Matrix.of (schemeJ P x0)).mulVecLin) := by
    intro u v huv
    by_contra hne
    have hsub : (A * Matrix.of (schemeJ P x0)).mulVec (u - v) = 0 := by
      have : (A * Matrix.of (schemeJ P x0)).mulVecLin (u - v) = 0 := by
        rw [map_sub, huv, sub_self]
      exact this
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨i, hi⟩ : ∃ i, ‖u - v‖ ≤ |(u - v) i| := by
      by_contra! hall
      have hmax : ‖u - v‖ < ‖u - v‖ := by
        have hle : ∀ i, ‖(u - v) i‖ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j => ‖(u - v) j‖) :=
          fun i => Finset.le_sup' (fun j => ‖(u - v) j‖) (Finset.mem_univ i)
        obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => ‖(u - v) j‖)
        have : ‖u - v‖ ≤ ‖(u - v) j0‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro k; rw [← hj0]; exact hle k
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt this (hall j0)
      exact lt_irrefl _ hmax
    have hdiff_i : (u - v) i =
        ∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j) * (u - v) j := by
      have h0 := congrFun hsub i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Pi.zero_apply] at h0
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith
    have hbound : |(u - v) i| ≤ (1 / 10 : ℝ) * ‖u - v‖ := by
      rw [hdiff_i]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hle : ∑ j, |((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j) * (u - v) j| ≤
          (∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j|) * ‖u - v‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j) (abs_nonneg _)
      exact le_trans hle (mul_le_mul_of_nonneg_right (hIAJ i) (norm_nonneg _))
    linarith
  have hAJ_surj : Function.Surjective ((A * Matrix.of (schemeJ P x0)).mulVecLin) :=
    LinearMap.injective_iff_surjective.mp hAJ_inj
  have hA_surj : Function.Surjective A.mulVecLin := by
    intro w
    obtain ⟨v, hv⟩ := hAJ_surj w
    refine ⟨(Matrix.of (schemeJ P x0)).mulVec v, ?_⟩
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using hv
  have hA_inj : Function.Injective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hA_surj
  have hF0 : schemeF P xB.1 = 0 := hA_inj (by simpa [Matrix.mulVecLin_apply] using hAF)
  exact ⟨xB.1, hmem.mp xB.2, fun i => congrFun hF0 i⟩

-- Pure integer scaled checker using computable List.finRange!
def phiZ (z : ℤ) : ℤ := 3 * 1000000000000 * z - z ^ 3

def lam0Z {d : ℕ} (DP : ℤ) (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (i : Fin (d + 1)) : ℤ :=
  DP * 1000000 + ∑ j : Fin d, PZ i j.succ * x0Z j.castSucc

def FZ {d : ℕ} (DP : ℤ) (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (i : Fin (d + 1)) : ℤ :=
  if i = 0 then DP * (2 * DP * 1000000000000000000 + ∑ j : Fin d, PZ 0 j.succ * phiZ (x0Z j.castSucc))
  else DP * (2 * DP * 1000000000000000000 + ∑ j : Fin d, PZ i j.succ * phiZ (x0Z j.castSucc)) -
    2 * x0Z (Fin.last d) * (lam0Z DP PZ x0Z i) ^ 2

def JZ {d : ℕ} (DP : ℤ) (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) : ℤ :=
  if h : j.val < d then
    let jj : Fin d := ⟨j.val, h⟩
    if i = 0 then DP * PZ 0 jj.succ * (3 * 1000000000000 - 3 * (x0Z jj.castSucc) ^ 2)
    else DP * PZ i jj.succ * (3 * 1000000000000 - 3 * (x0Z jj.castSucc) ^ 2) -
      4 * x0Z (Fin.last d) * lam0Z DP PZ x0Z i * PZ i jj.succ
  else
    if i = 0 then 0 else -2 * (lam0Z DP PZ x0Z i) ^ 2

def remZ {d : ℕ} (DP : ℤ) (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (i : Fin (d + 1)) : ℤ :=
  let phiR := DP * ∑ j : Fin d, |PZ i j.succ| * 3 * (2 * |x0Z j.castSucc| + 50) * 50
  if i = 0 then phiR
  else
    let S := ∑ j : Fin d, |PZ i j.succ|
    let l0 := |lam0Z DP PZ x0Z i|
    let L0 := |x0Z (Fin.last d)|
    phiR + 2 * S * 50 * (2 * l0 + 2 * S * 50) + 4 * S ^ 2 * L0 * 50 + 2 * S * 50 * (2 * l0 + S * 50)

def checkSchemeScaled {d : ℕ} (DP : ℤ) (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (AZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (stepMul iajMul arNum arDen : ℤ) : Bool :=
  ((List.finRange (d + 1)).all fun i =>
    stepMul * |∑ j : Fin (d + 1), AZ i j * FZ DP PZ x0Z j| ≤
      2 * DP * DP * 10000000000000000000000) &&
  ((List.finRange (d + 1)).all fun i =>
    iajMul * ∑ j : Fin (d + 1),
        |(if i = j then 2 * DP * DP * 10000000000000000 else 0) -
          ∑ m : Fin (d + 1), AZ i m * JZ DP PZ x0Z m j| ≤
      2 * DP * DP * 10000000000000000) &&
  ((List.finRange (d + 1)).all fun i =>
    arDen * ∑ m : Fin (d + 1), |AZ i m| * remZ DP PZ x0Z m ≤
      arNum * (2 * DP * DP * 10000000000000000))

lemma checkSchemeScaled_bounds {d : ℕ} {DP : ℤ} (hDP : 0 < DP)
    (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (AZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    {stepMul iajMul arNum arDen : ℤ}
    (hsm : 0 < stepMul) (him : 0 < iajMul) (had : 0 < arDen)
    (hchk : checkSchemeScaled DP PZ x0Z AZ stepMul iajMul arNum arDen = true) :
    let P : Fin (d + 1) → Fin (d + 1) → ℝ := fun i j => (PZ i j : ℝ) / (DP : ℝ)
    let x0 : Fin (d + 1) → ℝ := fun j => (x0Z j : ℝ) / 1000000
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => (AZ i j : ℝ) / 10000
    (∀ i, |∑ j, A i j * schemeF P x0 j| ≤ 1 / (stepMul : ℝ)) ∧
    (∀ i, ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j| ≤ 1 / (iajMul : ℝ)) ∧
    (∀ i, ∑ m, |A i m| * schemeRem P x0 (1 / 20000) m ≤ (arNum : ℝ) / (arDen : ℝ)) := by
  intro P x0 A
  simp only [checkSchemeScaled, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, decide_eq_true_eq] at hchk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk
  have hDP_pos : (0 : ℝ) < (DP : ℝ) := by exact_mod_cast hDP
  have hDP_ne : (DP : ℝ) ≠ 0 := hDP_pos.ne'
  have hlam : ∀ i, schemeLam P x0 i = (lam0Z DP PZ x0Z i : ℝ) / ((DP : ℝ) * 1000000) := by
    intro i; unfold schemeLam lam0Z P x0
    push_cast; rw [add_div, Finset.sum_div]
    congr 1
    · field_simp [hDP_ne]
    · refine Finset.sum_congr rfl fun j _ => by ring
  have hphi : ∀ z : ℤ, phi ((z : ℝ) / 1000000) = (phiZ z : ℝ) / (2 * 1000000000000000000) := by
    intro z; unfold phi phiZ; push_cast; ring
  have hF : ∀ i, schemeF P x0 i = (FZ DP PZ x0Z i : ℝ) / (2 * (DP : ℝ) ^ 2 * 1000000000000000000) := by
    intro i; unfold schemeF FZ schemeMu P x0
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, hphi]; push_cast
      rw [mul_add, add_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · field_simp [hDP_ne]
      · refine Finset.sum_congr rfl fun j _ => by field_simp [hDP_ne]
    · simp only [hi, ↓reduceIte, hphi]
      have hl := hlam i; dsimp only [P, x0] at hl; rw [hl]
      push_cast
      rw [sub_div, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
      congr 1
      · congr 1
        · field_simp [hDP_ne]
        · refine Finset.sum_congr rfl fun j _ => by field_simp [hDP_ne]
      · field_simp [hDP_ne]; ring
  have hJ : ∀ m j, schemeJ P x0 m j = (JZ DP PZ x0Z m j : ℝ) / (2 * (DP : ℝ) ^ 2 * 1000000000000) := by
    intro m j; unfold schemeJ JZ P x0
    split_ifs with h hm0 hm0
    · push_cast; field_simp [hDP_ne]; ring
    · have hl := hlam m; dsimp only [P, x0] at hl; rw [hl]
      push_cast; field_simp [hDP_ne]; ring
    · simp
    · have hl := hlam m; dsimp only [P, x0] at hl; rw [hl]
      push_cast; field_simp [hDP_ne]; ring
  have hrem : ∀ m, schemeRem P x0 (1 / 20000) m =
      (remZ DP PZ x0Z m : ℝ) / (2 * (DP : ℝ) ^ 2 * 1000000000000) := by
    intro m; unfold schemeRem remZ P x0
    have habsP : ∀ j : Fin d, |(PZ m j.succ : ℝ) / (DP : ℝ)| = |(PZ m j.succ : ℝ)| / (DP : ℝ) := fun j => by
      rw [abs_div, abs_of_pos hDP_pos]
    have habsx : ∀ j : Fin d, |(x0Z j.castSucc : ℝ) / 1000000| = |(x0Z j.castSucc : ℝ)| / 1000000 := fun j => by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000000 by norm_num)]
    have hphiR : (∑ j : Fin d, |(PZ m j.succ : ℝ) / (DP : ℝ)| *
          (3 / 2 * (2 * |(x0Z j.castSucc : ℝ) / 1000000| + 1 / 20000) * (1 / 20000))) =
        ((DP : ℝ) * ∑ j : Fin d, |(PZ m j.succ : ℝ)| * 3 * (2 * |(x0Z j.castSucc : ℝ)| + 50) * 50) /
          (2 * (DP : ℝ) ^ 2 * 1000000000000) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [habsP j, habsx j]; field_simp [hDP_ne]; ring
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      rw [hphiR]; push_cast; rfl
    · simp only [hm, ↓reduceIte]
      have hl := hlam m; dsimp only [P, x0] at hl; rw [hl]
      have hS : ∑ j : Fin d, |(PZ m j.succ : ℝ) / (DP : ℝ)| =
          (∑ j : Fin d, |(PZ m j.succ : ℝ)|) / (DP : ℝ) := by
        simp_rw [habsP, ← Finset.sum_div]
      have hl0 : |(lam0Z DP PZ x0Z m : ℝ) / ((DP : ℝ) * 1000000)| =
          |(lam0Z DP PZ x0Z m : ℝ)| / ((DP : ℝ) * 1000000) := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < (DP : ℝ) * 1000000 by positivity)]
      have hL0 : |(x0Z (Fin.last d) : ℝ) / 1000000| = |(x0Z (Fin.last d) : ℝ)| / 1000000 := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000000 by norm_num)]
      rw [hphiR, hS, hl0, hL0]
      push_cast; field_simp [hDP_ne]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1R : (stepMul : ℝ) * |∑ j, (AZ i j : ℝ) * (FZ DP PZ x0Z j : ℝ)| ≤
        2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000000000 := by
      have := h1 i; exact_mod_cast this
    have hsum : ∑ j, A i j * schemeF P x0 j =
        (∑ j, (AZ i j : ℝ) * (FZ DP PZ x0Z j : ℝ)) /
          (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000000000) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [A]; rw [hF j]; field_simp [hDP_ne]; ring
    have hden : (0 : ℝ) < 2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000000000 := by positivity
    rw [hsum, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by exact_mod_cast hsm)]
    linarith
  · intro i
    have h2R : (iajMul : ℝ) * ∑ j,
        |(if i = j then (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) else 0) -
          ∑ m, (AZ i m : ℝ) * (JZ DP PZ x0Z m j : ℝ)| ≤
        2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000 := by
      have := h2 i; exact_mod_cast this
    have hden : (0 : ℝ) < 2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000 := by positivity
    have hsum : ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P x0 m j| =
        (∑ j, |(if i = j then (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) else 0) -
          ∑ m, (AZ i m : ℝ) * (JZ DP PZ x0Z m j : ℝ)|) /
          (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : ∑ m, A i m * schemeJ P x0 m j =
          (∑ m, (AZ i m : ℝ) * (JZ DP PZ x0Z m j : ℝ)) /
            (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [A]; rw [hJ m j]; field_simp [hDP_ne]; ring
      have h1' : (if i = j then (1 : ℝ) else 0) =
          (if i = j then 2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000 else 0) /
            (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) := by
        split_ifs
        · exact (div_self hden.ne').symm
        · simp
      rw [hm, h1', ← sub_div, abs_div, abs_of_pos hden]
    rw [hsum, div_le_div_iff₀ hden (by exact_mod_cast him)]
    linarith
  · intro i
    have h3R : (arDen : ℝ) * ∑ m, |(AZ i m : ℝ)| * (remZ DP PZ x0Z m : ℝ) ≤
        (arNum : ℝ) * (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) := by
      have := h3 i; exact_mod_cast this
    have hsum : ∑ m, |A i m| * schemeRem P x0 (1 / 20000) m =
        (∑ m, |(AZ i m : ℝ)| * (remZ DP PZ x0Z m : ℝ)) /
          (2 * (DP : ℝ) * (DP : ℝ) * 10000000000000000) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [A]; rw [hrem m, abs_div, abs_of_pos (show (0 : ℝ) < 10000 by norm_num)]; ring
    rw [hsum, div_le_div_iff₀ (by positivity) (by exact_mod_cast had)]
    linarith

lemma exists_scheme_root_int {d : ℕ}
    (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) (AZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (hchk : checkSchemeScaled 1 PZ x0Z AZ 40000 10 2 5 = true) :
    ∃ x : Fin (d + 1) → ℝ,
      (∀ j, |x j - (x0Z j : ℝ) / 1000000| ≤ 1 / 20000) ∧
      ∀ i, schemeF (fun a b => (PZ a b : ℝ)) x i = 0 := by
  have hb := checkSchemeScaled_bounds (by norm_num : (0 : ℤ) < 1) PZ x0Z AZ
    (by norm_num) (by norm_num) (by norm_num) hchk
  have hP : (fun i j => (PZ i j : ℝ) / ((1 : ℤ) : ℝ)) = fun i j => (PZ i j : ℝ) := by
    funext i j; simp
  rw [hP] at hb
  exact exists_scheme_root (fun a b => (PZ a b : ℝ)) (fun j => (x0Z j : ℝ) / 1000000)
    (fun i j => (AZ i j : ℝ) / 10000) (by norm_num : (0 : ℝ) < 1 / 20000)
    (fun i => by have h := hb.1 i; norm_num at h ⊢; linarith)
    (fun i => by have h := hb.2.1 i; norm_num at h ⊢; linarith)
    (fun i => by have h := hb.2.2 i; norm_num at h ⊢; linarith)

end SchemeBanach

section Part2Common

noncomputable def pCenter (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)

lemma pCenter_psd_rank {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K H : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hsym : K.conjTranspose = K) (hdet : K.det ≠ 0)
    (hgram : H = c • (K * pCenter ι * K)) :
    H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
  have center_apply (v : ι → ℝ) (i : ι) :
      ((pCenter ι).mulVec v) i = v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j := by
    dsimp only [pCenter]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change v i - (∑ j, (Fintype.card ι : ℝ)⁻¹ * v j) = _
    rw [Finset.mul_sum]
  have center_ker : (pCenter ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ j, v j, ?_⟩
      funext i
      have hi := congrFun hv i; rw [center_apply] at hi
      simpa using (sub_eq_zero.mp hi).symm
    · rintro ⟨c, rfl⟩
      funext i; rw [center_apply]
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul, hcard]
  have center_rank : (pCenter ι).rank = Fintype.card ι - 1 := by
    have H := (pCenter ι).mulVecLin.finrank_range_add_finrank_ker
    rw [center_ker, finrank_span_singleton (by exact one_ne_zero),
      Module.finrank_fintype_fun_eq_card] at H
    change Module.finrank ℝ (LinearMap.range _) = _
    omega
  have center_symm : (pCenter ι).conjTranspose = pCenter ι := by
    ext i j; simp [pCenter, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have center_idem : pCenter ι * pCenter ι = pCenter ι := by
    let A : Matrix ι ι ℝ := Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hA : A * A = A := by
      ext i j; rw [Matrix.mul_apply]; simp [A, nsmul_eq_mul, hcard]
    change (1 - A) * (1 - A) = 1 - A
    rw [sub_mul, mul_sub A, one_mul, mul_one, hA, sub_self, sub_zero]
  have center_psd : (pCenter ι).PosSemidef := by
    simpa only [center_symm, center_idem] using Matrix.posSemidef_conjTranspose_mul_self (pCenter ι)
  rw [hgram]
  constructor
  · have h := center_psd.conjTranspose_mul_mul_same K
    rw [hsym] at h; exact h.smul hc.le
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc.ne'),
      Matrix.rank_mul_eq_left_of_det_ne_zero K _ hdet,
      Matrix.rank_mul_eq_right_of_det_ne_zero K _ hdet, center_rank]

end Part2Common

-- 3-factor box scheme K a x K b x K c (handles N=30 = 2 times 3 times 5 and N=42 = 2 times 3 times 7!)
section Box3Scheme

def box3Factor (n : ℕ) (cls eig : Bool) : ℤ :=
  if cls = false then 1 else if eig = false then (n : ℤ) - 1 else -1

def box3Bits (i : Fin 8) : Bool × Bool × Bool :=
  match i.val with
  | 0 => (false, false, false)
  | 1 => (false, false, true)
  | 2 => (false, true, false)
  | 3 => (false, true, true)
  | 4 => (true, false, false)
  | 5 => (true, false, true)
  | 6 => (true, true, false)
  | _ => (true, true, true)

def box3P (a b c : ℕ) (i j : Fin 8) : ℤ :=
  let e := box3Bits i
  let cl := box3Bits j
  box3Factor a cl.1 e.1 * box3Factor b cl.2.1 e.2.1 * box3Factor c cl.2.2 e.2.2

def box3Idx {a b c : ℕ} (u v : Fin a × Fin b × Fin c) : Fin 8 :=
  ⟨(if u.1 = v.1 then 0 else 4) + (if u.2.1 = v.2.1 then 0 else 2) + (if u.2.2 = v.2.2 then 0 else 1), by
    split_ifs <;> omega⟩

set_option maxHeartbeats 2000000 in
lemma box3_of_spectral {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hprod_pos : 0 < a * b * c)
    (vals : Fin 8 → ℝ) {L : ℝ}
    (hv0 : vals 0 = 1) (hL : 0 < L)
    (hrng : ∀ j : Fin 7, 1 < vals j.succ ∧ vals j.succ < 2)
    (h0 : ∑ j : Fin 8, (box3P a b c 0 j : ℝ) * phi (vals j) = 0)
    (hspec : ∀ i : Fin 7,
      ∑ j : Fin 8, (box3P a b c i.succ j : ℝ) * phi (vals j) =
        L * (∑ j : Fin 8, (box3P a b c i.succ j : ℝ) * vals j) ^ 2)
    (hne : ∀ i : Fin 8, ∑ j : Fin 8, (box3P a b c i j : ℝ) * vals j ≠ 0)
    (hsep : ∀ u v : Fin a × Fin b × Fin c, u ≠ v →
      ∃ w, w ≠ u ∧ w ≠ v ∧ vals (box3Idx u w) ≠ vals (box3Idx v w)) :
    ∃ T : ShapeMatrix (a * b * c - 1), HasRegularMorley T ∧ NoReflection T := by
  classical
  let avg (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun _ _ => (q : ℝ)⁻¹
  let dev (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := 1 - avg q
  let proj (q : ℕ) (e : Bool) : Matrix (Fin q) (Fin q) ℝ := if e then dev q else avg q
  let basis (i : Fin 8) : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℝ :=
    let e := box3Bits i
    proj a e.1 ⊗ₖ (proj b e.2.1 ⊗ₖ proj c e.2.2)
  let spec (w : Fin 8 → ℝ) : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℝ :=
    ∑ i : Fin 8, w i • basis i
  have avg_sq (q : ℕ) [NeZero q] : avg q * avg q = avg q := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    ext i j; rw [Matrix.mul_apply]; simp [avg, nsmul_eq_mul, hq]
  have proj_mul (q : ℕ) [NeZero q] (e1 e2 : Bool) :
      proj q e1 * proj q e2 = if e1 = e2 then proj q e1 else 0 := by
    cases e1 <;> cases e2 <;> dsimp [proj, dev]
    · simp [avg_sq]
    · simp [mul_sub, avg_sq]
    · simp [sub_mul, avg_sq]
    · simp [sub_mul, mul_sub, avg_sq]
  have basis_mul (i j : Fin 8) : basis i * basis j = if i = j then basis i else 0 := by
    dsimp [basis]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      proj_mul a, proj_mul b, proj_mul c]
    have hbits_eq : (box3Bits i = box3Bits j) ↔ (i = j) := by
      fin_cases i <;> fin_cases j <;> decide
    by_cases hij : i = j
    · subst hij; simp
    · have hne_b : box3Bits i ≠ box3Bits j := fun h => hij (hbits_eq.mp h)
      simp only [hij, ↓reduceIte]
      by_cases h1 : (box3Bits i).1 = (box3Bits j).1
      · by_cases h2 : (box3Bits i).2.1 = (box3Bits j).2.1
        · have h3 : (box3Bits i).2.2 ≠ (box3Bits j).2.2 := fun h3 =>
            hne_b (Prod.ext h1 (Prod.ext h2 h3))
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  have spec_mul (w1 w2 : Fin 8 → ℝ) : spec w1 * spec w2 = spec (fun i => w1 i * w2 i) := by
    dsimp [spec]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, basis_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]
  have spec_smul (z : ℝ) (w : Fin 8 → ℝ) : z • spec w = spec (fun i => z * w i) := by
    simp [spec, Finset.smul_sum, smul_smul]
  have hbits_vals :
      box3Bits 0 = (false, false, false) ∧ box3Bits 1 = (false, false, true) ∧
      box3Bits 2 = (false, true, false) ∧ box3Bits 3 = (false, true, true) ∧
      box3Bits 4 = (true, false, false) ∧ box3Bits 5 = (true, false, true) ∧
      box3Bits 6 = (true, true, false) ∧ box3Bits 7 = (true, true, true) := by
    decide
  have spec_one : spec (fun _ => 1) = 1 := by
    have h1 : ∀ q : ℕ, proj q false + proj q true = 1 := fun q => by
      dsimp [proj, dev]; abel
    have hsum : spec (fun _ => 1) =
        (proj a false + proj a true) ⊗ₖ ((proj b false + proj b true) ⊗ₖ (proj c false + proj c true)) := by
      dsimp [spec, basis]
      rw [Fin.sum_univ_eight]
      simp only [one_smul, hbits_vals.1, hbits_vals.2.1, hbits_vals.2.2.1, hbits_vals.2.2.2.1,
        hbits_vals.2.2.2.2.1, hbits_vals.2.2.2.2.2.1, hbits_vals.2.2.2.2.2.2.1, hbits_vals.2.2.2.2.2.2.2,
        Matrix.add_kronecker, Matrix.kronecker_add]
      abel
    rw [hsum, h1 a, h1 b, h1 c, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have spec_det {w : Fin 8 → ℝ} (hw : ∀ i, w i ≠ 0) : (spec w).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := spec (fun i => (w i)⁻¹))
    rw [spec_mul]
    have h1 : (fun i => w i * (w i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hw i)
    rw [h1, spec_one]
  let mkMat (v : Fin 8 → ℝ) : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℝ :=
    Matrix.of fun u w => v (box3Idx u w)
  have mkMat_eq_spec (v : Fin 8 → ℝ) :
      mkMat v = spec (fun i => ∑ j : Fin 8, (box3P a b c i j : ℝ) * v j) := by
    have ha : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
    have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
    have hdev : ∀ (q : ℕ) (i j : Fin q), dev q i j = (if i = j then (1 : ℝ) else 0) - (q : ℝ)⁻¹ :=
      fun q i j => by
        change (1 : Matrix (Fin q) (Fin q) ℝ) i j - avg q i j = _
        simp [Matrix.one_apply, avg]
    ext ⟨u1, u2, u3⟩ ⟨w1, w2, w3⟩
    dsimp [mkMat, spec, basis]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    rw [Fin.sum_univ_eight]
    simp only [Fin.sum_univ_eight, box3P, box3Factor, hbits_vals.1, hbits_vals.2.1, hbits_vals.2.2.1,
      hbits_vals.2.2.2.1, hbits_vals.2.2.2.2.1, hbits_vals.2.2.2.2.2.1, hbits_vals.2.2.2.2.2.2.1,
      hbits_vals.2.2.2.2.2.2.2]
    by_cases h1 : u1 = w1 <;> by_cases h2 : u2 = w2 <;> by_cases h3 : u3 = w3 <;>
      simp [box3Idx, h1, h2, h3, proj, hdev, avg] <;>
      field_simp [ha, hb, hc] <;> ring
  have center_eq_spec : pCenter (Fin a × Fin b × Fin c) =
      spec (fun i => if i = 0 then 0 else 1) := by
    have h1 : spec (fun i => if i = 0 then 0 else 1) = spec (fun _ => 1) - basis 0 := by
      dsimp [spec]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, zero_smul, zero_add, one_smul, Fin.succ_ne_zero]
      abel
    rw [h1, spec_one]
    dsimp only [pCenter, basis]
    rw [hbits_vals.1]
    congr 1
    ext ⟨u1, u2, u3⟩ ⟨w1, w2, w3⟩
    rw [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
    simp only [proj, avg, Bool.false_eq_true, ↓reduceIte, Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  let K := mkMat vals
  let H := mkMat (fun j => phi (vals j))
  have hgram : H = L • (K * pCenter (Fin a × Fin b × Fin c) * K) := by
    dsimp [H, K]
    rw [mkMat_eq_spec (fun j => phi (vals j)), mkMat_eq_spec vals, center_eq_spec, spec_mul, spec_mul, spec_smul]
    congr 1; funext i
    cases i using Fin.cases with
    | zero => simp [h0]
    | succ i' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one, ← sq]
      exact hspec i'
  have hsym : K.conjTranspose = K := by
    ext u w
    have hidx : box3Idx w u = box3Idx u w := by simp [box3Idx, eq_comm]
    simp [K, mkMat, Matrix.conjTranspose_apply, hidx]
  have hdet : K.det ≠ 0 := by
    dsimp [K]; rw [mkMat_eq_spec vals]; exact spec_det hne
  obtain ⟨hpsd, hrank⟩ := pCenter_psd_rank hL hsym hdet hgram
  have hker : H *ᵥ (1 : (Fin a × Fin b × Fin c) → ℝ) = 0 := by
    have hmean : basis 0 *ᵥ (1 : (Fin a × Fin b × Fin c) → ℝ) = 1 := by
      have ha : (a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne a
      have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
      have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
      funext u
      change (∑ w : Fin a × Fin b × Fin c, basis 0 u w * 1) = 1
      have hb0 : ∀ w, basis 0 u w = (a : ℝ)⁻¹ * ((b : ℝ)⁻¹ * (c : ℝ)⁻¹) := fun w => by
        rcases u with ⟨u1, u2, u3⟩; rcases w with ⟨w1, w2, w3⟩
        dsimp only [basis]; rw [hbits_vals.1, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
        simp only [proj, avg, Bool.false_eq_true, ↓reduceIte]
      simp_rw [hb0, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [ha, hb, hc]
    have hH0 : H * basis 0 = 0 := by
      dsimp [H]; rw [mkMat_eq_spec (fun j => phi (vals j))]
      have hb0 : basis 0 = spec (fun i => if i = 0 then 1 else 0) := by
        dsimp [spec]; rw [Fin.sum_univ_eight]; simp
      rw [hb0, spec_mul]
      have hzero : (fun i => (∑ j : Fin 8, (box3P a b c i j : ℝ) * phi (vals j)) *
          if i = 0 then 1 else 0) = fun _ => 0 := by
        funext i; by_cases hi : i = 0 <;> simp [hi, h0]
      rw [hzero]; simp [spec]
    conv_lhs => rw [← hmean]
    rw [Matrix.mulVec_mulVec, hH0, Matrix.zero_mulVec]
  have hsize : a * b * c - 1 + 1 = a * (b * c) := by rw [← mul_assoc]; omega
  let e' : Fin (a * b * c - 1 + 1) ≃ (Fin a × Fin b × Fin c) :=
    (finCongr hsize).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin a)) finProdFinEquiv.symm))
  apply assemble_reindex e' K H (pCenter (Fin a × Fin b × Fin c)) hL
  · intro u w; rfl
  · intro u w
    have hidx : box3Idx u w = box3Idx w u := by simp [box3Idx, eq_comm]
    simp [K, mkMat, hidx]
  · intro u
    have hidx : box3Idx u u = 0 := by simp [box3Idx]
    simp [K, mkMat, hidx, hv0]
  · intro u w huw
    have hne0 : box3Idx u w ≠ 0 := by
      intro h0'
      have hv := congrArg Fin.val h0'
      simp only [box3Idx, Fin.val_zero] at hv
      have h1 : u.1 = w.1 := by by_contra hc; simp [hc] at hv
      have h2 : u.2.1 = w.2.1 := by by_contra hc; simp [hc] at hv
      have h3 : u.2.2 = w.2.2 := by by_contra hc; simp [hc] at hv
      exact huw (Prod.ext h1 (Prod.ext h2 h3))
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
    simpa [K, mkMat, ← hj] using hrng j
  · exact hpsd
  · simpa [Fintype.card_prod, mul_assoc] using hrank
  · exact hker
  · intro u w; simp [pCenter, Matrix.one_apply]
  · exact hgram
  · intro i j hij
    obtain ⟨w, hwu, hwv, hw⟩ := hsep (e' i) (e' j) (e'.injective.ne hij)
    refine ⟨e'.symm w, fun H => hwu (by simpa using congrArg e' H),
      fun H => hwv (by simpa using congrArg e' H), ?_⟩
    simpa [K, mkMat] using hw

-- Combinatorial NoReflection for Fin a x Fin b x Fin c whenever 2 <= a, 3 <= b, 3 <= c!
lemma box3_comb_noref {a b c : ℕ} (_ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (u v : Fin a × Fin b × Fin c) (huv : u ≠ v) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ box3Idx u w ≠ box3Idx v w := by
  have spare3 : ∀ {n : ℕ} (_ : 3 ≤ n) (x y : Fin n), ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    intro n hn x y
    have h : ∃ j : ℕ, j < 3 ∧ j ≠ x.val ∧ j ≠ y.val := by
      by_cases h0 : 0 ≠ x.val ∧ 0 ≠ y.val
      · exact ⟨0, by decide, h0⟩
      by_cases h1 : 1 ≠ x.val ∧ 1 ≠ y.val
      · exact ⟨1, by decide, h1⟩
      exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨j, hj, hx, hy⟩ := h
    exact ⟨⟨j, by omega⟩, fun e => hx (congrArg Fin.val e), fun e => hy (congrArg Fin.val e)⟩
  by_cases h1 : u.1 ≠ v.1
  · obtain ⟨z, hzu, hzv⟩ := spare3 hb u.2.1 v.2.1
    refine ⟨(u.1, z, u.2.2), ?_, ?_, ?_⟩
    · intro h; exact hzu (congrArg (fun p => p.2.1) h)
    · intro h; exact h1 (congrArg (fun p => p.1) h)
    · intro h
      have hv := congrArg Fin.val h
      simp only [box3Idx, ↓reduceIte] at hv
      split_ifs at hv <;> omega
  · push Not at h1
    by_cases h2 : u.2.1 ≠ v.2.1
    · obtain ⟨z, hzu, hzv⟩ := spare3 hc u.2.2 v.2.2
      refine ⟨(u.1, u.2.1, z), ?_, ?_, ?_⟩
      · intro h; exact hzu (congrArg (fun p => p.2.2) h)
      · intro h; exact h2 (congrArg (fun p => p.2.1) h)
      · intro h
        have hv := congrArg Fin.val h
        simp only [box3Idx, h1, ↓reduceIte] at hv
        split_ifs at hv <;> omega
    · push Not at h2
      have h3 : u.2.2 ≠ v.2.2 := fun h3 => huv (Prod.ext h1 (Prod.ext h2 h3))
      obtain ⟨z, hzu, hzv⟩ := spare3 hb u.2.1 v.2.1
      refine ⟨(u.1, z, u.2.2), ?_, ?_, ?_⟩
      · intro h; exact hzu (congrArg (fun p => p.2.1) h)
      · intro h; exact hzv (congrArg (fun p => p.2.1) h)
      · intro h
        have hv := congrArg Fin.val h
        simp only [box3Idx, h1, ↓reduceIte] at hv
        split_ifs at hv <;> omega

-- Helper to finish N=30 and N=42 cleanly from checkSchemeScaled!
def checkDistinctAndRange {d : ℕ} (PZ : Fin (d + 1) → Fin (d + 1) → ℤ)
    (x0Z : Fin (d + 1) → ℤ) : Bool :=
  ((List.finRange d).all fun j => 1000200 ≤ x0Z j.castSucc && x0Z j.castSucc ≤ 1999800) &&
  (1000 ≤ x0Z (Fin.last d)) &&
  ((List.finRange d).all fun i => (List.finRange d).all fun j =>
    i == j || 200 ≤ |x0Z i.castSucc - x0Z j.castSucc|) &&
  ((List.finRange (d + 1)).all fun i =>
    50 * (1 + ∑ j : Fin d, |PZ i j.succ|) < |lam0Z 1 PZ x0Z i|)

lemma box3_from_cert {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (x0Z : Fin 8 → ℤ) (AZ : Fin 8 → Fin 8 → ℤ)
    (hchk : checkSchemeScaled 1 (box3P a b c) x0Z AZ 40000 10 2 5 = true)
    (haux : checkDistinctAndRange (box3P a b c) x0Z = true) :
    ∃ T : ShapeMatrix (a * b * c - 1), HasRegularMorley T ∧ NoReflection T := by
  obtain ⟨x, hx_ball, hx_zero⟩ := exists_scheme_root_int (box3P a b c) x0Z AZ hchk
  simp only [checkDistinctAndRange, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_finRange, forall_true_left, decide_eq_true_eq, beq_iff_eq] at haux
  obtain ⟨⟨⟨hrngZ, hLZ⟩, hsepZ⟩, hlamZ⟩ := haux
  let vals : Fin 8 → ℝ := fun j => if h : j = 0 then 1 else x (j.pred h).castSucc
  have hvals_succ : ∀ j : Fin 7, vals j.succ = x j.castSucc := fun j => by
    simp [vals]
  have hvals0 : vals 0 = 1 := by simp [vals]
  have hrng : ∀ j : Fin 7, 1 < vals j.succ ∧ vals j.succ < 2 := by
    intro j; rw [hvals_succ]
    have hb1 := hx_ball j.castSucc
    have hr := hrngZ j
    have hr1 : (1000200 : ℝ) ≤ (x0Z j.castSucc : ℝ) := by exact_mod_cast hr.1
    have hr2 : (x0Z j.castSucc : ℝ) ≤ 1999800 := by exact_mod_cast hr.2
    rw [abs_le] at hb1; constructor <;> linarith
  have hL : 0 < x (Fin.last 7) := by
    have hb1 := hx_ball (Fin.last 7)
    have hL' : (1000 : ℝ) ≤ (x0Z (Fin.last 7) : ℝ) := by exact_mod_cast hLZ
    rw [abs_le] at hb1; linarith
  have hlam_eq : ∀ i : Fin 8, ∑ j : Fin 8, (box3P a b c i j : ℝ) * vals j =
      schemeLam (fun u v => (box3P a b c u v : ℝ)) x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeLam
    have hp0 : box3P a b c i 0 = 1 := by simp [box3P, box3Bits, box3Factor]
    simp only [hp0, Int.cast_one, hvals0, mul_one, hvals_succ]
  have hmu_eq : ∀ i : Fin 8, ∑ j : Fin 8, (box3P a b c i j : ℝ) * phi (vals j) =
      schemeMu (fun u v => (box3P a b c u v : ℝ)) x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeMu
    have hp0 : box3P a b c i 0 = 1 := by simp [box3P, box3Bits, box3Factor]
    have hphi1 : phi 1 = 1 := by norm_num [phi]
    simp only [hp0, Int.cast_one, hvals0, hphi1, mul_one, hvals_succ]
  have hne : ∀ i : Fin 8, ∑ j : Fin 8, (box3P a b c i j : ℝ) * vals j ≠ 0 := by
    intro i; rw [hlam_eq]
    have h0 : |schemeLam (fun u v => (box3P a b c u v : ℝ)) x i -
        schemeLam (fun u v => (box3P a b c u v : ℝ)) (fun k => (x0Z k : ℝ) / 1000000) i| ≤
        (∑ j : Fin 7, |(box3P a b c i j.succ : ℝ)|) * (1 / 20000) := by
      unfold schemeLam
      rw [show (1 + ∑ j : Fin 7, (box3P a b c i j.succ : ℝ) * x j.castSucc) -
          (1 + ∑ j : Fin 7, (box3P a b c i j.succ : ℝ) * ((x0Z j.castSucc : ℝ) / 1000000)) =
          ∑ j : Fin 7, (box3P a b c i j.succ : ℝ) * (x j.castSucc - (x0Z j.castSucc : ℝ) / 1000000) by
        simp only [Finset.sum_sub_distrib, mul_sub]; ring]
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_ball j.castSucc) (abs_nonneg _)
    have hlam0_eq : schemeLam (fun u v => (box3P a b c u v : ℝ)) (fun k => (x0Z k : ℝ) / 1000000) i =
        (lam0Z 1 (box3P a b c) x0Z i : ℝ) / 1000000 := by
      unfold schemeLam lam0Z; push_cast; rw [add_div, Finset.sum_div]; congr 1
      · norm_num
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hlz : (50 : ℝ) * (1 + ∑ j : Fin 7, |(box3P a b c i j.succ : ℝ)|) <
        |(lam0Z 1 (box3P a b c) x0Z i : ℝ)| := by
      have := hlamZ i; exact_mod_cast this
    intro heq
    rw [heq, zero_sub, abs_neg, hlam0_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] at h0
    linarith
  have hvals_inj : Function.Injective vals := by
    intro i j hij
    by_contra hne_ij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hne_ij rfl
      | succ j' => linarith [(hrng j').1, hvals0]
    | succ i' =>
      cases j using Fin.cases with
      | zero => linarith [(hrng i').1, hvals0]
      | succ j' =>
        have hne' : i' ≠ j' := fun e => hne_ij (congrArg Fin.succ e)
        have hsep := (hsepZ i' j').resolve_left hne'
        have hsepR : (200 : ℝ) ≤ |(x0Z i'.castSucc : ℝ) - (x0Z j'.castSucc : ℝ)| := by exact_mod_cast hsep
        rw [hvals_succ, hvals_succ] at hij
        have hb1 := hx_ball i'.castSucc
        have hb2 := hx_ball j'.castSucc
        have htri : |(x0Z i'.castSucc : ℝ) / 1000000 - (x0Z j'.castSucc : ℝ) / 1000000| ≤
            |x i'.castSucc - (x0Z i'.castSucc : ℝ) / 1000000| +
            |x j'.castSucc - (x0Z j'.castSucc : ℝ) / 1000000| := by
          have : (x0Z i'.castSucc : ℝ) / 1000000 - (x0Z j'.castSucc : ℝ) / 1000000 =
              -(x i'.castSucc - (x0Z i'.castSucc : ℝ) / 1000000) +
              (x j'.castSucc - (x0Z j'.castSucc : ℝ) / 1000000) := by linarith
          rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
        have hdiv : |(x0Z i'.castSucc : ℝ) - (x0Z j'.castSucc : ℝ)| / 1000000 =
            |(x0Z i'.castSucc : ℝ) / 1000000 - (x0Z j'.castSucc : ℝ) / 1000000| := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        linarith
  apply box3_of_spectral (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) vals hvals0 hL hrng
  · rw [hmu_eq 0]; simpa [schemeF] using hx_zero 0
  · intro i; rw [hmu_eq i.succ, hlam_eq i.succ]
    have hz := hx_zero i.succ
    simp only [schemeF, Fin.succ_ne_zero, ↓reduceIte] at hz
    linarith
  · exact hne
  · intro u v huv
    obtain ⟨w, hwu, hwv, hidx⟩ := box3_comb_noref ha hb hc u v huv
    exact ⟨w, hwu, hwv, fun e => hidx (hvals_inj e)⟩

-- Concrete certificates for N = 30 (q = 5) and N = 42 (q = 6)!
def x0_N30 : Fin 8 → ℤ := ![1711111, 1688272, 1752078, 1670100, 1742367, 1725330, 1776249, 1789895]
def A_N30 : Fin 8 → Fin 8 → ℤ :=
  ![![-100, 1389, 2057, -3048, 1136, -1701, -2086, -4896],
    ![-91, 5107, 1214, -4597, 1687, -6259, -1418, -7715],
    ![-116, -743, -590, -358, 189, 1349, 834, 996],
    ![-84, 6579, 3927, -15954, 590, -2121, -1251, -7832],
    ![-112, -293, 729, 1489, -349, -1384, 876, -1366],
    ![-106, 2356, 118, 232, -125, 870, -1701, -5481],
    ![-125, -2089, -1392, 3593, -919, 1483, 543, 5604],
    ![-18, 9317, 5559, -23011, 3071, -11722, -5950, -28083]]

lemma exists_q5 : ∃ T : ShapeMatrix (5 * (5 + 1) - 1), HasRegularMorley T ∧ NoReflection T :=
  box3_from_cert (a := 2) (b := 3) (c := 5) (by decide) (by decide) (by decide)
    x0_N30 A_N30 (by decide) (by decide)

def x0_N42 : Fin 8 → ℤ := ![1722586, 1697725, 1744977, 1687146, 1739046, 1718825, 1758646, 1825181]
def A_N42 : Fin 8 → Fin 8 → ℤ :=
  ![![-76, 533, 1247, -1023, 669, -621, -1245, -2234],
    ![-71, 4900, 333, -1598, 1133, -6431, -458, -4213],
    ![-81, -539, -439, -658, 285, 1077, 576, 372],
    ![-68, 5893, 2533, -15357, -76, 630, 38, -1649],
    ![-80, -280, 714, 1416, -356, -1250, 814, -1244],
    ![-76, 3141, -14, 733, -223, 1656, -1399, -6969],
    ![-84, -1245, -736, 1693, -550, 504, -88, 3126],
    ![-29, 5298, 2275, -13964, 1221, -7062, -2394, -16201]]

lemma exists_q6 : ∃ T : ShapeMatrix (6 * (6 + 1) - 1), HasRegularMorley T ∧ NoReflection T :=
  box3_from_cert (a := 2) (b := 3) (c := 7) (by decide) (by decide) (by decide)
    x0_N42 A_N42 (by decide) (by decide)

end Box3Scheme

-- K 2 x Petersen scheme (handles N = 20, q = 4)!
section PetScheme

def petAdjZ : Fin 10 → Fin 10 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1, 0, 1, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0, 0, 0, 0, 0]]

def petIdx (u v : Fin 2 × Fin 10) : Fin 6 :=
  let db : ℕ := if u.1 = v.1 then 0 else 3
  let dp : ℕ := if u.2 = v.2 then 0 else if petAdjZ u.2 v.2 = 1 then 1 else 2
  ⟨db + dp, by dsimp [db, dp]; split_ifs <;> omega⟩

def petP : Fin 6 → Fin 6 → ℤ :=
  ![![1,  3,  6,  1,  3,  6],
    ![1,  1, -2,  1,  1, -2],
    ![1, -2,  1,  1, -2,  1],
    ![1,  3,  6, -1, -3, -6],
    ![1,  1, -2, -1, -1,  2],
    ![1, -2,  1, -1,  2, -1]]

def x0_N20 : Fin 6 → ℤ := ![1786931, 1737652, 1802436, 1690853, 1759956, 1814758]
def A_N20 : Fin 6 → Fin 6 → ℤ :=
  ![![-189, 844, 5425, 541, 3564, -4401],
    ![-165, 694, -2181, -1194, -570, 1290],
    ![-196, -322, 3695, 2026, 9036, -6026],
    ![-140, -6566, -4138, -811, -6495, 8046],
    ![-176, 1858, 437, 864, -51, -1430],
    ![-50, -12550, -14192, -3677, -17216, 11215]]

lemma pet_comb_noref :
    ∀ u v : Fin 2 × Fin 10, u ≠ v → ∃ w, w ≠ u ∧ w ≠ v ∧ petIdx u w ≠ petIdx v w := by
  decide

set_option maxHeartbeats 2000000 in
lemma exists_q4 : ∃ T : ShapeMatrix (4 * (4 + 1) - 1), HasRegularMorley T ∧ NoReflection T := by
  classical
  obtain ⟨x, hx_ball, hx_zero⟩ := exists_scheme_root_int petP x0_N20 A_N20 (by decide)
  have haux : checkDistinctAndRange petP x0_N20 = true := by decide
  simp only [checkDistinctAndRange, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_finRange, forall_true_left, decide_eq_true_eq, beq_iff_eq] at haux
  obtain ⟨⟨⟨hrngZ, hLZ⟩, hsepZ⟩, hlamZ⟩ := haux
  let vals : Fin 6 → ℝ := fun j => if h : j = 0 then 1 else x (j.pred h).castSucc
  have hvals_succ : ∀ j : Fin 5, vals j.succ = x j.castSucc := fun j => by simp [vals]
  have hvals0 : vals 0 = 1 := by simp [vals]
  have hrng : ∀ j : Fin 5, 1 < vals j.succ ∧ vals j.succ < 2 := by
    intro j; rw [hvals_succ]
    have hb1 := hx_ball j.castSucc
    have hr := hrngZ j
    have hr1 : (1000200 : ℝ) ≤ (x0_N20 j.castSucc : ℝ) := by exact_mod_cast hr.1
    have hr2 : (x0_N20 j.castSucc : ℝ) ≤ 1999800 := by exact_mod_cast hr.2
    rw [abs_le] at hb1; constructor <;> linarith
  have hL : 0 < x (Fin.last 5) := by
    have hb1 := hx_ball (Fin.last 5)
    have hL' : (1000 : ℝ) ≤ (x0_N20 (Fin.last 5) : ℝ) := by exact_mod_cast hLZ
    rw [abs_le] at hb1; linarith
  have hlam_eq : ∀ i : Fin 6, ∑ j : Fin 6, (petP i j : ℝ) * vals j =
      schemeLam (fun u v => (petP u v : ℝ)) x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeLam
    have hp0 : petP i 0 = 1 := by fin_cases i <;> decide
    simp only [hp0, Int.cast_one, hvals0, mul_one, hvals_succ]
  have hmu_eq : ∀ i : Fin 6, ∑ j : Fin 6, (petP i j : ℝ) * phi (vals j) =
      schemeMu (fun u v => (petP u v : ℝ)) x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeMu
    have hp0 : petP i 0 = 1 := by fin_cases i <;> decide
    have hphi1 : phi 1 = 1 := by norm_num [phi]
    simp only [hp0, Int.cast_one, hvals0, hphi1, mul_one, hvals_succ]
  have hne : ∀ i : Fin 6, ∑ j : Fin 6, (petP i j : ℝ) * vals j ≠ 0 := by
    intro i; rw [hlam_eq]
    have h0 : |schemeLam (fun u v => (petP u v : ℝ)) x i -
        schemeLam (fun u v => (petP u v : ℝ)) (fun k => (x0_N20 k : ℝ) / 1000000) i| ≤
        (∑ j : Fin 5, |(petP i j.succ : ℝ)|) * (1 / 20000) := by
      unfold schemeLam
      rw [show (1 + ∑ j : Fin 5, (petP i j.succ : ℝ) * x j.castSucc) -
          (1 + ∑ j : Fin 5, (petP i j.succ : ℝ) * ((x0_N20 j.castSucc : ℝ) / 1000000)) =
          ∑ j : Fin 5, (petP i j.succ : ℝ) * (x j.castSucc - (x0_N20 j.castSucc : ℝ) / 1000000) by
        simp only [Finset.sum_sub_distrib, mul_sub]; ring]
      rw [Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_ball j.castSucc) (abs_nonneg _)
    have hlam0_eq : schemeLam (fun u v => (petP u v : ℝ)) (fun k => (x0_N20 k : ℝ) / 1000000) i =
        (lam0Z 1 petP x0_N20 i : ℝ) / 1000000 := by
      unfold schemeLam lam0Z; push_cast; rw [add_div, Finset.sum_div]; congr 1
      · norm_num
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hlz : (50 : ℝ) * (1 + ∑ j : Fin 5, |(petP i j.succ : ℝ)|) <
        |(lam0Z 1 petP x0_N20 i : ℝ)| := by
      have := hlamZ i; exact_mod_cast this
    intro heq
    rw [heq, zero_sub, abs_neg, hlam0_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] at h0
    linarith
  have hvals_inj : Function.Injective vals := by
    intro i j hij; by_contra hne_ij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hne_ij rfl
      | succ j' => linarith [(hrng j').1, hvals0]
    | succ i' =>
      cases j using Fin.cases with
      | zero => linarith [(hrng i').1, hvals0]
      | succ j' =>
        have hne' : i' ≠ j' := fun e => hne_ij (congrArg Fin.succ e)
        have hsepR : (200 : ℝ) ≤ |(x0_N20 i'.castSucc : ℝ) - (x0_N20 j'.castSucc : ℝ)| := by
          exact_mod_cast (hsepZ i' j').resolve_left hne'
        rw [hvals_succ, hvals_succ] at hij
        have hb1 := hx_ball i'.castSucc; have hb2 := hx_ball j'.castSucc
        have htri : |(x0_N20 i'.castSucc : ℝ) / 1000000 - (x0_N20 j'.castSucc : ℝ) / 1000000| ≤
            |x i'.castSucc - (x0_N20 i'.castSucc : ℝ) / 1000000| +
            |x j'.castSucc - (x0_N20 j'.castSucc : ℝ) / 1000000| := by
          have : (x0_N20 i'.castSucc : ℝ) / 1000000 - (x0_N20 j'.castSucc : ℝ) / 1000000 =
              -(x i'.castSucc - (x0_N20 i'.castSucc : ℝ) / 1000000) +
              (x j'.castSucc - (x0_N20 j'.castSucc : ℝ) / 1000000) := by linarith
          rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
        have hdiv : |(x0_N20 i'.castSucc : ℝ) - (x0_N20 j'.castSucc : ℝ)| / 1000000 =
            |(x0_N20 i'.castSucc : ℝ) / 1000000 - (x0_N20 j'.castSucc : ℝ) / 1000000| := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        linarith
  -- Construct the 3 Petersen idempotents and tensor with K 2!
  let petA : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => (petAdjZ i j : ℝ)
  let J10 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun _ _ => 1
  have hA2 : petA * petA = (2 : ℝ) • 1 - petA + J10 := by
    have hZ : ∀ i j : Fin 10, ∑ k : Fin 10, petAdjZ i k * petAdjZ k j =
        (if i = j then 2 else 0) - petAdjZ i j + 1 := by decide
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, petA, J10, Matrix.of_apply]
    have := congrArg (Int.cast (R := ℝ)) (hZ i j)
    push_cast at this
    simpa [mul_ite] using this
  have hAJ : petA * J10 = (3 : ℝ) • J10 := by
    have hZ : ∀ i : Fin 10, ∑ k : Fin 10, petAdjZ i k = 3 := by decide
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, petA, J10, Matrix.of_apply, mul_one]
    exact_mod_cast hZ i
  have hJA : J10 * petA = (3 : ℝ) • J10 := by
    have hZ : ∀ j : Fin 10, ∑ k : Fin 10, petAdjZ k j = 3 := by decide
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, petA, J10, Matrix.of_apply, one_mul]
    exact_mod_cast hZ j
  have hJ2 : J10 * J10 = (10 : ℝ) • J10 := by
    ext i j; simp [J10, Matrix.mul_apply]
  let E0 : Matrix (Fin 10) (Fin 10) ℝ := (1 / 10 : ℝ) • J10
  let E1 : Matrix (Fin 10) (Fin 10) ℝ := (2 / 3 : ℝ) • 1 + (1 / 3 : ℝ) • petA - (1 / 6 : ℝ) • J10
  let E2 : Matrix (Fin 10) (Fin 10) ℝ := (1 / 3 : ℝ) • 1 - (1 / 3 : ℝ) • petA + (1 / 15 : ℝ) • J10
  let Epet (k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
    match k.val with
    | 0 => E0
    | 1 => E1
    | _ => E2
  have hEpet_mul : ∀ a b : Fin 3, Epet a * Epet b = if a = b then Epet a else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      dsimp only [Epet, E0, E1, E2] <;>
      simp only [↓reduceIte, add_mul, sub_mul, mul_add, mul_sub,
        smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hA2, hAJ, hJA, hJ2] <;>
      ext i j <;> simp <;> ring
  have hEpet_sum : E0 + E1 + E2 = 1 := by
    ext i j; simp [E0, E1, E2]; ring
  let avg2 : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ)⁻¹
  let dev2 : Matrix (Fin 2) (Fin 2) ℝ := 1 - avg2
  let P2 (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := if b.val = 0 then avg2 else dev2
  have havg2_sq : avg2 * avg2 = avg2 := by
    ext i j; rw [Matrix.mul_apply]; simp [avg2]
  have hP2_mul : ∀ a b : Fin 2, P2 a * P2 b = if a = b then P2 a else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> dsimp [P2, dev2]
    · simp [havg2_sq]
    · simp [mul_sub, havg2_sq]
    · simp [sub_mul, havg2_sq]
    · simp [sub_mul, mul_sub, havg2_sq]
  let basis (k : Fin 6) : Matrix (Fin 2 × Fin 10) (Fin 2 × Fin 10) ℝ :=
    P2 ⟨k.val / 3, by omega⟩ ⊗ₖ Epet ⟨k.val % 3, by omega⟩
  let spec (w : Fin 6 → ℝ) : Matrix (Fin 2 × Fin 10) (Fin 2 × Fin 10) ℝ :=
    ∑ k : Fin 6, w k • basis k
  have hbasis_mul : ∀ a b : Fin 6, basis a * basis b = if a = b then basis a else 0 := by
    intro a b; dsimp [basis]
    rw [← Matrix.mul_kronecker_mul, hP2_mul, hEpet_mul]
    fin_cases a <;> fin_cases b <;> simp
  have hspec_mul : ∀ w1 w2, spec w1 * spec w2 = spec (fun i => w1 i * w2 i) := by
    intro w1 w2; dsimp [spec]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, hbasis_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq]
  have hspec_smul : ∀ z w, z • spec w = spec (fun i => z * w i) := fun z w => by
    simp [spec, Finset.smul_sum, smul_smul]
  have hbas_vals :
      basis 0 = avg2 ⊗ₖ E0 ∧ basis 1 = avg2 ⊗ₖ E1 ∧ basis 2 = avg2 ⊗ₖ E2 ∧
      basis 3 = dev2 ⊗ₖ E0 ∧ basis 4 = dev2 ⊗ₖ E1 ∧ basis 5 = dev2 ⊗ₖ E2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hspec_one : spec (fun _ => 1) = 1 := by
    have hsum : spec (fun _ => 1) = (avg2 + dev2) ⊗ₖ (E0 + E1 + E2) := by
      dsimp [spec]
      rw [Fin.sum_univ_six]
      simp only [one_smul, hbas_vals.1, hbas_vals.2.1, hbas_vals.2.2.1, hbas_vals.2.2.2.1,
        hbas_vals.2.2.2.2.1, hbas_vals.2.2.2.2.2, Matrix.add_kronecker, Matrix.kronecker_add]
      abel
    have h2 : avg2 + dev2 = 1 := by dsimp [dev2]; abel
    rw [hsum, h2, hEpet_sum, Matrix.one_kronecker_one]
  have hspec_det : ∀ {w : Fin 6 → ℝ}, (∀ i, w i ≠ 0) → (spec w).det ≠ 0 := by
    intro w hw
    apply Matrix.det_ne_zero_of_right_inverse (B := spec (fun i => (w i)⁻¹))
    rw [hspec_mul]
    have h1 : (fun i => w i * (w i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hw i)
    rw [h1, hspec_one]
  let mkMat (v : Fin 6 → ℝ) : Matrix (Fin 2 × Fin 10) (Fin 2 × Fin 10) ℝ :=
    Matrix.of fun u w => v (petIdx u w)
  have hmkMat_spec : ∀ v : Fin 6 → ℝ, mkMat v = spec (fun i => ∑ j : Fin 6, (petP i j : ℝ) * v j) := by
    intro v
    have hdiag0 : ∀ i : Fin 10, petAdjZ i i = 0 := by decide
    have h01 : ∀ i j : Fin 10, petAdjZ i j = 0 ∨ petAdjZ i j = 1 := by decide
    have hdev2 : ∀ i j : Fin 2, dev2 i j = (if i = j then (1 : ℝ) else 0) - (2 : ℝ)⁻¹ :=
      fun i j => by
        change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j - avg2 i j = _
        simp [Matrix.one_apply, avg2]
    ext ⟨b1, u⟩ ⟨b2, w⟩
    dsimp [mkMat, spec]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_six]
    simp only [hbas_vals.1, hbas_vals.2.1, hbas_vals.2.2.1, hbas_vals.2.2.2.1,
      hbas_vals.2.2.2.2.1, hbas_vals.2.2.2.2.2, Matrix.kroneckerMap_apply]
    simp only [Fin.sum_univ_six, petP, E0, E1, E2, hdev2, avg2, petA, J10,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases hb : b1 = b2 <;> by_cases huw : u = w
    · subst huw; simp [petIdx, hb, hdiag0]; ring
    · rcases h01 u w with h0 | h1
      · simp [petIdx, hb, huw, h0]; ring
      · simp [petIdx, hb, huw, h1]; ring
    · subst huw; simp [petIdx, hb, hdiag0]; ring
    · rcases h01 u w with h0 | h1
      · simp [petIdx, hb, huw, h0]; ring
      · simp [petIdx, hb, huw, h1]; ring
  have hcenter_spec : pCenter (Fin 2 × Fin 10) = spec (fun i => if i = 0 then 0 else 1) := by
    have h1 : spec (fun i => if i = 0 then 0 else 1) = spec (fun _ => 1) - basis 0 := by
      dsimp [spec]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, zero_smul, zero_add, one_smul, Fin.succ_ne_zero]
      abel
    rw [h1, hspec_one, hbas_vals.1]
    dsimp only [pCenter]
    congr 1; ext ⟨b1, u⟩ ⟨b2, w⟩
    rw [Matrix.of_apply, Matrix.kroneckerMap_apply]
    simp only [avg2, E0, J10, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  let K := mkMat vals
  let H := mkMat (fun j => phi (vals j))
  have hgram : H = x (Fin.last 5) • (K * pCenter (Fin 2 × Fin 10) * K) := by
    dsimp [H, K]
    rw [hmkMat_spec (fun j => phi (vals j)), hmkMat_spec vals, hcenter_spec, hspec_mul, hspec_mul, hspec_smul]
    congr 1; funext i
    cases i using Fin.cases with
    | zero =>
      have h0 : ∑ j : Fin 6, (petP 0 j : ℝ) * phi (vals j) = 0 := by
        rw [hmu_eq 0]; simpa [schemeF] using hx_zero 0
      simp [h0]
    | succ i' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one, ← sq, hmu_eq, hlam_eq]
      have hz := hx_zero i'.succ
      simp only [schemeF, Fin.succ_ne_zero, ↓reduceIte] at hz
      exact sub_eq_zero.mp hz
  have hpet_sym : ∀ u w : Fin 10, petAdjZ u w = petAdjZ w u := by decide
  have hsym : K.conjTranspose = K := by
    ext ⟨b1, u⟩ ⟨b2, w⟩
    have hidx : petIdx (b2, w) (b1, u) = petIdx (b1, u) (b2, w) := by
      simp [petIdx, eq_comm, hpet_sym]
    simp [K, mkMat, Matrix.conjTranspose_apply, hidx]
  have hdet : K.det ≠ 0 := by dsimp [K]; rw [hmkMat_spec vals]; exact hspec_det hne
  obtain ⟨hpsd, hrank⟩ := pCenter_psd_rank hL hsym hdet hgram
  have hker : H *ᵥ (1 : (Fin 2 × Fin 10) → ℝ) = 0 := by
    have hmean : basis 0 *ᵥ (1 : (Fin 2 × Fin 10) → ℝ) = 1 := by
      funext u
      change (∑ w : Fin 2 × Fin 10, basis 0 u w * 1) = 1
      have hb0 : ∀ w, basis 0 u w = (2 : ℝ)⁻¹ * (1 / 10 : ℝ) := fun w => by
        rcases u with ⟨b1, u1⟩; rcases w with ⟨b2, w1⟩
        rw [hbas_vals.1, Matrix.kroneckerMap_apply]
        simp [avg2, E0, J10]
      simp_rw [hb0, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      norm_num
    have hH0 : H * basis 0 = 0 := by
      dsimp [H]; rw [hmkMat_spec (fun j => phi (vals j))]
      have hb0 : basis 0 = spec (fun i => if i = 0 then 1 else 0) := by
        dsimp [spec]; rw [Fin.sum_univ_six]; simp
      rw [hb0, hspec_mul]
      have h0 : ∑ j : Fin 6, (petP 0 j : ℝ) * phi (vals j) = 0 := by
        rw [hmu_eq 0]; simpa [schemeF] using hx_zero 0
      have hzero : (fun i => (∑ j : Fin 6, (petP i j : ℝ) * phi (vals j)) *
          if i = 0 then 1 else 0) = fun _ => 0 := by
        funext i; by_cases hi : i = 0 <;> simp [hi, h0]
      rw [hzero]; simp [spec]
    conv_lhs => rw [← hmean]
    rw [Matrix.mulVec_mulVec, hH0, Matrix.zero_mulVec]
  let e : Fin (4 * (4 + 1) - 1 + 1) ≃ (Fin 2 × Fin 10) :=
    (finCongr (by decide : 4 * (4 + 1) - 1 + 1 = 2 * 10)).trans finProdFinEquiv.symm
  apply assemble_reindex e K H (pCenter (Fin 2 × Fin 10)) hL
  · intro u w; rfl
  · intro u w
    have hidx : petIdx u w = petIdx w u := by simp [petIdx, eq_comm, hpet_sym]
    simp [K, mkMat, hidx]
  · intro u; simp [K, mkMat, petIdx, hvals0]
  · intro u w huw
    have hne0 : petIdx u w ≠ 0 := by
      intro h0'
      have hv := congrArg Fin.val h0'
      simp only [petIdx, Fin.val_zero] at hv
      have h1 : u.1 = w.1 := by by_contra hc; simp [hc] at hv
      have h2 : u.2 = w.2 := by by_contra hc; simp [h1, hc] at hv; split_ifs at hv
      exact huw (Prod.ext h1 h2)
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
    simpa [K, mkMat, ← hj] using hrng j
  · exact hpsd
  · simpa [Fintype.card_prod] using hrank
  · exact hker
  · intro u w; simp [pCenter, Matrix.one_apply]
  · exact hgram
  · intro i j hij
    obtain ⟨w, hwu, hwv, hidx⟩ := pet_comb_noref (e i) (e j) (e.injective.ne hij)
    refine ⟨e.symm w, fun H => hwu (by simpa using congrArg e H),
      fun H => hwv (by simpa using congrArg e H), ?_⟩
    simpa [K, mkMat] using fun heq => hidx (hvals_inj heq)

end PetScheme

-- ZMod 12 circulant scheme via exact Z[sqrt(3)] idempotents (handles N = 12, q = 3)!
section Circ12Scheme

def z3Add (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def z3Mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
noncomputable def z3Eval (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

lemma z3Eval_add (x y : ℤ × ℤ) : z3Eval (z3Add x y) = z3Eval x + z3Eval y := by
  unfold z3Eval z3Add; push_cast; ring

lemma z3Eval_mul (x y : ℤ × ℤ) : z3Eval (z3Mul x y) = z3Eval x * z3Eval y := by
  unfold z3Eval z3Mul; push_cast
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * hsq

def dist12 (i j : Fin 12) : Fin 7 :=
  let d := (i.val + 12 - j.val) % 12
  ⟨min d (12 - d), by omega⟩

def E12Tab : Fin 7 → Fin 7 → ℤ × ℤ :=
  ![![(1, 0), (1, 0),  (1, 0),  (1, 0),  (1, 0),  (1, 0),  (1, 0)],
    ![(2, 0), (0, 1),  (1, 0),  (0, 0),  (-1, 0), (0, -1), (-2, 0)],
    ![(2, 0), (1, 0),  (-1, 0), (-2, 0), (-1, 0), (1, 0),  (2, 0)],
    ![(2, 0), (0, 0),  (-2, 0), (0, 0),  (2, 0),  (0, 0),  (-2, 0)],
    ![(2, 0), (-1, 0), (-1, 0), (2, 0),  (-1, 0), (-1, 0), (2, 0)],
    ![(2, 0), (0, -1), (1, 0),  (0, 0),  (-1, 0), (0, 1),  (-2, 0)],
    ![(1, 0), (-1, 0), (1, 0),  (-1, 0), (1, 0),  (-1, 0), (1, 0)]]

def P12Tab : Fin 7 → Fin 7 → ℤ × ℤ :=
  ![![(1, 0), (2, 0),  (2, 0),  (2, 0),  (2, 0),  (2, 0),  (1, 0)],
    ![(1, 0), (0, 1),  (1, 0),  (0, 0),  (-1, 0), (0, -1), (-1, 0)],
    ![(1, 0), (1, 0),  (-1, 0), (-2, 0), (-1, 0), (1, 0),  (1, 0)],
    ![(1, 0), (0, 0),  (-2, 0), (0, 0),  (2, 0),  (0, 0),  (-1, 0)],
    ![(1, 0), (-1, 0), (-1, 0), (2, 0),  (-1, 0), (-1, 0), (1, 0)],
    ![(1, 0), (0, -1), (1, 0),  (0, 0),  (-1, 0), (0, 1),  (-1, 0)],
    ![(1, 0), (-2, 0), (2, 0),  (-2, 0), (2, 0),  (-2, 0), (1, 0)]]

def DP12 : ℤ := 10000000
def s3AppZ : ℤ := 17320508
def P12AppZ (i j : Fin 7) : ℤ := (P12Tab i j).1 * DP12 + (P12Tab i j).2 * s3AppZ

def x0_N12 : Fin 7 → ℤ := ![1396405, 1608474, 1760104, 1862671, 1922182, 1941703, 1113989]
def A_N12 : Fin 7 → Fin 7 → ℤ :=
  ![![-173, -564, 1891, 2986, 3805, 4357, 2277],
    ![-243, -338, 1821, 2064, 1282, 174, -170],
    ![-290, -100, 1000, -24, -825, -192, 227],
    ![-320, 102, -248, -1214, -298, -267, -533],
    ![-338, 236, -1362, -900, -511, -1112, -90],
    ![-343, 283, -1807, -461, -1303, -258, -586],
    ![-149, -3267, 3982, 5441, 5876, 6023, 3029]]

lemma z3Sum_eval {n : ℕ} (f : Fin n → ℤ × ℤ) :
    z3Eval ((List.finRange n).foldl (fun acc k => z3Add acc (f k)) (0, 0)) =
      ∑ k : Fin n, z3Eval (f k) := by
  have hgen : ∀ (l : List (Fin n)) (init : ℤ × ℤ),
      z3Eval (l.foldl (fun acc k => z3Add acc (f k)) init) =
        z3Eval init + (l.map fun k => z3Eval (f k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init; simp only [List.foldl_cons, ih, z3Eval_add, List.map_cons, List.sum_cons]
      ring
  rw [hgen, show z3Eval (0, 0) = 0 by simp [z3Eval], zero_add]
  have hmap : ((List.finRange n).map fun k => z3Eval (f k)).sum = ∑ k : Fin n, z3Eval (f k) := by
    have hp : (List.finRange n : Multiset (Fin n)) = (Finset.univ : Finset (Fin n)).val := by
      refine (Multiset.Nodup.ext (by simpa using List.nodup_finRange n) Finset.univ.nodup).mpr ?_
      intro x; simp
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hp]; rfl
  exact hmap

lemma circ12_comb_noref :
    ∀ u v : Fin 12, u ≠ v → ∃ w, w ≠ u ∧ w ≠ v ∧ dist12 u w ≠ dist12 v w := by
  decide

lemma sqrt3_approx : |Real.sqrt 3 - (s3AppZ : ℝ) / (DP12 : ℝ)| ≤ 1 / 10000000 := by
  have hlo : (s3AppZ : ℝ) / (DP12 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num [s3AppZ, DP12]) (by norm_num)]
    norm_num [s3AppZ, DP12]
  have hhi : Real.sqrt 3 ≤ (s3AppZ : ℝ) / (DP12 : ℝ) + 1 / 10000000 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num [s3AppZ, DP12]
    · norm_num [s3AppZ, DP12]
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 2000000 in
lemma exists_q3 : ∃ T : ShapeMatrix (3 * (3 + 1) - 1), HasRegularMorley T ∧ NoReflection T := by
  classical
  let P12 : Fin 7 → Fin 7 → ℝ := fun i j => z3Eval (P12Tab i j)
  let P12app : Fin 7 → Fin 7 → ℝ := fun i j => (P12AppZ i j : ℝ) / (DP12 : ℝ)
  let x0 : Fin 7 → ℝ := fun j => (x0_N12 j : ℝ) / 1000000
  let A : Matrix (Fin 7) (Fin 7) ℝ := fun i j => (A_N12 i j : ℝ) / 10000
  have happ_chk : checkSchemeScaled DP12 P12AppZ x0_N12 A_N12 100000 20 3 10 = true := by decide
  have happ := checkSchemeScaled_bounds (by norm_num [DP12] : (0 : ℤ) < DP12)
    P12AppZ x0_N12 A_N12 (by norm_num) (by norm_num) (by norm_num) happ_chk
  -- Bound |P12 i j - P12app i j| <= 1e-7 on EVERY entry (actually 0 except 4 entries!)
  have hP_diff : ∀ i j : Fin 7, |P12 i j - P12app i j| ≤ 1 / 10000000 := by
    intro i j
    have hcoeff : |(P12Tab i j).2| ≤ 1 := by fin_cases i <;> fin_cases j <;> decide
    have hcoeffR : |((P12Tab i j).2 : ℝ)| ≤ 1 := by exact_mod_cast hcoeff
    have heq : P12 i j - P12app i j = ((P12Tab i j).2 : ℝ) * (Real.sqrt 3 - (s3AppZ : ℝ) / (DP12 : ℝ)) := by
      dsimp [P12, P12app, P12AppZ, z3Eval]
      push_cast; field_simp [show (DP12 : ℝ) ≠ 0 by norm_num [DP12]]; ring
    rw [heq, abs_mul]
    calc |((P12Tab i j).2 : ℝ)| * |Real.sqrt 3 - (s3AppZ : ℝ) / (DP12 : ℝ)|
        ≤ 1 * (1 / 10000000) := mul_le_mul hcoeffR sqrt3_approx (abs_nonneg _) (by norm_num)
      _ = 1 / 10000000 := one_mul _
  have hA_norm : ∀ i : Fin 7, ∑ m : Fin 7, |A i m| ≤ 3 := by
    have hZ : ∀ i : Fin 7, ∑ m : Fin 7, |A_N12 i m| ≤ 30000 := by decide
    intro i
    have h1 : ∑ m : Fin 7, |A i m| = (∑ m : Fin 7, |(A_N12 i m : ℝ)|) / 10000 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [A]; rw [abs_div, abs_of_pos (show (0 : ℝ) < 10000 by norm_num)]
    rw [h1, div_le_iff₀ (by norm_num)]
    have := hZ i; exact_mod_cast this
  have hx0_bnd : ∀ j : Fin 6, 1 ≤ x0 j.castSucc ∧ x0 j.castSucc ≤ 2 := by
    have hZ : ∀ j : Fin 6, 1000000 ≤ x0_N12 j.castSucc ∧ x0_N12 j.castSucc ≤ 2000000 := by decide
    intro j; obtain ⟨a, b⟩ := hZ j
    have a' : (1000000 : ℝ) ≤ (x0_N12 j.castSucc : ℝ) := by exact_mod_cast a
    have b' : (x0_N12 j.castSucc : ℝ) ≤ 2000000 := by exact_mod_cast b
    dsimp [x0]; constructor <;> linarith
  have hL0_bnd : 0 ≤ x0 (Fin.last 6) ∧ x0 (Fin.last 6) ≤ 2 := by
    dsimp [x0, x0_N12]; norm_num
  have hphi_bnd : ∀ j : Fin 6, |phi (x0 j.castSucc)| ≤ 1 := by
    intro j; obtain ⟨a, b⟩ := hx0_bnd j
    have h1 : phi 2 ≤ phi (x0 j.castSucc) := by
      unfold phi; nlinarith [sq_nonneg (x0 j.castSucc - 2)]
    have h2 : phi (x0 j.castSucc) ≤ phi 1 := by
      unfold phi; nlinarith [sq_nonneg (x0 j.castSucc - 1)]
    norm_num [phi] at h1 h2
    unfold phi; rw [abs_le]; constructor <;> linarith
  have hPapp_sum : ∀ i : Fin 7, ∑ j : Fin 6, |P12app i j.succ| ≤ 12 := by
    have hZ : ∀ i : Fin 7, ∑ j : Fin 6, |P12AppZ i j.succ| ≤ 12 * DP12 := by decide
    intro i
    have h1 : ∑ j : Fin 6, |P12app i j.succ| = (∑ j : Fin 6, |(P12AppZ i j.succ : ℝ)|) / (DP12 : ℝ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [P12app]; rw [abs_div, abs_of_pos (show (0 : ℝ) < (DP12 : ℝ) by norm_num [DP12])]
    rw [h1, div_le_iff₀ (by norm_num [DP12])]
    have := hZ i; exact_mod_cast this
  have hlam_app_bnd : ∀ i : Fin 7, |schemeLam P12app x0 i| ≤ 25 := by
    intro i; unfold schemeLam
    refine le_trans (abs_add_le _ _) ?_
    have hs : |∑ j : Fin 6, P12app i j.succ * x0 j.castSucc| ≤ 24 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∑ j : Fin 6, |P12app i j.succ * x0 j.castSucc| ≤
          ∑ j : Fin 6, |P12app i j.succ| * 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ x0 j.castSucc by linarith [(hx0_bnd j).1])]
        exact mul_le_mul_of_nonneg_left (hx0_bnd j).2 (abs_nonneg _)
      rw [← Finset.sum_mul] at h1; linarith [hPapp_sum i]
    norm_num; linarith
  have hlam_diff : ∀ i : Fin 7, |schemeLam P12 x0 i - schemeLam P12app x0 i| ≤ 12 / 10000000 := by
    intro i; unfold schemeLam
    rw [show (1 + ∑ j : Fin 6, P12 i j.succ * x0 j.castSucc) -
        (1 + ∑ j : Fin 6, P12app i j.succ * x0 j.castSucc) =
        ∑ j : Fin 6, (P12 i j.succ - P12app i j.succ) * x0 j.castSucc by
      simp only [Finset.sum_sub_distrib, sub_mul]; ring]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∑ j : Fin 6, |(P12 i j.succ - P12app i j.succ) * x0 j.castSucc| ≤
        ∑ _j : Fin 6, (2 / 10000000 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ x0 j.castSucc by linarith [(hx0_bnd j).1])]
      calc |P12 i j.succ - P12app i j.succ| * x0 j.castSucc
          ≤ (1 / 10000000) * 2 := mul_le_mul (hP_diff i j.succ) (hx0_bnd j).2 (by linarith [(hx0_bnd j).1]) (by norm_num)
        _ = 2 / 10000000 := by norm_num
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hmu_diff : ∀ i : Fin 7, |schemeMu P12 x0 i - schemeMu P12app x0 i| ≤ 6 / 10000000 := by
    intro i; unfold schemeMu
    rw [show (1 + ∑ j : Fin 6, P12 i j.succ * phi (x0 j.castSucc)) -
        (1 + ∑ j : Fin 6, P12app i j.succ * phi (x0 j.castSucc)) =
        ∑ j : Fin 6, (P12 i j.succ - P12app i j.succ) * phi (x0 j.castSucc) by
      simp only [Finset.sum_sub_distrib, sub_mul]; ring]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have h1 : ∑ j : Fin 6, |(P12 i j.succ - P12app i j.succ) * phi (x0 j.castSucc)| ≤
        ∑ _j : Fin 6, (1 / 10000000 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      calc |P12 i j.succ - P12app i j.succ| * |phi (x0 j.castSucc)|
          ≤ (1 / 10000000) * 1 := mul_le_mul (hP_diff i j.succ) (hphi_bnd j) (abs_nonneg _) (by norm_num)
        _ = 1 / 10000000 := mul_one _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have hF_diff : ∀ i : Fin 7, |schemeF P12 x0 i - schemeF P12app x0 i| ≤ 4 / 1000000 := by
    intro i; unfold schemeF
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte]; linarith [hmu_diff 0]
    · simp only [hi, ↓reduceIte]
      by_cases hi15 : i = 1 ∨ i = 5
      · have hlam_small : |schemeLam P12app x0 i| ≤ 3 := by
          have h15 : |lam0Z DP12 P12AppZ x0_N12 1| ≤ 3 * DP12 * 1000000 ∧
              |lam0Z DP12 P12AppZ x0_N12 5| ≤ 3 * DP12 * 1000000 := by decide
          have hlam_eq' : schemeLam P12app x0 i = (lam0Z DP12 P12AppZ x0_N12 i : ℝ) / ((DP12 : ℝ) * 1000000) := by
            unfold schemeLam lam0Z P12app x0; push_cast; rw [add_div, Finset.sum_div]; congr 1
            · field_simp [show (DP12 : ℝ) ≠ 0 by norm_num [DP12]]
            · refine Finset.sum_congr rfl fun j _ => by ring
          rw [hlam_eq', abs_div, abs_of_pos (show (0 : ℝ) < (DP12 : ℝ) * 1000000 by norm_num [DP12]),
            div_le_iff₀ (show (0 : ℝ) < (DP12 : ℝ) * 1000000 by norm_num [DP12])]
          rcases hi15 with rfl | rfl
          · have := h15.1; exact_mod_cast this
          · have := h15.2; exact_mod_cast this
        have hlam_diff2 : |schemeLam P12 x0 i - schemeLam P12app x0 i| ≤ 4 / 10000000 := by
          have hzero : ∀ j : Fin 6, j ≠ 0 → j ≠ 4 → (P12Tab i j.succ).2 = 0 := by
            rcases hi15 with rfl | rfl <;> (intro j h0 h4; fin_cases j <;> simp at h0 h4 ⊢ <;> decide)
          unfold schemeLam
          rw [show (1 + ∑ j : Fin 6, P12 i j.succ * x0 j.castSucc) -
              (1 + ∑ j : Fin 6, P12app i j.succ * x0 j.castSucc) =
              ∑ j : Fin 6, (P12 i j.succ - P12app i j.succ) * x0 j.castSucc by
            simp only [Finset.sum_sub_distrib, sub_mul]; ring]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [Fin.sum_univ_six]
          have hterm0 : ∀ j : Fin 6, j ≠ 0 → j ≠ 4 → P12 i j.succ - P12app i j.succ = 0 := by
            intro j h0 h4
            dsimp [P12, P12app, P12AppZ, z3Eval]
            rw [hzero j h0 h4]; simp; field_simp [show (DP12 : ℝ) ≠ 0 by norm_num [DP12]]; ring
          have hbound : ∀ j : Fin 6, |(P12 i j.succ - P12app i j.succ) * x0 j.castSucc| ≤ 2 / 10000000 := by
            intro j; rw [abs_mul, abs_of_nonneg (show 0 ≤ x0 j.castSucc by linarith [(hx0_bnd j).1])]
            have := mul_le_mul (hP_diff i j.succ) (hx0_bnd j).2 (by linarith [(hx0_bnd j).1]) (by norm_num)
            linarith
          simp only [hterm0 1 (by decide) (by decide), hterm0 2 (by decide) (by decide),
            hterm0 3 (by decide) (by decide), hterm0 5 (by decide) (by decide), zero_mul, abs_zero,
            add_zero]
          linarith [hbound 0, hbound 4]
        have hsq2 : |(schemeLam P12 x0 i) ^ 2 - (schemeLam P12app x0 i) ^ 2| ≤ 25 / 10000000 := by
          have : (schemeLam P12 x0 i) ^ 2 - (schemeLam P12app x0 i) ^ 2 =
              (schemeLam P12 x0 i - schemeLam P12app x0 i) *
              ((schemeLam P12 x0 i - schemeLam P12app x0 i) + 2 * schemeLam P12app x0 i) := by ring
          rw [this, abs_mul]
          have hsum : |(schemeLam P12 x0 i - schemeLam P12app x0 i) + 2 * schemeLam P12app x0 i| ≤ 61 / 10 := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_two]; linarith [hlam_diff2, hlam_small]
          have hmul := mul_le_mul hlam_diff2 hsum (abs_nonneg _) (by norm_num)
          linarith
        have hL0' : x0 (Fin.last 6) ≤ 12 / 10 := by dsimp [x0, x0_N12]; norm_num
        have hsub : (schemeMu P12 x0 i - x0 (Fin.last 6) * (schemeLam P12 x0 i) ^ 2) -
            (schemeMu P12app x0 i - x0 (Fin.last 6) * (schemeLam P12app x0 i) ^ 2) =
            (schemeMu P12 x0 i - schemeMu P12app x0 i) -
            x0 (Fin.last 6) * ((schemeLam P12 x0 i) ^ 2 - (schemeLam P12app x0 i) ^ 2) := by ring
        rw [hsub]
        refine le_trans (abs_sub _ _) ?_
        rw [abs_mul, abs_of_nonneg hL0_bnd.1]
        have hmul := mul_le_mul hL0' hsq2 (abs_nonneg _) (by norm_num)
        linarith [hmu_diff i, hmul]
      · have hPeq : ∀ j : Fin 7, P12 i j = P12app i j := by
          intro j
          have hz : (P12Tab i j).2 = 0 := by
            fin_cases i <;> simp at hi15 <;> fin_cases j <;> decide
          dsimp [P12, P12app, P12AppZ, z3Eval]; rw [hz]; simp
          field_simp [show (DP12 : ℝ) ≠ 0 by norm_num [DP12]]
        have hl : schemeLam P12 x0 i = schemeLam P12app x0 i := by
          unfold schemeLam; congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hPeq]
        have hm : schemeMu P12 x0 i = schemeMu P12app x0 i := by
          unfold schemeMu; congr 1; refine Finset.sum_congr rfl fun j _ => by rw [hPeq]
        rw [hl, hm, sub_self, abs_zero]; norm_num
  have hJ_diff : ∀ m j : Fin 7, |schemeJ P12 x0 m j - schemeJ P12app x0 m j| ≤ 1 / 1000 := by
    intro m j; unfold schemeJ
    split_ifs with h hm0 hm0
    · let jj : Fin 6 := ⟨j.val, h⟩
      rw [← sub_mul, abs_mul]
      have h1 : |(3 - 3 * x0 jj.castSucc ^ 2) / 2| ≤ 5 := by
        obtain ⟨a, b⟩ := hx0_bnd jj
        rw [abs_le]; constructor <;> nlinarith
      have := mul_le_mul (hP_diff 0 jj.succ) h1 (abs_nonneg _) (by norm_num)
      linarith
    · set jj : Fin 6 := ⟨j.val, h⟩
      have h1 : |(P12 m jj.succ - P12app m jj.succ) * ((3 - 3 * x0 jj.castSucc ^ 2) / 2)| ≤ 5 / 10000000 := by
        rw [abs_mul]
        have hb : |(3 - 3 * x0 jj.castSucc ^ 2) / 2| ≤ 5 := by
          obtain ⟨a, b⟩ := hx0_bnd jj; rw [abs_le]; constructor <;> nlinarith
        have := mul_le_mul (hP_diff m jj.succ) hb (abs_nonneg _) (by norm_num); linarith
      have h2 : |2 * x0 (Fin.last 6) * (schemeLam P12 x0 m * P12 m jj.succ -
          schemeLam P12app x0 m * P12app m jj.succ)| ≤ 1 / 2000 := by
        have hdecomp : schemeLam P12 x0 m * P12 m jj.succ - schemeLam P12app x0 m * P12app m jj.succ =
            (schemeLam P12 x0 m - schemeLam P12app x0 m) * P12 m jj.succ +
            schemeLam P12app x0 m * (P12 m jj.succ - P12app m jj.succ) := by ring
        rw [abs_mul, abs_of_nonneg (by linarith [hL0_bnd.1]), hdecomp]
        have hPm : |P12 m jj.succ| ≤ 3 := by
          have h1' : |P12app m jj.succ| ≤ 2 := by
            have hZ : ∀ a b : Fin 7, |P12AppZ a b| ≤ 2 * DP12 := by decide
            dsimp [P12app]
            rw [abs_div, abs_of_pos (show (0 : ℝ) < (DP12 : ℝ) by norm_num [DP12]),
              div_le_iff₀ (show (0 : ℝ) < (DP12 : ℝ) by norm_num [DP12])]
            exact_mod_cast hZ m jj.succ
          have := abs_add_le (P12 m jj.succ - P12app m jj.succ) (P12app m jj.succ)
          rw [sub_add_cancel] at this; linarith [hP_diff m jj.succ]
        have hsum : |(schemeLam P12 x0 m - schemeLam P12app x0 m) * P12 m jj.succ +
            schemeLam P12app x0 m * (P12 m jj.succ - P12app m jj.succ)| ≤ 1 / 10000 := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul]
          have t1 := mul_le_mul (hlam_diff m) hPm (abs_nonneg _) (by norm_num)
          have t2 := mul_le_mul (hlam_app_bnd m) (hP_diff m jj.succ) (abs_nonneg _) (by norm_num)
          linarith
        nlinarith [hL0_bnd.2]
      have hre : (P12 m jj.succ * ((3 - 3 * x0 jj.castSucc ^ 2) / 2) -
          2 * x0 (Fin.last 6) * schemeLam P12 x0 m * P12 m jj.succ) -
          (P12app m jj.succ * ((3 - 3 * x0 jj.castSucc ^ 2) / 2) -
          2 * x0 (Fin.last 6) * schemeLam P12app x0 m * P12app m jj.succ) =
          (P12 m jj.succ - P12app m jj.succ) * ((3 - 3 * x0 jj.castSucc ^ 2) / 2) -
          2 * x0 (Fin.last 6) * (schemeLam P12 x0 m * P12 m jj.succ -
            schemeLam P12app x0 m * P12app m jj.succ) := by ring
      rw [hre]; exact le_trans (abs_sub _ _) (by linarith)
    · simp
    · rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
      have : (schemeLam P12 x0 m) ^ 2 - (schemeLam P12app x0 m) ^ 2 =
          (schemeLam P12 x0 m - schemeLam P12app x0 m) *
          ((schemeLam P12 x0 m - schemeLam P12app x0 m) + 2 * schemeLam P12app x0 m) := by ring
      rw [this, abs_mul]
      have hsum : |(schemeLam P12 x0 m - schemeLam P12app x0 m) + 2 * schemeLam P12app x0 m| ≤ 51 := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_two]; linarith [hlam_diff m, hlam_app_bnd m]
      have hmul := mul_le_mul (hlam_diff m) hsum (abs_nonneg _) (by norm_num)
      linarith
  have hrem_diff : ∀ m : Fin 7, schemeRem P12 x0 (1 / 20000) m ≤ schemeRem P12app x0 (1 / 20000) m + 1 / 100 := by
    intro m; unfold schemeRem
    have hPabs : ∀ j : Fin 6, |P12 m j.succ| ≤ |P12app m j.succ| + 1 / 10000000 := fun j => by
      have := abs_add_le (P12 m j.succ - P12app m j.succ) (P12app m j.succ)
      rw [sub_add_cancel] at this; linarith [hP_diff m j.succ]
    have hphiR_le : ∑ j : Fin 6, |P12 m j.succ| * (3 / 2 * (2 * |x0 j.castSucc| + 1 / 20000) * (1 / 20000)) ≤
        (∑ j : Fin 6, |P12app m j.succ| * (3 / 2 * (2 * |x0 j.castSucc| + 1 / 20000) * (1 / 20000))) + 1 / 1000 := by
      have hle : ∑ j : Fin 6, |P12 m j.succ| * (3 / 2 * (2 * |x0 j.castSucc| + 1 / 20000) * (1 / 20000)) ≤
          ∑ j : Fin 6, (|P12app m j.succ| * (3 / 2 * (2 * |x0 j.castSucc| + 1 / 20000) * (1 / 20000)) + 1 / 10000) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hx : |x0 j.castSucc| ≤ 2 := by rw [abs_of_nonneg (by linarith [(hx0_bnd j).1])]; exact (hx0_bnd j).2
        have hpos : 0 ≤ (3 / 2 : ℝ) * (2 * |x0 j.castSucc| + 1 / 20000) * (1 / 20000) := by positivity
        have h1 := mul_le_mul_of_nonneg_right (hPabs j) hpos
        nlinarith
      rw [Finset.sum_add_distrib] at hle; simp at hle; linarith
    by_cases hm : m = 0
    · subst hm; simp only [↓reduceIte]; linarith
    · simp only [hm, ↓reduceIte]
      set S := ∑ j : Fin 6, |P12 m j.succ|
      set Sa := ∑ j : Fin 6, |P12app m j.succ|
      set l0 := |schemeLam P12 x0 m|
      set l0a := |schemeLam P12app x0 m|
      set L0 := |x0 (Fin.last 6)|
      have hS_le : S ≤ Sa + 6 / 10000000 := by
        have h1 : S ≤ ∑ j : Fin 6, (|P12app m j.succ| + 1 / 10000000) :=
          Finset.sum_le_sum fun j _ => hPabs j
        rw [Finset.sum_add_distrib] at h1; simp at h1; linarith
      have hl_le : l0 ≤ l0a + 12 / 10000000 := by
        have := abs_add_le (schemeLam P12 x0 m - schemeLam P12app x0 m) (schemeLam P12app x0 m)
        rw [sub_add_cancel] at this; linarith [hlam_diff m]
      have hSa_bnd : 0 ≤ Sa ∧ Sa ≤ 12 := ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, hPapp_sum m⟩
      have hl0a_bnd : 0 ≤ l0a ∧ l0a ≤ 25 := ⟨abs_nonneg _, hlam_app_bnd m⟩
      have hL0_abs : 0 ≤ L0 ∧ L0 ≤ 2 := ⟨abs_nonneg _, by
        rw [show L0 = |x0 (Fin.last 6)| from rfl, abs_of_nonneg hL0_bnd.1]; exact hL0_bnd.2⟩
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hl00 : 0 ≤ l0 := abs_nonneg _
      have hSl : S * l0 ≤ Sa * l0a + 1 / 10000 := by
        nlinarith [hS_le, hl_le, hSa_bnd.1, hSa_bnd.2, hl0a_bnd.1, hl0a_bnd.2, hS0, hl00]
      have hS2 : S ^ 2 ≤ Sa ^ 2 + 1 / 10000 := by
        nlinarith [hS_le, hSa_bnd.1, hSa_bnd.2, hS0]
      have hLS2 : L0 * S ^ 2 ≤ L0 * Sa ^ 2 + 1 / 1000 := by
        nlinarith [hS2, hL0_abs.1, hL0_abs.2]
      linarith [hphiR_le, hSl, hS2, hLS2]
  -- Apply exists scheme root to EXACT P12!
  have hstep12 : ∀ i, |∑ j, A i j * schemeF P12 x0 j| ≤ (1 / 20000 : ℝ) / 2 := by
    intro i
    have hsplit : ∑ j, A i j * schemeF P12 x0 j =
        (∑ j, A i j * schemeF P12app x0 j) + ∑ j, A i j * (schemeF P12 x0 j - schemeF P12app x0 j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine le_trans (abs_add_le _ _) ?_
    have ht1 : |∑ j, A i j * schemeF P12app x0 j| ≤ 1 / 100000 := by
      have h := happ.1 i; norm_num at h ⊢; linarith
    have ht2 : |∑ j, A i j * (schemeF P12 x0 j - schemeF P12app x0 j)| ≤ 3 * (4 / 1000000) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∑ j, |A i j * (schemeF P12 x0 j - schemeF P12app x0 j)| ≤
          (∑ j, |A i j|) * (4 / 1000000) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF_diff j) (abs_nonneg _)
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hA_norm i) (by norm_num))
    linarith
  have hIAJ12 : ∀ i, ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12 x0 m j| ≤ 1 / 10 := by
    intro i
    have h1 : ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12 x0 m j| ≤
        (∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12app x0 m j|) +
        ∑ j : Fin 7, ∑ m : Fin 7, |A i m| * |schemeJ P12 x0 m j - schemeJ P12app x0 m j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : (if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12 x0 m j =
          ((if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12app x0 m j) -
          ∑ m, A i m * (schemeJ P12 x0 m j - schemeJ P12app x0 m j) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]
      refine le_trans (abs_sub _ _) (add_le_add le_rfl ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
      rw [abs_mul]
    have h2 : ∑ j : Fin 7, ∑ m : Fin 7, |A i m| * |schemeJ P12 x0 m j - schemeJ P12app x0 m j| ≤
        7 * (3 * (1 / 1000)) := by
      have hrow : ∀ j : Fin 7, ∑ m : Fin 7, |A i m| * |schemeJ P12 x0 m j - schemeJ P12app x0 m j| ≤
          3 * (1 / 1000) := fun j => by
        have hle : ∑ m, |A i m| * |schemeJ P12 x0 m j - schemeJ P12app x0 m j| ≤
            (∑ m, |A i m|) * (1 / 1000) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (hJ_diff m j) (abs_nonneg _)
        exact le_trans hle (mul_le_mul_of_nonneg_right (hA_norm i) (by norm_num))
      calc ∑ j : Fin 7, ∑ m : Fin 7, |A i m| * |schemeJ P12 x0 m j - schemeJ P12app x0 m j|
          ≤ ∑ _j : Fin 7, (3 * (1 / 1000) : ℝ) := Finset.sum_le_sum fun j _ => hrow j
        _ = 7 * (3 * (1 / 1000)) := by simp
    have hbase : ∑ j, |(if i = j then (1 : ℝ) else 0) - ∑ m, A i m * schemeJ P12app x0 m j| ≤ 1 / 20 := by
      simpa using happ.2.1 i
    linarith
  have hAR12 : ∀ i, ∑ m, |A i m| * schemeRem P12 x0 (1 / 20000) m ≤ 2 / 5 := by
    intro i
    have h1 : ∑ m, |A i m| * schemeRem P12 x0 (1 / 20000) m ≤
        (∑ m, |A i m| * schemeRem P12app x0 (1 / 20000) m) + (∑ m, |A i m|) * (1 / 100) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      have := mul_le_mul_of_nonneg_left (hrem_diff m) (abs_nonneg (A i m))
      linarith
    have hbase : ∑ m, |A i m| * schemeRem P12app x0 (1 / 20000) m ≤ 3 / 10 := by
      simpa using happ.2.2 i
    linarith [hA_norm i]
  obtain ⟨x, hx_ball, hx_zero⟩ :=
    exists_scheme_root P12 x0 A (by norm_num : (0 : ℝ) < 1 / 20000) hstep12 hIAJ12 hAR12
  let vals : Fin 7 → ℝ := fun j => if h : j = 0 then 1 else x (j.pred h).castSucc
  have hvals_succ : ∀ j : Fin 6, vals j.succ = x j.castSucc := fun j => by simp [vals]
  have hvals0 : vals 0 = 1 := by simp [vals]
  have hrng : ∀ j : Fin 6, 1 < vals j.succ ∧ vals j.succ < 2 := by
    have hZ : ∀ j : Fin 6, 1000200 ≤ x0_N12 j.castSucc ∧ x0_N12 j.castSucc ≤ 1999800 := by decide
    intro j; rw [hvals_succ]
    have hb1 := hx_ball j.castSucc; obtain ⟨a, b⟩ := hZ j
    have a' : (1000200 : ℝ) ≤ (x0_N12 j.castSucc : ℝ) := by exact_mod_cast a
    have b' : (x0_N12 j.castSucc : ℝ) ≤ 1999800 := by exact_mod_cast b
    rw [abs_le] at hb1; dsimp [x0] at hb1; constructor <;> linarith
  have hL : 0 < x (Fin.last 6) := by
    have hb1 := hx_ball (Fin.last 6); rw [abs_le] at hb1; dsimp [x0, x0_N12] at hb1
    change 0 < x 6; linarith
  have hlam_eq : ∀ i : Fin 7, ∑ j : Fin 7, P12 i j * vals j = schemeLam P12 x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeLam
    have hp0 : P12 i 0 = 1 := by fin_cases i <;> simp [P12, P12Tab, z3Eval]
    simp only [hp0, hvals0, mul_one, hvals_succ]
  have hmu_eq : ∀ i : Fin 7, ∑ j : Fin 7, P12 i j * phi (vals j) = schemeMu P12 x i := by
    intro i; rw [Fin.sum_univ_succ]; unfold schemeMu
    have hp0 : P12 i 0 = 1 := by fin_cases i <;> simp [P12, P12Tab, z3Eval]
    have hphi1 : phi 1 = 1 := by norm_num [phi]
    simp only [hp0, hvals0, hphi1, mul_one, hvals_succ]
  have hne : ∀ i : Fin 7, ∑ j : Fin 7, P12 i j * vals j ≠ 0 := by
    have hlZ : ∀ i : Fin 7, 1000 * DP12 * 100 < |lam0Z DP12 P12AppZ x0_N12 i| := by decide
    intro i; rw [hlam_eq]
    have hdiff_x : |schemeLam P12 x i - schemeLam P12 x0 i| ≤ 13 / 20000 := by
      unfold schemeLam
      rw [show (1 + ∑ j : Fin 6, P12 i j.succ * x j.castSucc) -
          (1 + ∑ j : Fin 6, P12 i j.succ * x0 j.castSucc) =
          ∑ j : Fin 6, P12 i j.succ * (x j.castSucc - x0 j.castSucc) by
        simp only [Finset.sum_sub_distrib, mul_sub]; ring]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : ∑ j : Fin 6, |P12 i j.succ * (x j.castSucc - x0 j.castSucc)| ≤
          (∑ j : Fin 6, |P12 i j.succ|) * (1 / 20000) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_ball j.castSucc) (abs_nonneg _)
      have hS : ∑ j : Fin 6, |P12 i j.succ| ≤ 13 := by
        have hle : ∑ j : Fin 6, |P12 i j.succ| ≤ ∑ j : Fin 6, (|P12app i j.succ| + 1 / 10000000) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := abs_add_le (P12 i j.succ - P12app i j.succ) (P12app i j.succ)
          rw [sub_add_cancel] at this; linarith [hP_diff i j.succ]
        rw [Finset.sum_add_distrib] at hle; simp at hle; linarith [hPapp_sum i]
      have hmul := mul_le_mul_of_nonneg_right hS (by norm_num : (0 : ℝ) ≤ 1 / 20000)
      linarith
    have hlam0_eq : schemeLam P12app x0 i = (lam0Z DP12 P12AppZ x0_N12 i : ℝ) / ((DP12 : ℝ) * 1000000) := by
      unfold schemeLam lam0Z P12app x0; push_cast; rw [add_div, Finset.sum_div]; congr 1
      · field_simp [show (DP12 : ℝ) ≠ 0 by norm_num [DP12]]
      · refine Finset.sum_congr rfl fun j _ => by ring
    have hl_lb : 1 / 10 < |schemeLam P12app x0 i| := by
      rw [hlam0_eq, abs_div, abs_of_pos (show (0 : ℝ) < (DP12 : ℝ) * 1000000 by norm_num [DP12]),
        lt_div_iff₀ (show (0 : ℝ) < (DP12 : ℝ) * 1000000 by norm_num [DP12])]
      have h1 := hlZ i
      have h1R : (1000 : ℝ) * (DP12 : ℝ) * 100 < |(lam0Z DP12 P12AppZ x0_N12 i : ℝ)| := by exact_mod_cast h1
      linarith
    intro heq
    rw [heq] at hdiff_x
    have htri := abs_add_le (schemeLam P12 x i - schemeLam P12 x0 i)
      (schemeLam P12 x0 i - schemeLam P12app x0 i)
    rw [heq, sub_add_sub_cancel, zero_sub, abs_neg] at htri
    linarith [hlam_diff i, hdiff_x]
  have hvals_inj : Function.Injective vals := by
    have hsepZ : ∀ i j : Fin 6, i = j ∨ 200 ≤ |x0_N12 i.castSucc - x0_N12 j.castSucc| := by decide
    intro i j hij; by_contra hne_ij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hne_ij rfl
      | succ j' => linarith [(hrng j').1, hvals0]
    | succ i' =>
      cases j using Fin.cases with
      | zero => linarith [(hrng i').1, hvals0]
      | succ j' =>
        have hne' : i' ≠ j' := fun e => hne_ij (congrArg Fin.succ e)
        have hsepR : (200 : ℝ) ≤ |(x0_N12 i'.castSucc : ℝ) - (x0_N12 j'.castSucc : ℝ)| := by
          exact_mod_cast (hsepZ i' j').resolve_left hne'
        rw [hvals_succ, hvals_succ] at hij
        have hb1 := hx_ball i'.castSucc; have hb2 := hx_ball j'.castSucc
        have htri : |x0 i'.castSucc - x0 j'.castSucc| ≤
            |x i'.castSucc - x0 i'.castSucc| + |x j'.castSucc - x0 j'.castSucc| := by
          have : x0 i'.castSucc - x0 j'.castSucc =
              -(x i'.castSucc - x0 i'.castSucc) + (x j'.castSucc - x0 j'.castSucc) := by linarith
          rw [this]; exact le_trans (abs_add_le _ _) (by rw [abs_neg])
        have hdiv : |(x0_N12 i'.castSucc : ℝ) - (x0_N12 j'.castSucc : ℝ)| / 1000000 =
            |x0 i'.castSucc - x0 j'.castSucc| := by
          dsimp [x0]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        linarith
  -- Build the 7 orthogonal idempotents on Fin 12 via Z[sqrt(3)]!
  let basis (k : Fin 7) : Matrix (Fin 12) (Fin 12) ℝ :=
    Matrix.of fun u w => z3Eval (E12Tab k (dist12 u w)) / 12
  let spec (w : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ := ∑ k : Fin 7, w k • basis k
  have hbasis_mul : ∀ a b : Fin 7, basis a * basis b = if a = b then basis a else 0 := by
    have hZ : ∀ a b : Fin 7, ∀ d : Fin 12,
        (List.finRange 12).foldl
          (fun acc m => z3Add acc (z3Mul (E12Tab a (dist12 d m)) (E12Tab b (dist12 m 0)))) (0, 0) =
        if a = b then (12 * (E12Tab a (dist12 d 0)).1, 12 * (E12Tab a (dist12 d 0)).2) else (0, 0) := by
      decide
    intro a b; ext u w
    rw [Matrix.mul_apply]
    let d : Fin 12 := ⟨(u.val + 12 - w.val) % 12, by omega⟩
    let shift : Fin 12 ≃ Fin 12 :=
      { toFun := fun m => ⟨(m.val + w.val) % 12, by omega⟩
        invFun := fun m => ⟨(m.val + 12 - w.val) % 12, by omega⟩
        left_inv := fun m => by ext; dsimp; omega
        right_inv := fun m => by ext; dsimp; omega }
    have hd1 : ∀ m : Fin 12, dist12 u (shift m) = dist12 d m := by
      intro m; dsimp [dist12, d, shift]; ext; dsimp; omega
    have hd2 : ∀ m : Fin 12, dist12 (shift m) w = dist12 m 0 := by
      intro m; dsimp [dist12, shift]; ext; dsimp; omega
    have hd3 : dist12 u w = dist12 d 0 := by
      dsimp [dist12, d]; ext; dsimp; omega
    have hsum : ∑ m : Fin 12, basis a u m * basis b m w =
        (∑ m : Fin 12, z3Eval (z3Mul (E12Tab a (dist12 d m)) (E12Tab b (dist12 m 0)))) / 144 := by
      rw [← Fintype.sum_equiv shift (fun m => basis a u (shift m) * basis b (shift m) w)
        (fun m => basis a u m * basis b m w) (fun _ => rfl)]
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [basis]; rw [hd1 m, hd2 m, z3Eval_mul]; ring
    rw [hsum, ← z3Sum_eval, hZ a b d]
    by_cases hab : a = b
    · subst hab; simp [basis, hd3, z3Eval]; ring
    · simp [hab, z3Eval]
  have hspec_mul : ∀ w1 w2, spec w1 * spec w2 = spec (fun k => w1 k * w2 k) := by
    intro w1 w2; dsimp [spec]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, hbasis_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_ite_eq]
  have hspec_smul : ∀ z w, z • spec w = spec (fun k => z * w k) := fun z w => by
    simp [spec, Finset.smul_sum, smul_smul]
  have hspec_one : spec (fun _ => 1) = 1 := by
    have hZ : ∀ d : Fin 7,
        (List.finRange 7).foldl (fun acc k => z3Add acc (E12Tab k d)) (0, 0) =
          if d = 0 then (12, 0) else (0, 0) := by decide
    ext u w
    dsimp [spec, basis]
    simp only [Matrix.sum_apply, one_smul, Matrix.of_apply, ← Finset.sum_div,
      ← z3Sum_eval, hZ]
    have hd0 : dist12 u w = 0 ↔ u = w := by fin_cases u <;> fin_cases w <;> decide
    by_cases huw : u = w
    · subst huw; simp [hd0.mpr rfl, z3Eval]
    · have hne0 : dist12 u w ≠ 0 := fun h => huw (hd0.mp h)
      simp [huw, hne0, z3Eval]
  have hspec_det : ∀ {w : Fin 7 → ℝ}, (∀ k, w k ≠ 0) → (spec w).det ≠ 0 := by
    intro w hw
    apply Matrix.det_ne_zero_of_right_inverse (B := spec (fun k => (w k)⁻¹))
    rw [hspec_mul]
    have h1 : (fun k => w k * (w k)⁻¹) = fun _ => 1 := funext fun k => mul_inv_cancel₀ (hw k)
    rw [h1, hspec_one]
  let mkMat (v : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ := Matrix.of fun u w => v (dist12 u w)
  have hmkMat_spec : ∀ v : Fin 7 → ℝ, mkMat v = spec (fun k => ∑ j : Fin 7, P12 k j * v j) := by
    have hZ : ∀ j d : Fin 7,
        (List.finRange 7).foldl (fun acc k => z3Add acc (z3Mul (P12Tab k j) (E12Tab k d))) (0, 0) =
          if j = d then (12, 0) else (0, 0) := by decide
    intro v; ext u w
    dsimp [mkMat, spec]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp [basis]
    have hswap : ∑ k : Fin 7, (∑ j : Fin 7, P12 k j * v j) * (z3Eval (E12Tab k (dist12 u w)) / 12) =
        ∑ j : Fin 7, v j * ((∑ k : Fin 7, z3Eval (z3Mul (P12Tab k j) (E12Tab k (dist12 u w)))) / 12) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [P12]; rw [z3Eval_mul]; ring
    rw [hswap]
    have hterm : ∀ j : Fin 7, v j * ((∑ k : Fin 7, z3Eval (z3Mul (P12Tab k j) (E12Tab k (dist12 u w)))) / 12) =
        if j = dist12 u w then v j else 0 := by
      intro j
      rw [← z3Sum_eval, hZ j (dist12 u w)]
      by_cases hjd : j = dist12 u w
      · subst hjd; simp [z3Eval]
      · simp [hjd, z3Eval]
    simp_rw [hterm]
    simp
  have hcenter_spec : pCenter (Fin 12) = spec (fun k => if k = 0 then 0 else 1) := by
    have h1 : spec (fun k => if k = 0 then 0 else 1) = spec (fun _ => 1) - basis 0 := by
      dsimp [spec]
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, zero_smul, zero_add, one_smul, Fin.succ_ne_zero]
      abel
    rw [h1, hspec_one]
    dsimp only [pCenter, basis]
    congr 1; ext u w
    have he0 : E12Tab 0 (dist12 u w) = (1, 0) := by
      have : ∀ d : Fin 7, E12Tab 0 d = (1, 0) := by decide
      exact this _
    simp [he0, z3Eval]
  let K := mkMat vals
  let H := mkMat (fun j => phi (vals j))
  have hgram : H = x (Fin.last 6) • (K * pCenter (Fin 12) * K) := by
    dsimp [H, K]
    rw [hmkMat_spec (fun j => phi (vals j)), hmkMat_spec vals, hcenter_spec, hspec_mul, hspec_mul, hspec_smul]
    congr 1; funext i
    cases i using Fin.cases with
    | zero =>
      have h0 : ∑ j : Fin 7, P12 0 j * phi (vals j) = 0 := by
        rw [hmu_eq 0]; simpa [schemeF] using hx_zero 0
      simp [h0]
    | succ i' =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, mul_one, ← sq, hmu_eq, hlam_eq]
      have hz := hx_zero i'.succ
      simp only [schemeF, Fin.succ_ne_zero, ↓reduceIte] at hz
      exact sub_eq_zero.mp hz
  have hdist_sym : ∀ u w : Fin 12, dist12 u w = dist12 w u := by decide
  have hsym : K.conjTranspose = K := by
    ext u w; simp [K, mkMat, Matrix.conjTranspose_apply, hdist_sym]
  have hdet : K.det ≠ 0 := by dsimp [K]; rw [hmkMat_spec vals]; exact hspec_det hne
  obtain ⟨hpsd, hrank⟩ := pCenter_psd_rank hL hsym hdet hgram
  have hker : H *ᵥ (1 : Fin 12 → ℝ) = 0 := by
    have hmean : basis 0 *ᵥ (1 : Fin 12 → ℝ) = 1 := by
      funext u
      change (∑ w : Fin 12, basis 0 u w * 1) = 1
      have hb0 : ∀ w, basis 0 u w = (1 / 12 : ℝ) := fun w => by
        have : ∀ d : Fin 7, E12Tab 0 d = (1, 0) := by decide
        simp [basis, this, z3Eval]
      simp_rw [hb0, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hH0 : H * basis 0 = 0 := by
      dsimp [H]; rw [hmkMat_spec (fun j => phi (vals j))]
      have hb0 : basis 0 = spec (fun k => if k = 0 then 1 else 0) := by
        dsimp [spec]; rw [Fin.sum_univ_seven]; simp
      rw [hb0, hspec_mul]
      have h0 : ∑ j : Fin 7, P12 0 j * phi (vals j) = 0 := by
        rw [hmu_eq 0]; simpa [schemeF] using hx_zero 0
      have hzero : (fun k => (∑ j : Fin 7, P12 k j * phi (vals j)) *
          if k = 0 then 1 else 0) = fun _ => 0 := by
        funext k; by_cases hk : k = 0 <;> simp [hk, h0]
      rw [hzero]; simp [spec]
    conv_lhs => rw [← hmean]
    rw [Matrix.mulVec_mulVec, hH0, Matrix.zero_mulVec]
  let e : Fin (3 * (3 + 1) - 1 + 1) ≃ Fin 12 := finCongr (by decide)
  apply assemble_reindex e K H (pCenter (Fin 12)) hL
  · intro u w; rfl
  · intro u w; simp [K, mkMat, hdist_sym]
  · intro u
    have h0 : dist12 u u = 0 := by fin_cases u <;> decide
    simp [K, mkMat, h0, hvals0]
  · intro u w huw
    have hd0 : dist12 u w = 0 ↔ u = w := by fin_cases u <;> fin_cases w <;> decide
    have hne0 : dist12 u w ≠ 0 := fun h => huw (hd0.mp h)
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
    simpa [K, mkMat, ← hj] using hrng j
  · exact hpsd
  · simpa using hrank
  · exact hker
  · intro u w; simp [pCenter, Matrix.one_apply]
  · exact hgram
  · intro i j hij
    obtain ⟨w, hwu, hwv, hidx⟩ := circ12_comb_noref (e i) (e j) (e.injective.ne hij)
    refine ⟨e.symm w, fun H => hwu (by simpa using congrArg e H),
      fun H => hwv (by simpa using congrArg e H), ?_⟩
    simpa [K, mkMat] using fun heq => hidx (hvals_inj heq)

end Circ12Scheme

end OMA_H1_Part2

theorem OMA.solution : OMA.R_arxiv_2610_01216_R2.H1 := by
  intro q hq _
  have hq3 : 3 ≤ q := by
    by_contra h
    have : q ≤ 2 := by omega
    interval_cases q <;> omega
  by_cases hq7 : 7 ≤ q
  · exact OMA_H1_Proof.rect_exists_ge_seven q hq7
  · have hsmall : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    rcases hsmall with rfl | rfl | rfl | rfl
    · exact OMA_H1_Part2.exists_q3
    · exact OMA_H1_Part2.exists_q4
    · exact OMA_H1_Part2.exists_q5
    · exact OMA_H1_Part2.exists_q6
