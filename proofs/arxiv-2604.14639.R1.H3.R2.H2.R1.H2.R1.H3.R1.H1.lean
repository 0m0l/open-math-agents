import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Step H1 of arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1 (the case l = 3)

With `A = ∑_{i ≤ k} C(3k+1,i)^3`, `c = C(3k+1,k+1)` and the Franel numbers `F n = ∑ C(n,i)^3`, the claim is
`A * F(k+1) ≠ (A + c^3) * F(k)` for `k ≥ 1`.

* `k ≤ 7`: direct computation (binomials via `descFactorial / factorial`, kernel `decide`).
* `k ≥ 8`: strict inequality `A * F(k+1) < (A + c^3) * F(k)` from
  - a geometric prefix bound for the cubes (the ratio `C(3k+1,i)/C(3k+1,i+1) ≤ k/(2k+2)` for `i < k`),
    the cube analogue of the reduction's own `geom` lemma for `l = 2`;
  - Franel's recurrence `(n+2)^2 F(n+2) = (7n^2+21n+16) F(n+1) + 8(n+1)^2 F(n)`, proved here by a
    telescoping (WZ-type) certificate;
  - two-sided ratio bounds `8 - 8/n + 5/(2n^2) ≤ F(n)/F(n-1) ≤ 8 - 8/n + 11/(4n^2)` for `n ≥ 7`, by induction.
-/

namespace W70Franel
open Finset

/-- Franel numbers `F n = ∑ C(n,i)^3`. -/
def Fr (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), (n.choose i) ^ 3

/-- WZ-type certificate polynomial for the Franel recurrence. -/
def Pc (n k : ℚ) : ℚ :=
  4 * k ^ 3 - (18 * n + 30) * k ^ 2 + (27 * n ^ 2 + 93 * n + 78) * k - 2 * (n + 2) ^ 2 * (7 * n + 9)

def tt (n k : ℕ) : ℚ :=
  ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 3
    - (7 * (n : ℚ) ^ 2 + 21 * n + 16) * ((n + 1).choose k : ℚ) ^ 3
    - 8 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 3

lemma term (n k : ℕ) :
    ((n : ℚ) + 1) * tt n (k + 1) =
      ((n + 1).choose (k + 1) : ℚ) ^ 3 * Pc n ((k : ℚ) + 2)
        - ((n + 1).choose k : ℚ) ^ 3 * Pc n ((k : ℚ) + 1) := by
  rcases Nat.lt_or_ge (n + 2) (k + 1) with h | h
  · have h1 : (n + 2).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt h
    have h2 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h4 : (n + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [tt, h1, h2, h3, h4]
  · have a1 : (n + 1).choose (k + 1) * (n + 2) = (n + 2).choose (k + 1) * (n + 2 - (k + 1)) :=
      Nat.choose_mul_succ_eq (n + 1) (k + 1)
    have a3 : (n + 2) * (n + 1).choose k = (n + 2).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (n + 1) k
    have b1 : ((n + 1).choose (k + 1) : ℚ) * ((n : ℚ) + 2) =
        ((n + 2).choose (k + 1) : ℚ) * ((n : ℚ) + 1 - k) := by
      have := congrArg (Nat.cast (R := ℚ)) a1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at this
      push_cast at this
      linear_combination this
    have b2 : (n.choose (k + 1) : ℚ) * ((n : ℚ) + 1) =
        ((n + 1).choose (k + 1) : ℚ) * ((n : ℚ) - k) := by
      rcases Nat.lt_or_ge (n + 1) (k + 1) with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h', Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
        simp
      · have a2 : n.choose (k + 1) * (n + 1) = (n + 1).choose (k + 1) * (n + 1 - (k + 1)) :=
          Nat.choose_mul_succ_eq n (k + 1)
        have := congrArg (Nat.cast (R := ℚ)) a2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h'] at this
        push_cast at this
        linear_combination this
    have b3 : ((n : ℚ) + 2) * ((n + 1).choose k : ℚ) = ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
      have := congrArg (Nat.cast (R := ℚ)) a3
      push_cast at this
      linear_combination this
    have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have e1 : ((n + 1).choose (k + 1) : ℚ) = ((n + 2).choose (k + 1) : ℚ) * ((n : ℚ) + 1 - k) / ((n : ℚ) + 2) := by
      rw [eq_div_iff hn2]; linear_combination b1
    have e0 : (n.choose (k + 1) : ℚ) = ((n + 2).choose (k + 1) : ℚ) * ((n : ℚ) + 1 - k) * ((n : ℚ) - k) /
        (((n : ℚ) + 2) * ((n : ℚ) + 1)) := by
      rw [eq_div_iff (mul_ne_zero hn2 hn1)]
      linear_combination ((n : ℚ) + 2) * b2 + ((n : ℚ) - k) * b1
    have em : ((n + 1).choose k : ℚ) = ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) / ((n : ℚ) + 2) := by
      rw [eq_div_iff hn2]; linear_combination b3
    simp only [tt, Pc]
    rw [e0, e1, em]
    field_simp
    ring

lemma partial_sum (n N : ℕ) :
    ((n : ℚ) + 1) * ∑ k ∈ range (N + 1), tt n k = ((n + 1).choose N : ℚ) ^ 3 * Pc n ((N : ℚ) + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, sum_range_one, tt, Nat.choose_zero_right, Nat.cast_one, one_pow, Pc,
      Nat.cast_zero]
    ring
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, term n N]
    simp only [Pc]
    push_cast
    ring

lemma ext1 (n : ℕ) : ∑ k ∈ range (n + 3), ((n + 1).choose k : ℚ) ^ 3 = (Fr (n + 1) : ℚ) := by
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2)]
  simp [Fr]

lemma ext0 (n : ℕ) : ∑ k ∈ range (n + 3), (n.choose k : ℚ) ^ 3 = (Fr n : ℚ) := by
  rw [sum_range_succ, sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 2),
    Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
  simp [Fr]

lemma ext2 (n : ℕ) : ∑ k ∈ range (n + 3), ((n + 2).choose k : ℚ) ^ 3 = (Fr (n + 2) : ℚ) := by
  simp [Fr]

/-- Franel's recurrence. -/
theorem franel_rec (n : ℕ) :
    (n + 2) ^ 2 * Fr (n + 2) = (7 * n ^ 2 + 21 * n + 16) * Fr (n + 1) + 8 * (n + 1) ^ 2 * Fr n := by
  have hp := partial_sum n (n + 2)
  rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 2)] at hp
  have hs : ∑ k ∈ range (n + 3), tt n k = 0 := by
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 1) * ∑ k ∈ range (n + 3), tt n k = 0 := by
      rw [show n + 3 = n + 2 + 1 by omega, hp]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hn1
    · exact h
  simp only [tt, sum_sub_distrib, ← mul_sum] at hs
  rw [ext0, ext1, ext2] at hs
  have : ((n + 2) ^ 2 * Fr (n + 2) : ℕ) = (((7 * n ^ 2 + 21 * n + 16) * Fr (n + 1) + 8 * (n + 1) ^ 2 * Fr n : ℕ) : ℚ) := by
    push_cast
    linear_combination hs
  exact_mod_cast this

lemma Fr_pos (n : ℕ) : 0 < Fr n := by
  unfold Fr
  exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

lemma Fr6 : Fr 6 = 15184 := by decide
lemma Fr7 : Fr 7 = 104960 := by decide

/-- Two-sided ratio bounds `8 - 8/n + 5/(2n^2) ≤ F(n)/F(n-1) ≤ 8 - 8/n + 11/(4n^2)` for `n = m+1 ≥ 7`. -/
lemma bounds (m : ℕ) (hm : 6 ≤ m) :
    4 * (m + 1) ^ 2 * Fr (m + 1) ≤ (32 * m ^ 2 + 32 * m + 11) * Fr m ∧
      (16 * m ^ 2 + 16 * m + 5) * Fr m ≤ 2 * (m + 1) ^ 2 * Fr (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => rw [Fr6, Fr7]; constructor <;> norm_num
  | succ m hm ih =>
    obtain ⟨hU, hL⟩ := ih
    have hr : (m + 1 + 1) ^ 2 * Fr (m + 1 + 1) =
        (7 * m ^ 2 + 21 * m + 16) * Fr (m + 1) + 8 * (m + 1) ^ 2 * Fr m := franel_rec m
    have h6 : 6 * m ≤ m * m := Nat.mul_le_mul_right m hm
    constructor
    · have hq : 0 < 16 * m ^ 2 + 16 * m + 5 := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ hq
      have key : 64 * (m + 1) ^ 4 ≤ (16 * m ^ 2 + 16 * m + 5) * (4 * m ^ 2 + 12 * m + 11) := by
        nlinarith
      calc (16 * m ^ 2 + 16 * m + 5) * (4 * (m + 1 + 1) ^ 2 * Fr (m + 1 + 1))
          = 4 * (16 * m ^ 2 + 16 * m + 5) * ((m + 1 + 1) ^ 2 * Fr (m + 1 + 1)) := by ring
        _ = 4 * (16 * m ^ 2 + 16 * m + 5) * ((7 * m ^ 2 + 21 * m + 16) * Fr (m + 1)) +
              32 * (m + 1) ^ 2 * ((16 * m ^ 2 + 16 * m + 5) * Fr m) := by rw [hr]; ring
        _ ≤ 4 * (16 * m ^ 2 + 16 * m + 5) * ((7 * m ^ 2 + 21 * m + 16) * Fr (m + 1)) +
              32 * (m + 1) ^ 2 * (2 * (m + 1) ^ 2 * Fr (m + 1)) := by gcongr
        _ = (4 * (16 * m ^ 2 + 16 * m + 5) * (7 * m ^ 2 + 21 * m + 16) + 64 * (m + 1) ^ 4) *
              Fr (m + 1) := by ring
        _ ≤ (4 * (16 * m ^ 2 + 16 * m + 5) * (7 * m ^ 2 + 21 * m + 16) +
              (16 * m ^ 2 + 16 * m + 5) * (4 * m ^ 2 + 12 * m + 11)) * Fr (m + 1) := by gcongr
        _ = (16 * m ^ 2 + 16 * m + 5) *
              ((32 * (m + 1) ^ 2 + 32 * (m + 1) + 11) * Fr (m + 1)) := by ring
    · have hp : 0 < 32 * m ^ 2 + 32 * m + 11 := by positivity
      refine Nat.le_of_mul_le_mul_left ?_ hp
      have key : (32 * m ^ 2 + 32 * m + 11) * (2 * m ^ 2 + 6 * m + 5) ≤ 64 * (m + 1) ^ 4 := by
        nlinarith
      calc (32 * m ^ 2 + 32 * m + 11) * ((16 * (m + 1) ^ 2 + 16 * (m + 1) + 5) * Fr (m + 1))
          = (2 * (32 * m ^ 2 + 32 * m + 11) * (7 * m ^ 2 + 21 * m + 16) +
              (32 * m ^ 2 + 32 * m + 11) * (2 * m ^ 2 + 6 * m + 5)) * Fr (m + 1) := by ring
        _ ≤ (2 * (32 * m ^ 2 + 32 * m + 11) * (7 * m ^ 2 + 21 * m + 16) + 64 * (m + 1) ^ 4) *
              Fr (m + 1) := by gcongr
        _ = 2 * (32 * m ^ 2 + 32 * m + 11) * ((7 * m ^ 2 + 21 * m + 16) * Fr (m + 1)) +
              16 * (m + 1) ^ 2 * (4 * (m + 1) ^ 2 * Fr (m + 1)) := by ring
        _ ≤ 2 * (32 * m ^ 2 + 32 * m + 11) * ((7 * m ^ 2 + 21 * m + 16) * Fr (m + 1)) +
              16 * (m + 1) ^ 2 * ((32 * m ^ 2 + 32 * m + 11) * Fr m) := by gcongr
        _ = (32 * m ^ 2 + 32 * m + 11) * (2 * ((m + 1 + 1) ^ 2 * Fr (m + 1 + 1))) := by rw [hr]; ring
        _ = (32 * m ^ 2 + 32 * m + 11) * (2 * (m + 1 + 1) ^ 2 * Fr (m + 1 + 1)) := by ring

/-- Geometric prefix bound for cubes of `C(3k+1, i)`, `i ≤ j ≤ k`. -/
lemma geom3 (k : ℕ) : ∀ j ≤ k,
    (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 3 ≤
      (2 * k + 2) ^ 3 * ((3 * k + 1).choose j) ^ 3 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [zero_add, sum_range_one, Nat.choose_zero_right, one_pow, mul_one]
    have : (2 * k + 2) ^ 3 = 7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8 + k ^ 3 := by ring
    rw [this]; exact Nat.le_add_right _ _
  | succ j ih =>
    intro hj
    rw [sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have hc := Nat.choose_succ_right_eq (3 * k + 1) j
    have h2 : (2 * k + 2) * (3 * k + 1).choose j ≤ k * (3 * k + 1).choose (j + 1) := by
      have ht : 2 * k + 2 ≤ 3 * k + 1 - j := by omega
      calc (2 * k + 2) * (3 * k + 1).choose j ≤ (3 * k + 1).choose j * (3 * k + 1 - j) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ ht
        _ = (3 * k + 1).choose (j + 1) * (j + 1) := hc.symm
        _ ≤ k * (3 * k + 1).choose (j + 1) := by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : ((2 * k + 2) * (3 * k + 1).choose j) ^ 3 ≤ (k * (3 * k + 1).choose (j + 1)) ^ 3 :=
      Nat.pow_le_pow_left h2 3
    calc (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ∑ i ∈ range (j + 1), ((3 * k + 1).choose i) ^ 3 +
          (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ((3 * k + 1).choose (j + 1)) ^ 3
        ≤ (2 * k + 2) ^ 3 * ((3 * k + 1).choose j) ^ 3 +
          (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ((3 * k + 1).choose (j + 1)) ^ 3 :=
          Nat.add_le_add_right h1 _
      _ = ((2 * k + 2) * (3 * k + 1).choose j) ^ 3 +
          (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ((3 * k + 1).choose (j + 1)) ^ 3 := by ring
      _ ≤ (k * (3 * k + 1).choose (j + 1)) ^ 3 +
          (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * ((3 * k + 1).choose (j + 1)) ^ 3 :=
          Nat.add_le_add_right h3 _
      _ = (2 * k + 2) ^ 3 * ((3 * k + 1).choose (j + 1)) ^ 3 := by ring

lemma hpoly_lemma (k : ℕ) (hk : 8 ≤ k) : 2 * (k + 1) ^ 4 * (28 * k ^ 2 + 24 * k + 7) <
    (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * (2 * k + 1) ^ 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
  have e : (7 * (j + 8) ^ 3 + 24 * (j + 8) ^ 2 + 24 * (j + 8) + 8) * (2 * (j + 8) + 1) ^ 3 =
      2 * (j + 8 + 1) ^ 4 * (28 * (j + 8) ^ 2 + 24 * (j + 8) + 7) +
        (4 * j ^ 5 + 140 * j ^ 4 + 1855 * j ^ 3 + 11172 * j ^ 2 + 27360 * j + 11258) := by ring
  have hs : 0 < 4 * j ^ 5 + 140 * j ^ 4 + 1855 * j ^ 3 + 11172 * j ^ 2 + 27360 * j + 11258 := by
    positivity
  rw [e]
  linarith

lemma big (k : ℕ) (hk : 8 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 3) ≠
      (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 3) := by
  have hg := geom3 k k le_rfl
  have hc := Nat.choose_succ_right_eq (3 * k + 1) k
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at hc
  rw [sum_range_succ (fun i => ((3 * k + 1).choose i) ^ 3) (k + 1)]
  have hU := (bounds k (by omega)).1
  have hP := Fr_pos k
  have hY : 0 < ((3 * k + 1).choose (k + 1)) ^ 3 := by
    have := Nat.choose_pos (by omega : k + 1 ≤ 3 * k + 1); positivity
  have hpoly := hpoly_lemma k hk
  change (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3) * Fr (k + 1) ≠
    (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3 + ((3 * k + 1).choose (k + 1)) ^ 3) * Fr k
  generalize ∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3 = X at hg ⊢
  generalize hYdef : ((3 * k + 1).choose (k + 1)) ^ 3 = Y at hY ⊢
  generalize hDdef : (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * (2 * k + 1) ^ 3 = D at hpoly
  have h1 : D * X ≤ 8 * (k + 1) ^ 6 * Y := by
    rw [← hDdef, ← hYdef]
    calc (7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * (2 * k + 1) ^ 3 * X
        = (2 * k + 1) ^ 3 * ((7 * k ^ 3 + 24 * k ^ 2 + 24 * k + 8) * X) := by ring
      _ ≤ (2 * k + 1) ^ 3 * ((2 * k + 2) ^ 3 * ((3 * k + 1).choose k) ^ 3) :=
          Nat.mul_le_mul_left _ hg
      _ = (2 * k + 2) ^ 3 * ((3 * k + 1).choose k * (2 * k + 1)) ^ 3 := by ring
      _ = (2 * k + 2) ^ 3 * ((3 * k + 1).choose (k + 1) * (k + 1)) ^ 3 := by rw [hc]
      _ = 8 * (k + 1) ^ 6 * ((3 * k + 1).choose (k + 1)) ^ 3 := by ring
  intro heq
  have s0 : 4 * (k + 1) ^ 2 * ((X + Y) * Fr k) = X * (4 * (k + 1) ^ 2 * Fr (k + 1)) := by
    rw [← heq]; ring
  have s1 : X * (4 * (k + 1) ^ 2 * Fr (k + 1)) ≤ X * ((32 * k ^ 2 + 32 * k + 11) * Fr k) :=
    Nat.mul_le_mul_left _ hU
  have s2 : 4 * (k + 1) ^ 2 * Y * Fr k ≤ X * (28 * k ^ 2 + 24 * k + 7) * Fr k := by
    nlinarith [s0, s1]
  have s3 : 4 * (k + 1) ^ 2 * Y ≤ X * (28 * k ^ 2 + 24 * k + 7) := by
    by_contra hcon
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le hcon) hP
    omega
  have s4 : (4 * (k + 1) ^ 2 * Y) * D ≤ (4 * (k + 1) ^ 2 * Y) * (2 * (k + 1) ^ 4 * (28 * k ^ 2 + 24 * k + 7)) := by
    calc (4 * (k + 1) ^ 2 * Y) * D ≤ (X * (28 * k ^ 2 + 24 * k + 7)) * D := Nat.mul_le_mul_right _ s3
      _ = (D * X) * (28 * k ^ 2 + 24 * k + 7) := by ring
      _ ≤ (8 * (k + 1) ^ 6 * Y) * (28 * k ^ 2 + 24 * k + 7) := Nat.mul_le_mul_right _ h1
      _ = (4 * (k + 1) ^ 2 * Y) * (2 * (k + 1) ^ 4 * (28 * k ^ 2 + 24 * k + 7)) := by ring
  have := Nat.le_of_mul_le_mul_left s4 (by positivity)
  omega

lemma small (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 8) :
    (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 3) ≠
      (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 3) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  interval_cases k <;> decide

theorem h1_main : ∀ k : ℕ, 1 ≤ k →
    (∑ i ∈ Finset.range (k + 1), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i) ^ 3) ≠
      (∑ i ∈ Finset.range (k + 2), ((3 * k + 1).choose i) ^ 3) *
        (∑ i ∈ Finset.range (k + 1), (k.choose i) ^ 3) := by
  intro k hk
  rcases Nat.lt_or_ge k 8 with h | h
  · exact small k hk h
  · exact big k h

end W70Franel

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H2_R1_H3_R1.H1 := W70Franel.h1_main
