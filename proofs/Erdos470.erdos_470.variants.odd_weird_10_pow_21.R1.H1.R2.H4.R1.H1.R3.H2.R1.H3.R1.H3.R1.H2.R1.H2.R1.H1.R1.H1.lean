import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of H1 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1`.

Given the 7 `closes` hypotheses covering:
  (1) [3^2, 11] next 13 rem 8,
  (2) [3^2, 13] next 19 rem 8,
  (3) [3^2, 13, 17, 19] next 21 rem 6,
  (4) [3^2, 13, 17] next 25 rem 7,
  (5) [3^3, 13, 17, 23, 29] next 31 rem 5,
  (6) [3^3, 13, 17, 23] next 33 rem 6,
  (7) [3^3, 13, 17, 23, 31] next 39 rem 5,
we prove that every odd primitive abundant `n < 10^21` with `10` distinct prime factors,
`3 | n`, `9 | n`, `not (4782969 | n)`, `not (5 | n)`, and `not (7 | n)` is pseudoperfect.

Uncovered cases handled directly:
- `19 <= p2`, `(e1 = 2, 17 <= p2)`, `(e1 >= 3, p2 = 17, 23 <= p3)` (Case A1), and
  `(p2 = 17, p3 = 19, 31 <= p4)`: eliminated with zero search by elementary abundancy bounds.
- Case B (`e1 = 2, p2 = 13, p3 = 17, p4 = 23`): base `45747` covers `[59, 32818]`, lifted to
  all `E >= 59`; `13 | sigma(3^2)` and `2 | sigma(n)` force `26 | E`, and `26 = 23 + 3`,
  `52 = 39 + 13` are sums of divisors of `45747` (zero search).
- Case C (`3 <= e1, p2 = 13, p3 = 17, p4 = 23, p5 = 31, p6 = 37`): base `137241` covers
  `[39, 104640]`, lifted to all `E >= 39`; `E < 39` eliminated via `4 | sigma(n)`, explicit
  sums `{1,17}, {3,23}, {1,3,13,17}`, `Even e3`, and unified `decide +kernel` scan `checkSmallE_C`.
- Case A3 (`3 <= e1, p2 = 17, p3 = 19, p4 = 23`): base `200583` covers `[66, 144951]`, lifted
  to all `E >= 66`; `E < 66` eliminated via `4 | sigma(n)`, `{1,17}, {1,9,17,27}`, `Even e2`,
  and `checkSmallE_A3`.
- Case A2 (`3 <= e1, p2 = 17, p3 = 19, p4 = 29`): base `252909` covers `[63, 179028]`, lifted
  to all `E >= 63`; `E < 63` eliminated via `4 | sigma(n)`, `{1,17}, {1,9,17,27}`, `Even e2`,
  and `checkSmallE_A2`.
-/

namespace Erdos470Connective10p

open ArithmeticFunction Finset

private abbrev LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Basic powSum, sigma, ratio peeling, and pseudoperfect helpers -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by
      cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma mul_ratio_step {A B p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (h : A * p ^ e < B * powSum p e) : A * (q - 1) < B * q := by
  have r := powSum_ratio_le (e := e) hp hq2 hqp
  have hlt : A * (q - 1) * p ^ e < B * q * p ^ e := by
    calc A * (q - 1) * p ^ e = (A * p ^ e) * (q - 1) := by ring
      _ < (B * powSum p e) * (q - 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
      _ = B * (powSum p e * (q - 1)) := by ring
      _ ≤ B * (p ^ e * q) := Nat.mul_le_mul_left B r
      _ = B * q * p ^ e := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma peel_ratio {A B M S p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p)
    (h : A * (M * p ^ e) < B * (S * powSum p e)) :
    (A * (q - 1)) * M < (B * q) * S := by
  have h' : (A * M) * p ^ e < (B * S) * powSum p e := by
    have h1 : (A * M) * p ^ e = A * (M * p ^ e) := by ring
    have h2 : (B * S) * powSum p e = B * (S * powSum p e) := by ring
    omega
  have hstep := mul_ratio_step hp hq2 hqp h'
  have h1 : (A * (q - 1)) * M = A * M * (q - 1) := by ring
  have h2 : (B * q) * S = B * S * q := by ring
  omega

private lemma upper_ratio_10 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ}
    (e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hq1_2 : 2 ≤ q1) (hq1 : q1 ≤ p1) (hq2_2 : 2 ≤ q2) (hq2 : q2 ≤ p2)
    (hq3_2 : 2 ≤ q3) (hq3 : q3 ≤ p3) (hq4_2 : 2 ≤ q4) (hq4 : q4 ≤ p4)
    (hq5_2 : 2 ≤ q5) (hq5 : q5 ≤ p5) (hq6_2 : 2 ≤ q6) (hq6 : q6 ≤ p6)
    (hq7_2 : 2 ≤ q7) (hq7 : q7 ≤ p7) (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9) (hq10_2 : 2 ≤ q10) (hq10 : q10 ≤ p10) :
    powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 *
      ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) *
        (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)) ≤
    (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
      (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10) := by
  have r1 := powSum_ratio_le (e := e1) hp1 hq1_2 hq1
  have r2 := powSum_ratio_le (e := e2) hp2 hq2_2 hq2
  have r3 := powSum_ratio_le (e := e3) hp3 hq3_2 hq3
  have r4 := powSum_ratio_le (e := e4) hp4 hq4_2 hq4
  have r5 := powSum_ratio_le (e := e5) hp5 hq5_2 hq5
  have r6 := powSum_ratio_le (e := e6) hp6 hq6_2 hq6
  have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
  have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
  have r10 := powSum_ratio_le (e := e10) hp10 hq10_2 hq10
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4) r5) r6) r7) r8) r9) r10
  have hL : powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 *
      ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) *
        (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)) =
    powSum p1 e1 * (q1 - 1) * (powSum p2 e2 * (q2 - 1)) * (powSum p3 e3 * (q3 - 1)) *
      (powSum p4 e4 * (q4 - 1)) * (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) *
      (powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) *
      (powSum p10 e10 * (q10 - 1)) := by ring
  have hR : p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 *
      (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10) =
    p1 ^ e1 * q1 * (p2 ^ e2 * q2) * (p3 ^ e3 * q3) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) *
      (p6 ^ e6 * q6) * (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) * (p10 ^ e10 * q10) := by ring
  rw [hL, hR]; exact hmul

private lemma abundant_contra_10 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hq1_2 : 2 ≤ q1) (hq1 : q1 ≤ p1) (hq2_2 : 2 ≤ q2) (hq2 : q2 ≤ p2)
    (hq3_2 : 2 ≤ q3) (hq3 : q3 ≤ p3) (hq4_2 : 2 ≤ q4) (hq4 : q4 ≤ p4)
    (hq5_2 : 2 ≤ q5) (hq5 : q5 ≤ p5) (hq6_2 : 2 ≤ q6) (hq6 : q6 ≤ p6)
    (hq7_2 : 2 ≤ q7) (hq7 : q7 ≤ p7) (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9) (hq10_2 : 2 ≤ q10) (hq10 : q10 ≤ p10)
    (hab : 2 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hfail : q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10 ≤
      2 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) *
        (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1))) :
    False := by
  have hup := upper_ratio_10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
    hq1_2 hq1 hq2_2 hq2 hq3_2 hq3 hq4_2 hq4 hq5_2 hq5
    hq6_2 hq6 hq7_2 hq7 hq8_2 hq8 hq9_2 hq9 hq10_2 hq10
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S := powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  set D := (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) *
      (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)
  set Q := q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10
  have hDpos : 0 < D := by
    dsimp [D]
    repeat (apply Nat.mul_pos)
    all_goals omega
  have h1 : 2 * N * D < S * D := Nat.mul_lt_mul_of_pos_right hab hDpos
  have h2 : N * Q ≤ N * (2 * D) := Nat.mul_le_mul_left N hfail
  have h3 : N * (2 * D) = 2 * N * D := by ring
  omega

private lemma upper_5_2 {p2 p3 p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp2 : p2.Prime) (hp2_ge : 13 ≤ p2) (hp3 : p3.Prime) (hp3_ge : 17 ≤ p3)
    (hp4 : p4.Prime) (hp4_ge : 23 ≤ p4) (hp5 : p5.Prime) (hp5_ge : 29 ≤ p5)
    (hp6 : p6.Prime) (hp6_ge : 31 ≤ p6) (hp7 : p7.Prime) (hp7_ge : 37 ≤ p7)
    (hp8 : p8.Prime) (hp8_ge : 41 ≤ p8) (hp9 : p9.Prime) (hp9_ge : 43 ≤ p9)
    (hp10 : p10.Prime) (hp10_ge : 47 ≤ p10) :
    2 * (powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) <
    5 * (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hup := upper_ratio_10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    (by decide : Nat.Prime 3) hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
    (by decide : 2 ≤ 3) (le_refl 3) (by decide) hp2_ge (by decide) hp3_ge
    (by decide) hp4_ge (by decide) hp5_ge (by decide) hp6_ge (by decide) hp7_ge
    (by decide) hp8_ge (by decide) hp9_ge (by decide) hp10_ge
  set D := (3 - 1) * (13 - 1) * (17 - 1) * (23 - 1) * (29 - 1) *
      (31 - 1) * (37 - 1) * (41 - 1) * (43 - 1) * (47 - 1)
  set Q := 3 * 13 * 17 * 23 * 29 * 31 * 37 * 41 * 43 * 47
  have hNpos : 0 < 3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
    have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos
    have := hp6.pos; have := hp7.pos; have := hp8.pos; have := hp9.pos; have := hp10.pos
    positivity
  have hQD : 2 * Q < 5 * D := by decide
  have hDpos : 0 < D := by decide
  have hlt : 2 * (powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * D <
    5 * (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * D := by
    calc 2 * (powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
          powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * D
        = 2 * ((powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
          powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * D) := by ring
      _ ≤ 2 * ((3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * Q) := Nat.mul_le_mul_left 2 hup
      _ = (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * (2 * Q) := by ring
      _ < (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * (5 * D) := Nat.mul_lt_mul_of_pos_left hQD hNpos
      _ = 5 * (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * D := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {d : ℕ} (hd0 : d ≠ 0) (hd : d.Deficient) : sigma 1 d < 2 * d := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hd0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

private lemma cop_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr hne

private lemma sigma_prod_9 {p1 p2 p3 p4 p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
    powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
  have hcp : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ ea eb, (a ^ ea).Coprime (b ^ eb) :=
    fun ha hb hlt ea eb => ((Nat.coprime_primes ha hb).mpr (ne_of_lt hlt)).pow ea eb
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have c12 : (p1 ^ e1).Coprime (p2 ^ e2) := hcp hp1 hp2 h12 e1 e2
  have c3 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    (hcp hp1 hp3 (by omega) e1 e3).mul_left (hcp hp2 hp3 h23 e2 e3)
  have c4 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    ((hcp hp1 hp4 (by omega) e1 e4).mul_left (hcp hp2 hp4 (by omega) e2 e4)).mul_left
      (hcp hp3 hp4 h34 e3 e4)
  have c5 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Coprime (p5 ^ e5) :=
    (((hcp hp1 hp5 (by omega) e1 e5).mul_left (hcp hp2 hp5 (by omega) e2 e5)).mul_left
      (hcp hp3 hp5 (by omega) e3 e5)).mul_left (hcp hp4 hp5 h45 e4 e5)
  have c6 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((((hcp hp1 hp6 (by omega) e1 e6).mul_left (hcp hp2 hp6 (by omega) e2 e6)).mul_left
      (hcp hp3 hp6 (by omega) e3 e6)).mul_left (hcp hp4 hp6 (by omega) e4 e6)).mul_left
      (hcp hp5 hp6 h56 e5 e6)
  have c7 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((((hcp hp1 hp7 (by omega) e1 e7).mul_left (hcp hp2 hp7 (by omega) e2 e7)).mul_left
      (hcp hp3 hp7 (by omega) e3 e7)).mul_left (hcp hp4 hp7 (by omega) e4 e7)).mul_left
      (hcp hp5 hp7 (by omega) e5 e7)).mul_left (hcp hp6 hp7 h67 e6 e7)
  have c8 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((((hcp hp1 hp8 (by omega) e1 e8).mul_left (hcp hp2 hp8 (by omega) e2 e8)).mul_left
      (hcp hp3 hp8 (by omega) e3 e8)).mul_left (hcp hp4 hp8 (by omega) e4 e8)).mul_left
      (hcp hp5 hp8 (by omega) e5 e8)).mul_left (hcp hp6 hp8 (by omega) e6 e8)).mul_left
      (hcp hp7 hp8 h78 e7 e8)
  have c9 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
    (((((((hcp hp1 hp9 (by omega) e1 e9).mul_left (hcp hp2 hp9 (by omega) e2 e9)).mul_left
      (hcp hp3 hp9 (by omega) e3 e9)).mul_left (hcp hp4 hp9 (by omega) e4 e9)).mul_left
      (hcp hp5 hp9 (by omega) e5 e9)).mul_left (hcp hp6 hp9 (by omega) e6 e9)).mul_left
      (hcp hp7 hp9 (by omega) e7 e9)).mul_left (hcp hp8 hp9 h89 e8 e9)
  rw [hm.map_mul_of_coprime c9, hm.map_mul_of_coprime c8, hm.map_mul_of_coprime c7,
    hm.map_mul_of_coprime c6, hm.map_mul_of_coprime c5, hm.map_mul_of_coprime c4,
    hm.map_mul_of_coprime c3, hm.map_mul_of_coprime c12,
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2, sigma_one_apply_prime_pow hp3,
    sigma_one_apply_prime_pow hp4, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
    sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8, sigma_one_apply_prime_pow hp9]

private lemma odd_powSum_even {p e : ℕ} (hp : Odd p) (he : Odd e) : 2 ∣ powSum p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp only [powSum]
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have hstep : powSum p (2 * (k + 1) + 1) =
        powSum p (2 * k + 1) * (p * p) + (p + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [hstep]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

private lemma nine_dvd_powSum_17_of_odd {e : ℕ} (he : Odd e) : 9 ∣ powSum 17 e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero => exact ⟨2, by decide⟩
  | succ k ih =>
    have hstep : powSum 17 (2 * (k + 1) + 1) = powSum 17 (2 * k + 1) * 289 + 18 := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [hstep]
    rcases ih with ⟨a, ha⟩
    exact ⟨a * 289 + 2, by rw [ha]; ring⟩

private lemma four_dvd_sigma_10 {M4 S4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hM4_ge : 45747 ≤ M4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9) (he10 : 1 ≤ e10)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : 29 ≤ p5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 31 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 37 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 41 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 43 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : 47 ≤ p10)
    (hbound : M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT) :
    4 ∣ S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
  have heven_ge2 : ∀ {e : ℕ}, 1 ≤ e → ¬ Odd e → 2 ≤ e := by
    intro e he1 hno
    rw [Nat.not_odd_iff_even] at hno
    rcases hno with ⟨k, hk⟩; omega
  have h1 : ∀ {p e b : ℕ}, p.Prime → b ≤ p → 1 ≤ e → b ≤ p ^ e :=
    fun hp hbp he => le_trans hbp (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp.pos he))
  have h2 : ∀ {p e b : ℕ}, p.Prime → b ≤ p → 2 ≤ e → b * b ≤ p ^ e :=
    fun hp hbp he => le_trans (Nat.mul_le_mul hbp hbp) (le_trans (by rw [sq]) (Nat.pow_le_pow_right hp.pos he))
  have htwo_odd : ∀ {a b : ℕ}, 2 ∣ a → 2 ∣ b → 4 ∣ a * b := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by rw [hx, hy]; ring⟩
  have hmul4 : ∀ {a b c : ℕ}, 4 ∣ a → 4 ∣ b * a * c := fun {a b c} ⟨x, hx⟩ => ⟨b * x * c, by rw [hx]; ring⟩
  by_cases ho5 : Odd e5
  · by_cases ho6 : Odd e6
    · have h4 := htwo_odd (odd_powSum_even hp5_odd ho5) (odd_powSum_even hp6_odd ho6)
      have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
          S4 * (powSum p5 e5 * powSum p6 e6) * (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by ring
      rw [heq]; exact hmul4 h4
    · by_cases ho7 : Odd e7
      · have h4 := htwo_odd (odd_powSum_even hp5_odd ho5) (odd_powSum_even hp7_odd ho7)
        have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            (S4 * powSum p6 e6) * (powSum p5 e5 * powSum p7 e7) * (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by ring
        rw [heq]; exact hmul4 h4
      · by_cases ho8 : Odd e8
        · have h4 := htwo_odd (odd_powSum_even hp5_odd ho5) (odd_powSum_even hp8_odd ho8)
          have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (S4 * powSum p6 e6 * powSum p7 e7) * (powSum p5 e5 * powSum p8 e8) * (powSum p9 e9 * powSum p10 e10) := by ring
          rw [heq]; exact hmul4 h4
        · by_cases ho9 : Odd e9
          · have h4 := htwo_odd (odd_powSum_even hp5_odd ho5) (odd_powSum_even hp9_odd ho9)
            have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                (S4 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) * (powSum p5 e5 * powSum p9 e9) * powSum p10 e10 := by ring
            rw [heq]; exact hmul4 h4
          · by_cases ho10 : Odd e10
            · have h4 := htwo_odd (odd_powSum_even hp5_odd ho5) (odd_powSum_even hp10_odd ho10)
              have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                  (S4 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (powSum p5 e5 * powSum p10 e10) * 1 := by ring
              rw [heq]; exact hmul4 h4
            · exfalso
              have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hM4_ge (h1 hp5 hp5_ge he5)) (h2 hp6 hp6_ge (heven_ge2 he6 ho6)))
                (h2 hp7 hp7_ge (heven_ge2 he7 ho7))) (h2 hp8 hp8_ge (heven_ge2 he8 ho8)))
                (h2 hp9 hp9_ge (heven_ge2 he9 ho9))) (h2 hp10 hp10_ge (heven_ge2 he10 ho10))
              have hc : LIMIT ≤ 45747 * 29 * (31 * 31) * (37 * 37) * (41 * 41) * (43 * 43) * (47 * 47) := by decide
              omega
  · by_cases ho6 : Odd e6
    · by_cases ho7 : Odd e7
      · have h4 := htwo_odd (odd_powSum_even hp6_odd ho6) (odd_powSum_even hp7_odd ho7)
        have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
            (S4 * powSum p5 e5) * (powSum p6 e6 * powSum p7 e7) * (powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by ring
        rw [heq]; exact hmul4 h4
      · by_cases ho8 : Odd e8
        · have h4 := htwo_odd (odd_powSum_even hp6_odd ho6) (odd_powSum_even hp8_odd ho8)
          have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (S4 * powSum p5 e5 * powSum p7 e7) * (powSum p6 e6 * powSum p8 e8) * (powSum p9 e9 * powSum p10 e10) := by ring
          rw [heq]; exact hmul4 h4
        · by_cases ho9 : Odd e9
          · have h4 := htwo_odd (odd_powSum_even hp6_odd ho6) (odd_powSum_even hp9_odd ho9)
            have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                (S4 * powSum p5 e5 * powSum p7 e7 * powSum p8 e8) * (powSum p6 e6 * powSum p9 e9) * powSum p10 e10 := by ring
            rw [heq]; exact hmul4 h4
          · by_cases ho10 : Odd e10
            · have h4 := htwo_odd (odd_powSum_even hp6_odd ho6) (odd_powSum_even hp10_odd ho10)
              have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                  (S4 * powSum p5 e5 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) * (powSum p6 e6 * powSum p10 e10) * 1 := by ring
              rw [heq]; exact hmul4 h4
            · exfalso
              have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hM4_ge (h2 hp5 hp5_ge (heven_ge2 he5 ho5))) (h1 hp6 hp6_ge he6))
                (h2 hp7 hp7_ge (heven_ge2 he7 ho7))) (h2 hp8 hp8_ge (heven_ge2 he8 ho8)))
                (h2 hp9 hp9_ge (heven_ge2 he9 ho9))) (h2 hp10 hp10_ge (heven_ge2 he10 ho10))
              have hc : LIMIT ≤ 45747 * (29 * 29) * 31 * (37 * 37) * (41 * 41) * (43 * 43) * (47 * 47) := by decide
              omega
    · by_cases ho7 : Odd e7
      · by_cases ho8 : Odd e8
        · have h4 := htwo_odd (odd_powSum_even hp7_odd ho7) (odd_powSum_even hp8_odd ho8)
          have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
              (S4 * powSum p5 e5 * powSum p6 e6) * (powSum p7 e7 * powSum p8 e8) * (powSum p9 e9 * powSum p10 e10) := by ring
          rw [heq]; exact hmul4 h4
        · by_cases ho9 : Odd e9
          · have h4 := htwo_odd (odd_powSum_even hp7_odd ho7) (odd_powSum_even hp9_odd ho9)
            have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                (S4 * powSum p5 e5 * powSum p6 e6 * powSum p8 e8) * (powSum p7 e7 * powSum p9 e9) * powSum p10 e10 := by ring
            rw [heq]; exact hmul4 h4
          · by_cases ho10 : Odd e10
            · have h4 := htwo_odd (odd_powSum_even hp7_odd ho7) (odd_powSum_even hp10_odd ho10)
              have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                  (S4 * powSum p5 e5 * powSum p6 e6 * powSum p8 e8 * powSum p9 e9) * (powSum p7 e7 * powSum p10 e10) * 1 := by ring
              rw [heq]; exact hmul4 h4
            · exfalso
              have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hM4_ge (h2 hp5 hp5_ge (heven_ge2 he5 ho5))) (h2 hp6 hp6_ge (heven_ge2 he6 ho6)))
                (h1 hp7 hp7_ge he7)) (h2 hp8 hp8_ge (heven_ge2 he8 ho8)))
                (h2 hp9 hp9_ge (heven_ge2 he9 ho9))) (h2 hp10 hp10_ge (heven_ge2 he10 ho10))
              have hc : LIMIT ≤ 45747 * (29 * 29) * (31 * 31) * 37 * (41 * 41) * (43 * 43) * (47 * 47) := by decide
              omega
      · by_cases ho8 : Odd e8
        · by_cases ho9 : Odd e9
          · have h4 := htwo_odd (odd_powSum_even hp8_odd ho8) (odd_powSum_even hp9_odd ho9)
            have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                (S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7) * (powSum p8 e8 * powSum p9 e9) * powSum p10 e10 := by ring
            rw [heq]; exact hmul4 h4
          · by_cases ho10 : Odd e10
            · have h4 := htwo_odd (odd_powSum_even hp8_odd ho8) (odd_powSum_even hp10_odd ho10)
              have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                  (S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p9 e9) * (powSum p8 e8 * powSum p10 e10) * 1 := by ring
              rw [heq]; exact hmul4 h4
            · exfalso
              have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hM4_ge (h2 hp5 hp5_ge (heven_ge2 he5 ho5))) (h2 hp6 hp6_ge (heven_ge2 he6 ho6)))
                (h2 hp7 hp7_ge (heven_ge2 he7 ho7))) (h1 hp8 hp8_ge he8))
                (h2 hp9 hp9_ge (heven_ge2 he9 ho9))) (h2 hp10 hp10_ge (heven_ge2 he10 ho10))
              have hc : LIMIT ≤ 45747 * (29 * 29) * (31 * 31) * (37 * 37) * 41 * (43 * 43) * (47 * 47) := by decide
              omega
        · by_cases ho9 : Odd e9
          · by_cases ho10 : Odd e10
            · have h4 := htwo_odd (odd_powSum_even hp9_odd ho9) (odd_powSum_even hp10_odd ho10)
              have heq : S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 =
                  (S4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) * (powSum p9 e9 * powSum p10 e10) * 1 := by ring
              rw [heq]; exact hmul4 h4
            · exfalso
              have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hM4_ge (h2 hp5 hp5_ge (heven_ge2 he5 ho5))) (h2 hp6 hp6_ge (heven_ge2 he6 ho6)))
                (h2 hp7 hp7_ge (heven_ge2 he7 ho7))) (h2 hp8 hp8_ge (heven_ge2 he8 ho8)))
                (h1 hp9 hp9_ge he9)) (h2 hp10 hp10_ge (heven_ge2 he10 ho10))
              have hc : LIMIT ≤ 45747 * (29 * 29) * (31 * 31) * (37 * 37) * (41 * 41) * 43 * (47 * 47) := by decide
              omega
          · exfalso
            have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hM4_ge (h2 hp5 hp5_ge (heven_ge2 he5 ho5))) (h2 hp6 hp6_ge (heven_ge2 he6 ho6)))
              (h2 hp7 hp7_ge (heven_ge2 he7 ho7))) (h2 hp8 hp8_ge (heven_ge2 he8 ho8)))
              (h2 hp9 hp9_ge (heven_ge2 he9 ho9))) (h1 hp10 hp10_ge he10)
            have hc : LIMIT ≤ 45747 * (29 * 29) * (31 * 31) * (37 * 37) * (41 * 41) * (43 * 43) * 47 := by decide
            omega

/- ### Part 2: Elementary zero-search abundancy eliminations -/

private lemma elim_p2_ge19 {p2 p3 p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hp2_ge : 19 ≤ p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10)
    (hab : 2 * (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) : False := by
  have hp3_ge : 23 ≤ p3 := by by_contra h; push Not at h; interval_cases p3 <;> norm_num at hp3 <;> omega
  have hp4_ge : 29 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> norm_num at hp4 <;> omega
  have hp5_ge : 31 ≤ p5 := by by_contra h; push Not at h; interval_cases p5 <;> norm_num at hp5 <;> omega
  have hp6_ge : 37 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> norm_num at hp6 <;> omega
  have hp7_ge : 41 ≤ p7 := by by_contra h; push Not at h; interval_cases p7 <;> norm_num at hp7 <;> omega
  have hp8_ge : 43 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 47 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 53 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  exact abundant_contra_10 (q1 := 3) (q2 := 19) (q3 := 23) (q4 := 29) (q5 := 31)
    (q6 := 37) (q7 := 41) (q8 := 43) (q9 := 47) (q10 := 53)
    (by decide) hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10
    (by decide) (le_refl 3) (by decide) hp2_ge (by decide) hp3_ge (by decide) hp4_ge
    (by decide) hp5_ge (by decide) hp6_ge (by decide) hp7_ge (by decide) hp8_ge
    (by decide) hp9_ge (by decide) hp10_ge hab (by decide)

private lemma elim_e1_eq2_p2_ge17 {p2 p3 p4 p5 p6 p7 p8 p9 p10 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hp2_ge : 17 ≤ p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10)
    (hab : 2 * (3 ^ 2 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 2 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) : False := by
  have hp3_ge : 19 ≤ p3 := by by_contra h; push Not at h; interval_cases p3 <;> norm_num at hp3 <;> omega
  have hp4_ge : 23 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> norm_num at hp4 <;> omega
  have hp5_ge : 29 ≤ p5 := by by_contra h; push Not at h; interval_cases p5 <;> norm_num at hp5 <;> omega
  have hp6_ge : 31 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> norm_num at hp6 <;> omega
  have hp7_ge : 37 ≤ p7 := by by_contra h; push Not at h; interval_cases p7 <;> norm_num at hp7 <;> omega
  have hp8_ge : 41 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 43 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 47 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  have r2 := powSum_ratio_le (e := e2) hp2 (by decide : 2 ≤ 17) hp2_ge
  have r3 := powSum_ratio_le (e := e3) hp3 (by decide : 2 ≤ 19) hp3_ge
  have r4 := powSum_ratio_le (e := e4) hp4 (by decide : 2 ≤ 23) hp4_ge
  have r5 := powSum_ratio_le (e := e5) hp5 (by decide : 2 ≤ 29) hp5_ge
  have r6 := powSum_ratio_le (e := e6) hp6 (by decide : 2 ≤ 31) hp6_ge
  have r7 := powSum_ratio_le (e := e7) hp7 (by decide : 2 ≤ 37) hp7_ge
  have r8 := powSum_ratio_le (e := e8) hp8 (by decide : 2 ≤ 41) hp8_ge
  have r9 := powSum_ratio_le (e := e9) hp9 (by decide : 2 ≤ 43) hp9_ge
  have r10 := powSum_ratio_le (e := e10) hp10 (by decide : 2 ≤ 47) hp10_ge
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4) r5) r6) r7) r8) r9) r10
  set D := 16 * 18 * 22 * 28 * 30 * 36 * 40 * 42 * 46
  set Q := 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47
  have hS : powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * D ≤
    (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * Q := by
    have hL : powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * D =
      powSum p2 e2 * 16 * (powSum p3 e3 * 18) * (powSum p4 e4 * 22) * (powSum p5 e5 * 28) *
        (powSum p6 e6 * 30) * (powSum p7 e7 * 36) * (powSum p8 e8 * 40) * (powSum p9 e9 * 42) *
        (powSum p10 e10 * 46) := by dsimp [D]; ring
    have hR : (p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * Q =
      p2 ^ e2 * 17 * (p3 ^ e3 * 19) * (p4 ^ e4 * 23) * (p5 ^ e5 * 29) * (p6 ^ e6 * 31) *
        (p7 ^ e7 * 37) * (p8 ^ e8 * 41) * (p9 ^ e9 * 43) * (p10 ^ e10 * 47) := by dsimp [Q]; ring
    rw [hL, hR]; exact hmul
  have hp32 : powSum 3 2 = 13 := by decide
  rw [hp32] at hab
  set N9 := p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S9 := powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  have h1 : 18 * N9 * D < 13 * (S9 * D) := by
    have hDpos : 0 < D := by decide
    have h := Nat.mul_lt_mul_of_pos_right hab hDpos
    have hA : 2 * (3 ^ 2 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) * D = 18 * N9 * D := by dsimp [N9]; ring
    have hB : 13 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 * D =
      13 * (S9 * D) := by dsimp [S9]; ring
    rw [hA, hB] at h; exact h
  have h2 : 13 * (S9 * D) ≤ 13 * (N9 * Q) := Nat.mul_le_mul_left 13 hS
  have hfail : 13 * Q ≤ 18 * D := by decide
  have h3 : 13 * (N9 * Q) ≤ 18 * N9 * D := by
    have h3' := Nat.mul_le_mul_left N9 hfail
    have hL : 13 * (N9 * Q) = N9 * (13 * Q) := by ring
    have hR : 18 * N9 * D = N9 * (18 * D) := by ring
    rw [hL, hR]; exact h3'
  omega

private lemma elim_p2_17_p3_19_p4_ge31 {p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hp4_ge : 31 ≤ p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10)
    (hab : 2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) : False := by
  have hp5_ge : 37 ≤ p5 := by by_contra h; push Not at h; interval_cases p5 <;> norm_num at hp5 <;> omega
  have hp6_ge : 41 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> norm_num at hp6 <;> omega
  have hp7_ge : 43 ≤ p7 := by by_contra h; push Not at h; interval_cases p7 <;> norm_num at hp7 <;> omega
  have hp8_ge : 47 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 53 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 59 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  exact abundant_contra_10 (q1 := 3) (q2 := 17) (q3 := 19) (q4 := 31) (q5 := 37)
    (q6 := 41) (q7 := 43) (q8 := 47) (q9 := 53) (q10 := 59)
    (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
    (by decide) (le_refl 3) (by decide) (le_refl 17) (by decide) (le_refl 19)
    (by decide) hp4_ge (by decide) hp5_ge (by decide) hp6_ge (by decide) hp7_ge
    (by decide) hp8_ge (by decide) hp9_ge (by decide) hp10_ge hab (by decide)

private lemma extra_pow_bound {p e b : ℕ} (hp : p.Prime) (hb29 : 29 ≤ b) (hbp : b ≤ p) (he : 1 ≤ e) :
    b * 29 ^ (if 2 ≤ e then 1 else 0) ≤ p ^ e := by
  by_cases h2 : 2 ≤ e
  · simp only [h2, ↓reduceIte, pow_one]
    exact le_trans (Nat.mul_le_mul hbp (by omega : 29 ≤ p))
      (le_trans (by rw [sq]) (Nat.pow_le_pow_right hp.pos h2))
  · simp only [h2, ↓reduceIte, pow_zero, mul_one]
    exact le_trans hbp (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp.pos he))

private lemma extra_ratio_bound {p e b : ℕ} (hp : p.Prime) (hb29 : 29 ≤ b) (hbp : b ≤ p) (he : 1 ≤ e) :
    powSum p e * (b * 840 ^ (if 2 ≤ e then 1 else 0)) ≤
      p ^ e * ((b + 1) * 841 ^ (if 2 ≤ e then 1 else 0)) := by
  by_cases h2 : 2 ≤ e
  · simp only [h2, ↓reduceIte, pow_one]
    have r := powSum_ratio_le (e := e) hp (by omega : 2 ≤ b) hbp
    -- powSum p e * (b - 1) <= p^e * b, and b * 840 <= (b - 1) * (b + 1) * 841 / b, i.e., b * b * 840 <= (b - 1) * (b + 1) * 841
    have hbb : b * b * 840 ≤ (b - 1) * (b + 1) * 841 := by
      have h1 : (b - 1) * (b + 1) + 1 = b * b := by
        cases b with | zero => omega | succ b' => simp; ring
      nlinarith
    have hmul : powSum p e * (b * 840) * (b - 1) ≤ p ^ e * ((b + 1) * 841) * (b - 1) := by
      have h1 : powSum p e * (b * 840) * (b - 1) = (powSum p e * (b - 1)) * (b * 840) := by ring
      have h2' : (p ^ e * b) * (b * 840) = p ^ e * (b * b * 840) := by ring
      have h3 : p ^ e * ((b - 1) * (b + 1) * 841) = p ^ e * ((b + 1) * 841) * (b - 1) := by ring
      calc powSum p e * (b * 840) * (b - 1) = (powSum p e * (b - 1)) * (b * 840) := h1
        _ ≤ (p ^ e * b) * (b * 840) := Nat.mul_le_mul_right _ r
        _ = p ^ e * (b * b * 840) := h2'
        _ ≤ p ^ e * ((b - 1) * (b + 1) * 841) := Nat.mul_le_mul_left _ hbb
        _ = p ^ e * ((b + 1) * 841) * (b - 1) := h3
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  · have he1 : e = 1 := by omega
    subst he1
    simp only [h2, ↓reduceIte, pow_zero, mul_one, pow_one, powSum]
    nlinarith

private lemma elim_p2_17_p3_ge23 {p3 p4 p5 p6 p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9) (he10 : 1 ≤ e10)
    (hp3_ge : 23 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10)
    (hbound : 3 ^ e1 * 17 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hab : 2 * (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) : False := by
  have hp4_ge : 29 ≤ p4 := by by_contra h; push Not at h; interval_cases p4 <;> norm_num at hp4 <;> omega
  have hp5_ge : 31 ≤ p5 := by by_contra h; push Not at h; interval_cases p5 <;> norm_num at hp5 <;> omega
  have hp6_ge : 37 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> norm_num at hp6 <;> omega
  have hp7_ge : 41 ≤ p7 := by by_contra h; push Not at h; interval_cases p7 <;> norm_num at hp7 <;> omega
  have hp8_ge : 43 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 47 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 53 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  set c4 := if 2 ≤ e4 then 1 else 0
  set c5 := if 2 ≤ e5 then 1 else 0
  set c6 := if 2 ≤ e6 then 1 else 0
  set c7 := if 2 ≤ e7 then 1 else 0
  set c8 := if 2 ≤ e8 then 1 else 0
  set c9 := if 2 ≤ e9 then 1 else 0
  set c10 := if 2 ≤ e10 then 1 else 0
  set k := c4 + c5 + c6 + c7 + c8 + c9 + c10
  set P7 := p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  set S7 := powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 *
      powSum p8 e8 * powSum p9 e9 * powSum p10 e10
  set B7 := 29 * 31 * 37 * 41 * 43 * 47 * 53
  set U7 := 30 * 32 * 38 * 42 * 44 * 48 * 54
  have hP7_ge : B7 * 29 ^ k ≤ P7 := by
    have m4 := extra_pow_bound hp4 (by decide) hp4_ge he4
    have m5 := extra_pow_bound hp5 (by decide) hp5_ge he5
    have m6 := extra_pow_bound hp6 (by decide) hp6_ge he6
    have m7 := extra_pow_bound hp7 (by decide) hp7_ge he7
    have m8 := extra_pow_bound hp8 (by decide) hp8_ge he8
    have m9 := extra_pow_bound hp9 (by decide) hp9_ge he9
    have m10 := extra_pow_bound hp10 (by decide) hp10_ge he10
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul m4 m5) m6) m7) m8) m9) m10
    have hL : B7 * 29 ^ k =
        29 * 29 ^ c4 * (31 * 29 ^ c5) * (37 * 29 ^ c6) * (41 * 29 ^ c7) *
          (43 * 29 ^ c8) * (47 * 29 ^ c9) * (53 * 29 ^ c10) := by
      dsimp [B7, k]; simp only [pow_add]; ring
    rw [hL]; exact hm
  have hS7_le : S7 * (B7 * 840 ^ k) ≤ P7 * (U7 * 841 ^ k) := by
    have r4 := extra_ratio_bound hp4 (by decide) hp4_ge he4
    have r5 := extra_ratio_bound hp5 (by decide) hp5_ge he5
    have r6 := extra_ratio_bound hp6 (by decide) hp6_ge he6
    have r7 := extra_ratio_bound hp7 (by decide) hp7_ge he7
    have r8 := extra_ratio_bound hp8 (by decide) hp8_ge he8
    have r9 := extra_ratio_bound hp9 (by decide) hp9_ge he9
    have r10 := extra_ratio_bound hp10 (by decide) hp10_ge he10
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul r4 r5) r6) r7) r8) r9) r10
    have hL : S7 * (B7 * 840 ^ k) =
        powSum p4 e4 * (29 * 840 ^ c4) * (powSum p5 e5 * (31 * 840 ^ c5)) *
          (powSum p6 e6 * (37 * 840 ^ c6)) * (powSum p7 e7 * (41 * 840 ^ c7)) *
          (powSum p8 e8 * (43 * 840 ^ c8)) * (powSum p9 e9 * (47 * 840 ^ c9)) *
          (powSum p10 e10 * (53 * 840 ^ c10)) := by
      dsimp [S7, B7, k]; simp only [pow_add]; ring
    have hR : P7 * (U7 * 841 ^ k) =
        p4 ^ e4 * ((29 + 1) * 841 ^ c4) * (p5 ^ e5 * ((31 + 1) * 841 ^ c5)) *
          (p6 ^ e6 * ((37 + 1) * 841 ^ c6)) * (p7 ^ e7 * ((41 + 1) * 841 ^ c7)) *
          (p8 ^ e8 * ((43 + 1) * 841 ^ c8)) * (p9 ^ e9 * ((47 + 1) * 841 ^ c9)) *
          (p10 ^ e10 * ((53 + 1) * 841 ^ c10)) := by
      dsimp [P7, U7, k]; simp only [pow_add]; ring
    rw [hL, hR]; exact hm
  have h3_ge : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
  have r1 := powSum_ratio_le (e := e1) (by decide : Nat.Prime 3) (by decide : 2 ≤ 3) (le_refl 3)
  have h17_1 : 17 ≤ 17 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he2)
  have hp3_1 : 23 ≤ p3 ^ e3 := le_trans hp3_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp3.pos he3))
  have hbound' : 3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7 < LIMIT := by
    have : 3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7 =
        3 ^ e1 * 17 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by dsimp [P7]; ring
    omega
  have hab' : 2 * (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) < powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * S7 := by
    have hL : 3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7 =
        3 ^ e1 * 17 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by dsimp [P7]; ring
    have hR : powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * S7 =
        powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
          powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by dsimp [S7]; ring
    omega
  have hkill : ∀ {d2 q2 d3 q3 kmax : ℕ}, 0 < d2 → 0 < d3 → k ≤ kmax →
      powSum 17 e2 * d2 ≤ 17 ^ e2 * q2 →
      powSum p3 e3 * d3 ≤ p3 ^ e3 * q3 →
      3 * q2 * q3 * U7 * 841 ^ kmax ≤ 2 * (2 * d2 * d3 * B7 * 840 ^ kmax) → False := by
    intro d2 q2 d3 q3 kmax hd2 hd3 hk r2 r3 hnum
    have hmono : 841 ^ k * 840 ^ kmax ≤ 841 ^ kmax * 840 ^ k := by
      have hgen : ∀ a b : ℕ, a ≤ b → 841 ^ a * 840 ^ b ≤ 841 ^ b * 840 ^ a := by
        intro a b hab_le
        have hsub : b = a + (b - a) := by omega
        rw [hsub, pow_add, pow_add]
        have hpow : 840 ^ (b - a) ≤ 841 ^ (b - a) := Nat.pow_le_pow_left (by decide) _
        calc 841 ^ a * (840 ^ a * 840 ^ (b - a))
            = (841 ^ a * 840 ^ a) * 840 ^ (b - a) := by ring
          _ ≤ (841 ^ a * 840 ^ a) * 841 ^ (b - a) := Nat.mul_le_mul_left _ hpow
          _ = 841 ^ a * 841 ^ (b - a) * 840 ^ a := by ring
      exact hgen k kmax hk
    have hnum_k : 3 * q2 * q3 * U7 * 841 ^ k ≤ 2 * (2 * d2 * d3 * B7 * 840 ^ k) := by
      have hpos : 0 < 840 ^ kmax := pow_pos (by decide) kmax
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc 3 * q2 * q3 * U7 * 841 ^ k * 840 ^ kmax
          = 3 * q2 * q3 * U7 * (841 ^ k * 840 ^ kmax) := by ring
        _ ≤ 3 * q2 * q3 * U7 * (841 ^ kmax * 840 ^ k) := Nat.mul_le_mul_left _ hmono
        _ = (3 * q2 * q3 * U7 * 841 ^ kmax) * 840 ^ k := by ring
        _ ≤ (2 * (2 * d2 * d3 * B7 * 840 ^ kmax)) * 840 ^ k := Nat.mul_le_mul_right _ hnum
        _ = 2 * (2 * d2 * d3 * B7 * 840 ^ k) * 840 ^ kmax := by ring
    set D := 2 * d2 * d3 * B7 * 840 ^ k
    set Q := 3 * q2 * q3 * U7 * 841 ^ k
    have hDpos : 0 < D := by dsimp [D, B7]; positivity
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) hS7_le
    have hL : (powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * S7) * D =
        powSum 3 e1 * (3 - 1) * (powSum 17 e2 * d2) * (powSum p3 e3 * d3) * (S7 * (B7 * 840 ^ k)) := by
      dsimp [D]; ring
    have hR : (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) * Q =
        3 ^ e1 * 3 * (17 ^ e2 * q2) * (p3 ^ e3 * q3) * (P7 * (U7 * 841 ^ k)) := by
      dsimp [Q]; ring
    have hSD : (powSum 3 e1 * powSum 17 e2 * powSum p3 e3 * S7) * D ≤
        (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) * Q := by rw [hL, hR]; exact hmul
    have h1 := Nat.mul_lt_mul_of_pos_right hab' hDpos
    have h2 := Nat.mul_le_mul_left (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) hnum_k
    have h3 : (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) * (2 * D) =
        2 * (3 ^ e1 * 17 ^ e2 * p3 ^ e3 * P7) * D := by ring
    omega
  by_cases he2_2 : 2 ≤ e2
  · have h17_2 : 289 ≤ 17 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he2_2)
    have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 17) (by decide : 2 ≤ 17) (le_refl 17)
    by_cases he3_2 : 2 ≤ e3
    · have hp3_2 : 529 ≤ p3 ^ e3 :=
        le_trans (Nat.mul_le_mul hp3_ge hp3_ge) (le_trans (by rw [sq]) (Nat.pow_le_pow_right hp3.pos he3_2))
      have hk2 : k ≤ 2 := by
        by_contra hgt; push Not at hgt
        have hpow : 29 ^ 3 ≤ 29 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h17_2) hp3_2)
          (le_trans (Nat.mul_le_mul_left B7 hpow) hP7_ge)
        have hc : LIMIT ≤ 27 * 289 * 529 * (B7 * 29 ^ 3) := by decide
        omega
      have r3 := powSum_ratio_le (e := e3) hp3 (by decide : 2 ≤ 23) hp3_ge
      exact hkill (d2 := 16) (q2 := 17) (d3 := 22) (q3 := 23) (kmax := 2)
        (by decide) (by decide) hk2 r2 r3 (by decide)
    · have he3_eq : e3 = 1 := by omega
      have hk3 : k ≤ 3 := by
        by_contra hgt; push Not at hgt
        have hpow : 29 ^ 4 ≤ 29 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h17_2) hp3_1)
          (le_trans (Nat.mul_le_mul_left B7 hpow) hP7_ge)
        have hc : LIMIT ≤ 27 * 289 * 23 * (B7 * 29 ^ 4) := by decide
        omega
      have r3 : powSum p3 e3 * 23 ≤ p3 ^ e3 * 24 := by
        rw [he3_eq, pow_one, powSum, powSum]; omega
      exact hkill (d2 := 16) (q2 := 17) (d3 := 23) (q3 := 24) (kmax := 3)
        (by decide) (by decide) hk3 r2 r3 (by decide)
  · have he2_eq : e2 = 1 := by omega
    have hk4 : k ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hpow : 29 ^ 5 ≤ 29 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h17_1) hp3_1)
        (le_trans (Nat.mul_le_mul_left B7 hpow) hP7_ge)
      have hc : LIMIT ≤ 27 * 17 * 23 * (B7 * 29 ^ 5) := by decide
      omega
    have r2 : powSum 17 e2 * 17 ≤ 17 ^ e2 * 18 := by rw [he2_eq]; decide
    have r3 := powSum_ratio_le (e := e3) hp3 (by decide : 2 ≤ 23) hp3_ge
    exact hkill (d2 := 17) (q2 := 18) (d3 := 22) (q3 := 23) (kmax := 4)
      (by decide) (by decide) hk4 r2 r3 (by decide)

/- ### Part 3: Generic bitmask coverage, ResCovers, and prime-power lifting -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def checkBaseBits (ds : List ℕ) (L U : ℕ) : Bool :=
  let b := ssBits ds
  let W := U - L + 1
  let mask := (1 <<< W) - 1
  ((b >>> L) &&& mask) == mask

private lemma covers_of_checkBaseBits {M L U : ℕ} {ds : List ℕ}
    (hM0 : M ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ M)
    (hok : checkBaseBits ds L U = true) : Covers M L U := by
  set W := U - L + 1
  have hmask : ((ssBits ds >>> L) &&& ((1 <<< W) - 1)) = (1 <<< W) - 1 := by
    unfold checkBaseBits at hok
    exact beq_iff_eq.mp hok
  intro t hlo hhi
  have hlt : t - L < W := by dsimp [W]; omega
  have h1 : ((1 <<< W) - 1).testBit (t - L) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have h2 : (((ssBits ds >>> L) &&& ((1 <<< W) - 1)).testBit (t - L)) = true := by
    rw [hmask]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h2
  have ht : (ssBits ds).testBit t = true := by
    have heq : L + (t - L) = t := by omega
    rw [heq] at h2
    exact h2.1
  rcases ssBits_sound ds hnd t ht with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R / p + 1)).any fun k =>
      decide (r + k * p ≤ R) && b.testBit (r + k * p)

private lemma resCovers_of_checkResBits {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hok : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hok r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases ssBits_sound ds hnd (r + k * p) hk.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨r + k * p, hk.1, ?_, T, ?_, hTsum⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

private lemma covers_M4_gen {k1 q2 q3 q4 L U R1 R2 R3 R4 e1 e2 e3 e4 : ℕ}
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (hc12 : Nat.Coprime 3 q2) (hc13 : Nat.Coprime 3 q3) (hc14 : Nat.Coprime 3 q4)
    (hc23 : Nat.Coprime q2 q3) (hc24 : Nat.Coprime q2 q4) (hc34 : Nat.Coprime q3 q4)
    (he1 : k1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hbase : Covers (3 ^ k1 * q2 * q3 * q4) L U)
    (hrc1 : ResCovers (q2 * q3 * q4) 3 R1)
    (hrc2 : ResCovers (3 ^ k1 * q3 * q4) q2 R2)
    (hrc3 : ResCovers (3 ^ k1 * q2 * q4) q3 R3)
    (hrc4 : ResCovers (3 ^ k1 * q2 * q3) q4 R4)
    (hLU1 : 3 * L + R1 ≤ U) (hLU2 : q2 * L + R2 ≤ U)
    (hLU3 : q3 * L + R3 ≤ U) (hLU4 : q4 * L + R4 ≤ U)
    (hratio : 3 ^ k1 * q2 * q3 * q4 ≤ 2 * U) :
    let M4 := 3 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
    ∃ SA4, Covers M4 L SA4 ∧ U ≤ SA4 ∧ M4 ≤ 2 * SA4 := by
  have hp3 : Nat.Prime 3 := by decide
  have hq2_pos := hq2.pos; have hq3_pos := hq3.pos; have hq4_pos := hq4.pos
  have hd3 : 3 ^ k1 ∣ 3 ^ e1 := ⟨3 ^ (e1 - k1), by
    calc 3 ^ e1 = 3 ^ (k1 + (e1 - k1)) := by congr 1; omega
      _ = 3 ^ k1 * 3 ^ (e1 - k1) := by rw [pow_add]⟩
  set a0 := q2 * q3 * q4
  have hcov0 : Covers (a0 * 3 ^ k1) L U := by
    have : a0 * 3 ^ k1 = 3 ^ k1 * q2 * q3 * q4 := by dsimp [a0]; ring
    rw [this]; exact hbase
  have hcov1 : Covers (a0 * 3 ^ e1) L (3 ^ (e1 - k1) * U) := by
    have hcop0 : a0.Coprime 3 := (hc12.symm.mul_left hc13.symm).mul_left hc14.symm
    have h := mul_lift_iter (u := a0) (p := 3) (k := k1) (L := L) (U := U) (R := R1)
      (by dsimp [a0]; positivity) hp3 hcop0 hrc1 hLU1 hcov0 (e1 - k1)
    have : k1 + (e1 - k1) = e1 := by omega
    rwa [this] at h
  set SA1 := 3 ^ (e1 - k1) * U
  have hSA1_ge : U ≤ SA1 := Nat.le_mul_of_pos_left U (pow_pos (by decide) _)
  set a1 := 3 ^ e1 * q3 * q4
  have ha1_ne : a1 ≠ 0 := by dsimp [a1]; positivity
  have hcop1 : a1.Coprime q2 := ((hc12.pow_left e1).mul_left hc23.symm).mul_left hc24.symm
  have hrc1' : ResCovers a1 q2 R2 :=
    resCovers_mono_dvd ha1_ne (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd3 q3) q4) hrc2
  have hcov1' : Covers (a1 * q2 ^ 1) L SA1 := by
    have : a1 * q2 ^ 1 = a0 * 3 ^ e1 := by dsimp [a1, a0]; ring
    rw [this]; exact hcov1
  have hcov2 : Covers (a1 * q2 ^ e2) L (q2 ^ (e2 - 1) * SA1) := by
    have h := mul_lift_iter (u := a1) (p := q2) (k := 1) (L := L) (U := SA1) (R := R2)
      ha1_ne hq2 hcop1 hrc1' (by omega) hcov1' (e2 - 1)
    have : 1 + (e2 - 1) = e2 := by omega
    rwa [this] at h
  set SA2 := q2 ^ (e2 - 1) * SA1
  have hSA2_ge : U ≤ SA2 := le_trans hSA1_ge (Nat.le_mul_of_pos_left SA1 (pow_pos hq2_pos _))
  set a2 := 3 ^ e1 * q2 ^ e2 * q4
  have ha2_ne : a2 ≠ 0 := by dsimp [a2]; positivity
  have hcop2 : a2.Coprime q3 := ((hc13.pow_left e1).mul_left (hc23.pow_left e2)).mul_left hc34.symm
  have hrc2' : ResCovers a2 q3 R3 :=
    resCovers_mono_dvd ha2_ne
      (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hd3 (dvd_pow_self q2 (by omega))) q4) hrc3
  have hcov2' : Covers (a2 * q3 ^ 1) L SA2 := by
    have : a2 * q3 ^ 1 = a1 * q2 ^ e2 := by dsimp [a2, a1]; ring
    rw [this]; exact hcov2
  have hcov3 : Covers (a2 * q3 ^ e3) L (q3 ^ (e3 - 1) * SA2) := by
    have h := mul_lift_iter (u := a2) (p := q3) (k := 1) (L := L) (U := SA2) (R := R3)
      ha2_ne hq3 hcop2 hrc2' (by omega) hcov2' (e3 - 1)
    have : 1 + (e3 - 1) = e3 := by omega
    rwa [this] at h
  set SA3 := q3 ^ (e3 - 1) * SA2
  have hSA3_ge : U ≤ SA3 := le_trans hSA2_ge (Nat.le_mul_of_pos_left SA2 (pow_pos hq3_pos _))
  set a3 := 3 ^ e1 * q2 ^ e2 * q3 ^ e3
  have ha3_ne : a3 ≠ 0 := by dsimp [a3]; positivity
  have hcop3 : a3.Coprime q4 :=
    ((hc14.pow_left e1).mul_left (hc24.pow_left e2)).mul_left (hc34.pow_left e3)
  have hrc3' : ResCovers a3 q4 R4 :=
    resCovers_mono_dvd ha3_ne
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul hd3 (dvd_pow_self q2 (by omega))) (dvd_pow_self q3 (by omega))) hrc4
  have hcov3' : Covers (a3 * q4 ^ 1) L SA3 := by
    have : a3 * q4 ^ 1 = a2 * q3 ^ e3 := by dsimp [a3, a2]; ring
    rw [this]; exact hcov3
  have hcov4 : Covers (3 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) L (q4 ^ (e4 - 1) * SA3) := by
    have h := mul_lift_iter (u := a3) (p := q4) (k := 1) (L := L) (U := SA3) (R := R4)
      ha3_ne hq4 hcop3 hrc3' (by omega) hcov3' (e4 - 1)
    have : 1 + (e4 - 1) = e4 := by omega
    rwa [this] at h
  set M4 := 3 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4
  set SA4 := q4 ^ (e4 - 1) * SA3
  have hSA4_ge : U ≤ SA4 := le_trans hSA3_ge (Nat.le_mul_of_pos_left SA3 (pow_pos hq4_pos _))
  have hM4_ratio : M4 ≤ 2 * SA4 := by
    have h1 : 3 ^ e1 = 3 ^ k1 * 3 ^ (e1 - k1) := by
      calc 3 ^ e1 = 3 ^ (k1 + (e1 - k1)) := by congr 1; omega
        _ = 3 ^ k1 * 3 ^ (e1 - k1) := by rw [pow_add]
    have h2 : q2 ^ e2 = q2 * q2 ^ (e2 - 1) := by
      calc q2 ^ e2 = q2 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = q2 * q2 ^ (e2 - 1) := by rw [pow_add, pow_one]
    have h3 : q3 ^ e3 = q3 * q3 ^ (e3 - 1) := by
      calc q3 ^ e3 = q3 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = q3 * q3 ^ (e3 - 1) := by rw [pow_add, pow_one]
    have h4 : q4 ^ e4 = q4 * q4 ^ (e4 - 1) := by
      calc q4 ^ e4 = q4 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = q4 * q4 ^ (e4 - 1) := by rw [pow_add, pow_one]
    set F := 3 ^ (e1 - k1) * q2 ^ (e2 - 1) * q3 ^ (e3 - 1) * q4 ^ (e4 - 1)
    have hMeq : M4 = (3 ^ k1 * q2 * q3 * q4) * F := by dsimp [M4, F]; rw [h1, h2, h3, h4]; ring
    have hSeq : SA4 = U * F := by dsimp [SA4, SA3, SA2, SA1, F]; ring
    rw [hMeq, hSeq]
    have := Nat.mul_le_mul_right F hratio
    linarith
  exact ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩

private lemma lift_tail_6 {M4 SA4 L M0 U4 b5 b6 b7 b8 b9 p5max p6max p7max p8max p9max p10max
    p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hL1 : 1 ≤ L) (hM0_pos : 0 < M0) (hM4_ge : M0 ≤ M4)
    (hcov4 : Covers M4 L SA4) (hSA4_ge : U4 ≤ SA4) (hM4_ratio : M4 ≤ 2 * SA4)
    (hcop : ∀ q, q.Prime → b5 ≤ q → M4.Coprime q)
    (hp5 : p5.Prime) (hp5_ge : b5 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (h56 : p5 < p6) (hp6_ge : b6 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (h67 : p6 < p7) (hp7_ge : b7 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (h78 : p7 < p8) (hp8_ge : b8 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (h89 : p8 < p9) (hp9_ge : b9 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (h910 : p9 < p10) (he10 : 1 ≤ e10)
    (hbound : M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hc5 : LIMIT ≤ M0 * (p5max + 1) ^ 6)
    (hc6 : LIMIT ≤ M0 * b5 * (p6max + 1) ^ 5)
    (hc7 : LIMIT ≤ M0 * b5 * b6 * (p7max + 1) ^ 4)
    (hc8 : LIMIT ≤ M0 * b5 * b6 * b7 * (p8max + 1) ^ 3)
    (hc9 : LIMIT ≤ M0 * b5 * b6 * b7 * b8 * (p9max + 1) ^ 2)
    (hc10 : LIMIT ≤ M0 * b5 * b6 * b7 * b8 * b9 * (p10max + 1))
    (hl5 : L * (p5max + 1) ≤ U4 + 1)
    (hl6 : L * (p6max + 1) ≤ U4 * (b5 + 1) + 1)
    (hl7 : L * (p7max + 1) ≤ U4 * (b5 + 1) * (b6 + 1) + 1)
    (hl8 : L * (p8max + 1) ≤ U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) + 1)
    (hl9 : L * (p9max + 1) ≤ U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) + 1)
    (hl10 : L * (p10max + 1) ≤ U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) * (b9 + 1) + 1)
    (hLU4 : L ≤ U4) :
    let n := M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
    ∃ SA10, Covers n L SA10 ∧ n ≤ 2 * SA10 := by
  set M5 := M4 * p5 ^ e5
  set M6 := M5 * p6 ^ e6
  set M7 := M6 * p7 ^ e7
  set M8 := M7 * p8 ^ e8
  set M9 := M8 * p9 ^ e9
  have hpe5 : p5 ≤ p5 ^ e5 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hM5_ge : M0 * b5 ≤ M5 := Nat.mul_le_mul hM4_ge (le_trans hp5_ge hpe5)
  have hM6_ge : M0 * b5 * b6 ≤ M6 := Nat.mul_le_mul hM5_ge (le_trans hp6_ge hpe6)
  have hM7_ge : M0 * b5 * b6 * b7 ≤ M7 := Nat.mul_le_mul hM6_ge (le_trans hp7_ge hpe7)
  have hM8_ge : M0 * b5 * b6 * b7 * b8 ≤ M8 := Nat.mul_le_mul hM7_ge (le_trans hp8_ge hpe8)
  have hM9_ge : M0 * b5 * b6 * b7 * b8 * b9 ≤ M9 := Nat.mul_le_mul hM8_ge (le_trans hp9_ge hpe9)
  have hp5_le : p5 ≤ p5max := by
    by_contra hgt; push Not at hgt
    have hgt' : p5max + 1 ≤ p5 := hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM4_ge (le_trans hgt' hpe5)) (le_trans (by omega : p5max + 1 ≤ p6) hpe6))
      (le_trans (by omega : p5max + 1 ≤ p7) hpe7)) (le_trans (by omega : p5max + 1 ≤ p8) hpe8))
      (le_trans (by omega : p5max + 1 ≤ p9) hpe9)) (le_trans (by omega : p5max + 1 ≤ p10) hpe10)
    have hpow : M0 * (p5max + 1) ^ 6 =
        M0 * (p5max + 1) * (p5max + 1) * (p5max + 1) * (p5max + 1) * (p5max + 1) * (p5max + 1) := by ring
    exact not_lt_of_ge (le_trans (hpow ▸ hc5) hm) hbound
  have hp6_le : p6 ≤ p6max := by
    by_contra hgt; push Not at hgt
    have hgt' : p6max + 1 ≤ p6 := hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM5_ge (le_trans hgt' hpe6)) (le_trans (by omega : p6max + 1 ≤ p7) hpe7))
      (le_trans (by omega : p6max + 1 ≤ p8) hpe8)) (le_trans (by omega : p6max + 1 ≤ p9) hpe9))
      (le_trans (by omega : p6max + 1 ≤ p10) hpe10)
    have hpow : M0 * b5 * (p6max + 1) ^ 5 =
        M0 * b5 * (p6max + 1) * (p6max + 1) * (p6max + 1) * (p6max + 1) * (p6max + 1) := by ring
    exact not_lt_of_ge (le_trans (hpow ▸ hc6) hm) hbound
  have hp7_le : p7 ≤ p7max := by
    by_contra hgt; push Not at hgt
    have hgt' : p7max + 1 ≤ p7 := hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM6_ge (le_trans hgt' hpe7)) (le_trans (by omega : p7max + 1 ≤ p8) hpe8))
      (le_trans (by omega : p7max + 1 ≤ p9) hpe9)) (le_trans (by omega : p7max + 1 ≤ p10) hpe10)
    have hpow : M0 * b5 * b6 * (p7max + 1) ^ 4 =
        M0 * b5 * b6 * (p7max + 1) * (p7max + 1) * (p7max + 1) * (p7max + 1) := by ring
    exact not_lt_of_ge (le_trans (hpow ▸ hc7) hm) hbound
  have hp8_le : p8 ≤ p8max := by
    by_contra hgt; push Not at hgt
    have hgt' : p8max + 1 ≤ p8 := hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hM7_ge (le_trans hgt' hpe8)) (le_trans (by omega : p8max + 1 ≤ p9) hpe9))
      (le_trans (by omega : p8max + 1 ≤ p10) hpe10)
    have hpow : M0 * b5 * b6 * b7 * (p8max + 1) ^ 3 =
        M0 * b5 * b6 * b7 * (p8max + 1) * (p8max + 1) * (p8max + 1) := by ring
    exact not_lt_of_ge (le_trans (hpow ▸ hc8) hm) hbound
  have hp9_le : p9 ≤ p9max := by
    by_contra hgt; push Not at hgt
    have hgt' : p9max + 1 ≤ p9 := hgt
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hM8_ge (le_trans hgt' hpe9))
      (le_trans (by omega : p9max + 1 ≤ p10) hpe10)
    have hpow : M0 * b5 * b6 * b7 * b8 * (p9max + 1) ^ 2 =
        M0 * b5 * b6 * b7 * b8 * (p9max + 1) * (p9max + 1) := by ring
    exact not_lt_of_ge (le_trans (hpow ▸ hc9) hm) hbound
  have hp10_le : p10 ≤ p10max := by
    by_contra hgt; push Not at hgt
    have hgt' : p10max + 1 ≤ p10 := hgt
    have hm := Nat.mul_le_mul hM9_ge (le_trans hgt' hpe10)
    exact not_lt_of_ge (le_trans hc10 hm) hbound
  have hps_ge : ∀ {p e b : ℕ}, b ≤ p → 1 ≤ e → b + 1 ≤ powSum p e := by
    intro p e b hbp he
    cases e with
    | zero => omega
    | succ k =>
      have h1 : 1 ≤ powSum p k := powSum_pos p k
      have h2 : p ≤ powSum p k * p := by simpa using Nat.mul_le_mul_right p h1
      rw [powSum]; omega
  have hM4_ne : M4 ≠ 0 := by omega
  have hcov5 := lift_prime_pow hM4_ne hp5 (hcop p5 hp5 hp5_ge) hL1 (by omega)
    (le_trans (Nat.mul_le_mul_left L (by omega : p5 + 1 ≤ p5max + 1)) (by omega)) hcov4 e5
  set SA5 := SA4 * powSum p5 e5
  have hSA5_ge : U4 * (b5 + 1) ≤ SA5 := Nat.mul_le_mul hSA4_ge (hps_ge hp5_ge he5)
  have hM5_ratio : M5 ≤ 2 * SA5 := by
    calc M5 = M4 * p5 ^ e5 := rfl
      _ ≤ (2 * SA4) * powSum p5 e5 := Nat.mul_le_mul hM4_ratio (pow_le_powSum p5 e5)
      _ = 2 * SA5 := by dsimp [SA5]; ring
  have hM5_ne : M5 ≠ 0 := Nat.mul_ne_zero hM4_ne (pow_ne_zero _ hp5.ne_zero)
  have hL_SA5 : L ≤ SA5 := le_trans (le_trans hLU4 hSA4_ge) (Nat.le_mul_of_pos_right SA4 (powSum_pos p5 e5))
  have hcop56 : M5.Coprime p6 := (hcop p6 hp6 (by omega)).mul_left ((cop_p hp5 hp6 (by omega)).pow_left e5)
  have hcov6 := lift_prime_pow hM5_ne hp6 hcop56 hL1 hL_SA5
    (le_trans (Nat.mul_le_mul_left L (by omega : p6 + 1 ≤ p6max + 1)) (by omega)) hcov5 e6
  set SA6 := SA5 * powSum p6 e6
  have hSA6_ge : U4 * (b5 + 1) * (b6 + 1) ≤ SA6 := Nat.mul_le_mul hSA5_ge (hps_ge hp6_ge he6)
  have hM6_ratio : M6 ≤ 2 * SA6 := by
    calc M6 = M5 * p6 ^ e6 := rfl
      _ ≤ (2 * SA5) * powSum p6 e6 := Nat.mul_le_mul hM5_ratio (pow_le_powSum p6 e6)
      _ = 2 * SA6 := by dsimp [SA6]; ring
  have hM6_ne : M6 ≠ 0 := Nat.mul_ne_zero hM5_ne (pow_ne_zero _ hp6.ne_zero)
  have hL_SA6 : L ≤ SA6 := le_trans hL_SA5 (Nat.le_mul_of_pos_right SA5 (powSum_pos p6 e6))
  have hcop67 : M6.Coprime p7 :=
    ((hcop p7 hp7 (by omega)).mul_left ((cop_p hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp7 (by omega)).pow_left e6)
  have hcov7 := lift_prime_pow hM6_ne hp7 hcop67 hL1 hL_SA6
    (le_trans (Nat.mul_le_mul_left L (by omega : p7 + 1 ≤ p7max + 1)) (by omega)) hcov6 e7
  set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) ≤ SA7 := Nat.mul_le_mul hSA6_ge (hps_ge hp7_ge he7)
  have hM7_ratio : M7 ≤ 2 * SA7 := by
    calc M7 = M6 * p7 ^ e7 := rfl
      _ ≤ (2 * SA6) * powSum p7 e7 := Nat.mul_le_mul hM6_ratio (pow_le_powSum p7 e7)
      _ = 2 * SA7 := by dsimp [SA7]; ring
  have hM7_ne : M7 ≠ 0 := Nat.mul_ne_zero hM6_ne (pow_ne_zero _ hp7.ne_zero)
  have hL_SA7 : L ≤ SA7 := le_trans hL_SA6 (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
  have hcop78 : M7.Coprime p8 :=
    (((hcop p8 hp8 (by omega)).mul_left ((cop_p hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp8 (by omega)).pow_left e7)
  have hcov8 := lift_prime_pow hM7_ne hp8 hcop78 hL1 hL_SA7
    (le_trans (Nat.mul_le_mul_left L (by omega : p8 + 1 ≤ p8max + 1)) (by omega)) hcov7 e8
  set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) ≤ SA8 :=
    Nat.mul_le_mul hSA7_ge (hps_ge hp8_ge he8)
  have hM8_ratio : M8 ≤ 2 * SA8 := by
    calc M8 = M7 * p8 ^ e8 := rfl
      _ ≤ (2 * SA7) * powSum p8 e8 := Nat.mul_le_mul hM7_ratio (pow_le_powSum p8 e8)
      _ = 2 * SA8 := by dsimp [SA8]; ring
  have hM8_ne : M8 ≠ 0 := Nat.mul_ne_zero hM7_ne (pow_ne_zero _ hp8.ne_zero)
  have hL_SA8 : L ≤ SA8 := le_trans hL_SA7 (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
  have hcop89 : M8.Coprime p9 :=
    ((((hcop p9 hp9 (by omega)).mul_left ((cop_p hp5 hp9 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp9 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp9 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp9 (by omega)).pow_left e8)
  have hcov9 := lift_prime_pow hM8_ne hp9 hcop89 hL1 hL_SA8
    (le_trans (Nat.mul_le_mul_left L (by omega : p9 + 1 ≤ p9max + 1)) (by omega)) hcov8 e9
  set SA9 := SA8 * powSum p9 e9
  have hSA9_ge : U4 * (b5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) * (b9 + 1) ≤ SA9 :=
    Nat.mul_le_mul hSA8_ge (hps_ge hp9_ge he9)
  have hM9_ratio : M9 ≤ 2 * SA9 := by
    calc M9 = M8 * p9 ^ e9 := rfl
      _ ≤ (2 * SA8) * powSum p9 e9 := Nat.mul_le_mul hM8_ratio (pow_le_powSum p9 e9)
      _ = 2 * SA9 := by dsimp [SA9]; ring
  have hM9_ne : M9 ≠ 0 := Nat.mul_ne_zero hM8_ne (pow_ne_zero _ hp9.ne_zero)
  have hL_SA9 : L ≤ SA9 := le_trans hL_SA8 (Nat.le_mul_of_pos_right SA8 (powSum_pos p9 e9))
  have hcop910 : M9.Coprime p10 :=
    (((((hcop p10 hp10 (by omega)).mul_left ((cop_p hp5 hp10 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp10 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_p hp9 hp10 (by omega)).pow_left e9)
  have hcov10 := lift_prime_pow hM9_ne hp10 hcop910 hL1 hL_SA9
    (le_trans (Nat.mul_le_mul_left L (by omega : p10 + 1 ≤ p10max + 1)) (by omega)) hcov9 e10
  set SA10 := SA9 * powSum p10 e10
  have hM10_ratio : M9 * p10 ^ e10 ≤ 2 * SA10 := by
    calc M9 * p10 ^ e10 ≤ (2 * SA9) * powSum p10 e10 := Nat.mul_le_mul hM9_ratio (pow_le_powSum p10 e10)
      _ = 2 * SA10 := by dsimp [SA10]; ring
  exact ⟨SA10, hcov10, hM10_ratio⟩

/- ### Part 4: The four concrete base coverages and ResCovers certificates -/

private def divs45747 : List ℕ :=
  [1, 3, 9, 13, 17, 23, 39, 51, 69, 117, 153, 207, 221, 299, 391,
   663, 897, 1173, 1989, 2691, 3519, 5083, 15249]

private def divs137241 : List ℕ :=
  [1, 3, 9, 13, 17, 23, 27, 39, 51, 69, 117, 153, 207, 221, 299, 351,
   391, 459, 621, 663, 897, 1173, 1989, 2691, 3519, 5083, 5967, 8073,
   10557, 15249, 45747]

private def divs200583 : List ℕ :=
  [1, 3, 9, 17, 19, 23, 27, 51, 57, 69, 153, 171, 207, 323, 391, 437,
   459, 513, 621, 969, 1173, 1311, 2907, 3519, 3933, 7429, 8721, 10557,
   11799, 22287, 66861]

private def divs252909 : List ℕ :=
  [1, 3, 9, 17, 19, 27, 29, 51, 57, 87, 153, 171, 261, 323, 459, 493,
   513, 551, 783, 969, 1479, 1653, 2907, 4437, 4959, 8721, 9367, 13311,
   14877, 28101, 84303]

private lemma base_covers_45747 : Covers 45747 59 32818 :=
  covers_of_checkBaseBits (ds := divs45747) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma base_covers_137241 : Covers 137241 39 104640 :=
  covers_of_checkBaseBits (ds := divs137241) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma base_covers_200583 : Covers 200583 66 144951 :=
  covers_of_checkBaseBits (ds := divs200583) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma base_covers_252909 : Covers 252909 63 179028 :=
  covers_of_checkBaseBits (ds := divs252909) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_B_3 : ResCovers (13 * 17 * 23) 3 14 :=
  resCovers_of_checkResBits (ds := [1, 13]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_B_13 : ResCovers (9 * 17 * 23) 13 41 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_B_17 : ResCovers (9 * 13 * 23) 17 45 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 13, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_B_23 : ResCovers (9 * 13 * 17) 23 61 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 13, 17, 39]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_C_13 : ResCovers (27 * 17 * 23) 13 41 :=
  resCovers_mono_dvd (by decide) ⟨3, by decide⟩ resCovers_B_13

private lemma resCovers_C_17 : ResCovers (27 * 13 * 23) 17 45 :=
  resCovers_mono_dvd (by decide) ⟨3, by decide⟩ resCovers_B_17

private lemma resCovers_C_23 : ResCovers (27 * 13 * 17) 23 61 :=
  resCovers_mono_dvd (by decide) ⟨3, by decide⟩ resCovers_B_23

private lemma resCovers_A3_3 : ResCovers (17 * 19 * 23) 3 17 :=
  resCovers_of_checkResBits (ds := [1, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A3_17 : ResCovers (27 * 19 * 23) 17 42 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 19, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A3_19 : ResCovers (27 * 17 * 23) 19 53 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A3_23 : ResCovers (27 * 17 * 19) 23 61 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 17, 19, 27, 51]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A2_3 : ResCovers (17 * 19 * 29) 3 17 :=
  resCovers_of_checkResBits (ds := [1, 17]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A2_17 : ResCovers (27 * 19 * 29) 17 42 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 19, 27, 29]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A2_19 : ResCovers (27 * 17 * 29) 19 81 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 17, 27, 29, 51]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_A2_29 : ResCovers (27 * 17 * 19) 29 72 :=
  resCovers_of_checkResBits (ds := [1, 3, 9, 17, 19, 27]) (by decide) (by decide) (by decide) (by decide +kernel)

/- ### Part 5: Unified small-E decidable search engine (Cases C, A3, A2) -/

private def not357 (q : ℕ) : Bool :=
  q % 3 != 0 && q % 5 != 0 && q % 7 != 0

private lemma prime_ge11_not357 {q : ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) : not357 q = true := by
  have hnd : ∀ r, r.Prime → r < q → q % r ≠ 0 := fun r hr hlt h0 => by
    rcases hq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · exact hr.ne_one h1
    · omega
  simp only [not357, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨hnd 3 (by decide) (by omega), hnd 5 (by decide) (by omega)⟩, hnd 7 (by decide) (by omega)⟩

private def hasBadDiv (forb : List ℕ) (s : ℕ) : Bool :=
  forb.any fun q => s % q == 0

private lemma mod_ne_zero_of_mul_ndvd {q a b : ℕ} (hnd : ¬ q ∣ a * b) : a % q ≠ 0 :=
  fun h0 => hnd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b)

private lemma hasBadDiv_eq_false {forb : List ℕ} {s rest : ℕ}
    (hnd : ∀ q ∈ forb, ¬ q ∣ s * rest) : hasBadDiv forb s = false := by
  unfold hasBadDiv
  rw [List.any_eq_false]
  intro q hq
  rw [beq_iff_eq]
  exact mod_ne_zero_of_mul_ndvd (hnd q hq)

private def allPow (p limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (limit < pe)
  | fuel + 1, pe, sp =>
    if limit < pe then true
    else f pe sp && allPow p limit f fuel (pe * p) (sp * p + 1)

private lemma allPow_sound_gen {p limit : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) (e0 : ℕ) :
    ∀ fuel k, p ^ (e0 + k) ≤ limit →
      allPow p limit f fuel (p ^ e0) (powSum p e0) = true →
      f (p ^ (e0 + k)) (powSum p (e0 + k)) = true
  | 0, k, hle, hok => by
    simp only [allPow, decide_eq_true_eq] at hok
    have : p ^ e0 ≤ p ^ (e0 + k) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 k)
    omega
  | fuel + 1, 0, hle, hok => by
    simp only [allPow] at hok
    have hnot : ¬ limit < p ^ e0 := by simpa using not_lt_of_ge hle
    rw [if_neg hnot] at hok
    exact (Bool.and_eq_true _ _ |>.mp hok).1
  | fuel + 1, k + 1, hle, hok => by
    simp only [allPow] at hok
    have hle0 : p ^ e0 ≤ p ^ (e0 + (k + 1)) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 _)
    have hnot : ¬ limit < p ^ e0 := not_lt_of_ge (le_trans hle0 hle)
    rw [if_neg hnot] at hok
    have hrest := (Bool.and_eq_true _ _ |>.mp hok).2
    have hpe : p ^ e0 * p = p ^ (e0 + 1) := by ring
    have hsp : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
    rw [hpe, hsp] at hrest
    have heq : e0 + (k + 1) = (e0 + 1) + k := by omega
    rw [heq] at hle ⊢
    exact allPow_sound_gen hp (e0 + 1) fuel k hle hrest

private lemma allPow_sound_1 {p limit : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 0 < p) (fuel e : ℕ) (he : 1 ≤ e) (hle : p ^ e ≤ limit)
    (hok : allPow p limit f fuel p (p + 1) = true) :
    f (p ^ e) (powSum p e) = true := by
  have hok' : allPow p limit f fuel (p ^ 1) (powSum p 1) = true := by
    simpa only [pow_one, powSum, one_mul] using hok
  have h := allPow_sound_gen hp 1 fuel (e - 1) (by rwa [show 1 + (e - 1) = e by omega]) hok'
  rwa [show 1 + (e - 1) = e by omega] at h

private lemma allPow_sound_3_27 {limit : ℕ} {f : ℕ → ℕ → Bool}
    (fuel e : ℕ) (he : 3 ≤ e) (hle : 3 ^ e ≤ limit)
    (hok : allPow 3 limit f fuel 27 40 = true) :
    f (3 ^ e) (powSum 3 e) = true := by
  have h1 : (27 : ℕ) = 3 ^ 3 := by decide
  have h2 : (40 : ℕ) = powSum 3 3 := by decide
  rw [h1, h2] at hok
  have h := allPow_sound_gen (by decide : 0 < 3) 3 fuel (e - 3)
    (by rwa [show 3 + (e - 3) = e by omega]) hok
  rwa [show 3 + (e - 3) = e by omega] at h

private def allEvenPow17 (limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, pe, _ => decide (limit < pe)
  | fuel + 1, pe, sp =>
    if limit < pe then true
    else f pe sp && allEvenPow17 limit f fuel (pe * 289) (sp * 289 + 18)

private lemma allEvenPow17_sound_gen {limit : ℕ} {f : ℕ → ℕ → Bool} (k0 : ℕ) :
    ∀ fuel d, 17 ^ (2 * (k0 + d)) ≤ limit →
      allEvenPow17 limit f fuel (17 ^ (2 * k0)) (powSum 17 (2 * k0)) = true →
      f (17 ^ (2 * (k0 + d))) (powSum 17 (2 * (k0 + d))) = true
  | 0, d, hle, hok => by
    simp only [allEvenPow17, decide_eq_true_eq] at hok
    have : 17 ^ (2 * k0) ≤ 17 ^ (2 * (k0 + d)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | fuel + 1, 0, hle, hok => by
    simp only [allEvenPow17] at hok
    have hnot : ¬ limit < 17 ^ (2 * k0) := by simpa using not_lt_of_ge hle
    rw [if_neg hnot] at hok
    exact (Bool.and_eq_true _ _ |>.mp hok).1
  | fuel + 1, d + 1, hle, hok => by
    simp only [allEvenPow17] at hok
    have hle0 : 17 ^ (2 * k0) ≤ 17 ^ (2 * (k0 + (d + 1))) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnot : ¬ limit < 17 ^ (2 * k0) := not_lt_of_ge (le_trans hle0 hle)
    rw [if_neg hnot] at hok
    have hrest := (Bool.and_eq_true _ _ |>.mp hok).2
    have hpe : 17 ^ (2 * k0) * 289 = 17 ^ (2 * (k0 + 1)) := by
      have : 2 * (k0 + 1) = 2 * k0 + 2 := by omega
      rw [this, pow_add]; norm_num
    have hsp : powSum 17 (2 * k0) * 289 + 18 = powSum 17 (2 * (k0 + 1)) := by
      have : 2 * (k0 + 1) = 2 * k0 + 1 + 1 := by omega
      rw [this, powSum, powSum]; ring
    rw [hpe, hsp] at hrest
    have heq : k0 + (d + 1) = (k0 + 1) + d := by omega
    rw [heq] at hle ⊢
    exact allEvenPow17_sound_gen (k0 + 1) fuel d hle hrest

private lemma allEvenPow17_sound {limit : ℕ} {f : ℕ → ℕ → Bool}
    (fuel k : ℕ) (hk : 1 ≤ k) (hle : 17 ^ (2 * k) ≤ limit)
    (hok : allEvenPow17 limit f fuel 289 307 = true) :
    f (17 ^ (2 * k)) (powSum 17 (2 * k)) = true := by
  have h1 : (289 : ℕ) = 17 ^ (2 * 1) := by decide
  have h2 : (307 : ℕ) = powSum 17 (2 * 1) := by decide
  rw [h1, h2] at hok
  have h := allEvenPow17_sound_gen 1 fuel (k - 1) (by rwa [show 1 + (k - 1) = k by omega]) hok
  rwa [show 1 + (k - 1) = k by omega] at h

private def allOddLoop (stop body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => stop q
  | fuel + 1, q =>
    if stop q then true
    else body q && allOddLoop stop body fuel (q + 2)

private lemma allOddLoop_sound {stop body : ℕ → Bool} :
    ∀ fuel q0 k,
      (∀ q, q0 ≤ q → q ≤ q0 + 2 * k → stop q = false) →
      allOddLoop stop body fuel q0 = true →
      body (q0 + 2 * k) = true
  | 0, q0, k, hnot, hok => by
    simp only [allOddLoop] at hok
    have h0 := hnot q0 (le_refl q0) (by omega)
    rw [h0] at hok; exact absurd hok (by decide)
  | fuel + 1, q0, 0, hnot, hok => by
    simp only [allOddLoop] at hok
    rw [hnot q0 (le_refl q0) (by omega)] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    simpa using hok.1
  | fuel + 1, q0, k + 1, hnot, hok => by
    simp only [allOddLoop] at hok
    rw [hnot q0 (le_refl q0) (by omega)] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    have h := allOddLoop_sound fuel (q0 + 2) k (fun q h1 h2 => hnot q (by omega) (by omega)) hok.2
    have heq : q0 + 2 + 2 * k = q0 + 2 * (k + 1) := by omega
    rwa [heq] at h

private def checkP10 (L n9 s9 p9 : ℕ) : Bool :=
  if 2 * n9 ≤ s9 then true
  else
    let d := 2 * n9 - s9
    allOddLoop (fun q => decide (LIMIT ≤ n9 * q) || decide (2 * n9 ≤ d * q))
      (fun q =>
        if !not357 q then true
        else
          allPow q (LIMIT / n9) (fun pe sp =>
            let n10 := n9 * pe
            let s10 := s9 * sp
            if n10 < LIMIT && 2 * n10 < s10 then decide (L ≤ s10 - 2 * n10) else true)
            15 q (q + 1))
      3000 (p9 + 2)

private lemma checkP10_sound {L n9 s9 p9 p10 e10 : ℕ}
    (hn9_pos : 0 < n9) (hdef : s9 < 2 * n9)
    (hp9_odd : Odd p9) (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : 11 ≤ p10)
    (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n9 * p10 ^ e10 < LIMIT)
    (hab : 2 * (n9 * p10 ^ e10) < s9 * powSum p10 e10)
    (hok : checkP10 L n9 s9 p9 = true) :
    L ≤ s9 * powSum p10 e10 - 2 * (n9 * p10 ^ e10) := by
  dsimp only [checkP10] at hok
  have hnot_ge : ¬ (2 * n9 ≤ s9) := by omega
  rw [if_neg hnot_ge] at hok
  set d := 2 * n9 - s9
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hp10_lim : n9 * p10 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left n9 hpe10) hbound
  have hp10_ab : d * p10 < 2 * n9 := by
    have hmul := powSum_mul_pred_lt p10 e10 hp10.two_le
    have h1 : 2 * n9 * p10 ^ e10 * (p10 - 1) < s9 * (p10 * p10 ^ e10) := by
      calc 2 * n9 * p10 ^ e10 * (p10 - 1) = 2 * (n9 * p10 ^ e10) * (p10 - 1) := by ring
        _ < s9 * powSum p10 e10 * (p10 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp10.two_le; omega)
        _ = s9 * (powSum p10 e10 * (p10 - 1)) := by ring
        _ ≤ s9 * (p10 * p10 ^ e10) := Nat.mul_le_mul_left s9 (le_of_lt hmul)
    have h2 : 2 * n9 * (p10 - 1) < s9 * p10 := by
      have h1' : (2 * n9 * (p10 - 1)) * p10 ^ e10 < (s9 * p10) * p10 ^ e10 := by linarith
      exact Nat.lt_of_mul_lt_mul_right h1'
    have hsub : d * p10 + s9 * p10 = 2 * n9 * p10 := by
      have : d + s9 = 2 * n9 := by dsimp [d]; omega
      nlinarith
    have hsub2 : 2 * n9 * (p10 - 1) + 2 * n9 = 2 * n9 * p10 := by
      have := hp10.two_le; cases p10 with | zero => omega | succ p' => simp; ring
    omega
  obtain ⟨k, hk⟩ : ∃ k, p10 = (p9 + 2) + 2 * k := by
    rcases hp9_odd with ⟨a, rfl⟩; rcases hp10_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p9 + 2 ≤ q → q ≤ (p9 + 2) + 2 * k →
      (decide (LIMIT ≤ n9 * q) || decide (2 * n9 ≤ d * q)) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p10 := by omega
    have h1 : n9 * q < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left n9 hqp) hp10_lim
    have h2 : d * q < 2 * n9 := lt_of_le_of_lt (Nat.mul_le_mul_left d hqp) hp10_ab
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hbody := allOddLoop_sound 3000 (p9 + 2) k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp10 hp10_ge] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p10 ^ e10 ≤ LIMIT / n9 :=
    (Nat.le_div_iff_mul_le hn9_pos).mpr (by rw [mul_comm]; exact le_of_lt hbound)
  have hfin := allPow_sound_1 hp10.pos 15 e10 he10 hlim hbody
  have hcond : (decide (n9 * p10 ^ e10 < LIMIT) && decide (2 * (n9 * p10 ^ e10) < s9 * powSum p10 e10)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hbound, hab⟩
  simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hfin
  exact hfin

private def checkP9 (L : ℕ) (forb : List ℕ) (n8 s8 p8 : ℕ) : Bool :=
  allOddLoop
    (fun q => decide (LIMIT ≤ n8 * q * (q + 2)) ||
      decide (s8 * q * (q + 2) ≤ 2 * n8 * (q - 1) * (q + 1)))
    (fun q =>
      if !not357 q then true
      else
        allPow q (LIMIT / (n8 * (q + 2))) (fun pe sp =>
          let s9 := s8 * sp
          if hasBadDiv forb s9 then true
          else checkP10 L (n8 * pe) s9 q)
          15 q (q + 1))
    300 (p8 + 2)

private lemma checkP9_sound {L n8 s8 p8 p9 e9 p10 e10 : ℕ} {forb : List ℕ}
    (hn8_pos : 0 < n8)
    (hp8_odd : Odd p8) (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 11 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s8 * powSum p9 e9 < 2 * (n8 * p9 ^ e9))
    (hab : 2 * (n8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ forb, ¬ q ∣ (s8 * powSum p9 e9))
    (hok : checkP9 L forb n8 s8 p8 = true) :
    L ≤ s8 * powSum p9 e9 * powSum p10 e10 - 2 * (n8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n8 * p9 ^ e9 * p10 ^ e10) < 1 * (s8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p9 = (p8 + 2) + 2 * k := by
    rcases hp8_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p8 + 2 ≤ q → q ≤ (p8 + 2) + 2 * k →
      (decide (LIMIT ≤ n8 * q * (q + 2)) ||
        decide (s8 * q * (q + 2) ≤ 2 * n8 * (q - 1) * (q + 1))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p9 := by omega
    have hq_lim : n8 * q * (q + 2) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left n8 (le_trans hqp hpe9))
        (le_trans (by omega : q + 2 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n8 * (q - 1) * (q + 1) < s8 * q * (q + 2) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 2) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q) hqp t1
      have s1 : q + 2 - 1 = q + 1 := by omega
      rw [s1] at t2
      have hL : 2 * n8 * (q - 1) * (q + 1) = 2 * (q + 1) * (q - 1) * n8 := by ring
      have hR : s8 * q * (q + 2) = 1 * (q + 2) * q * s8 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP9] at hok
  have hbody := allOddLoop_sound 300 (p8 + 2) k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp9 hp9_ge] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p9 ^ e9 ≤ LIMIT / (n8 * (p9 + 2)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (n8 * p9 ^ e9) (le_trans h910 hpe10)
      have h1 : p9 ^ e9 * (n8 * (p9 + 2)) = n8 * p9 ^ e9 * (p9 + 2) := by ring
      omega)
  have h10 := allPow_sound_1 hp9.pos 15 e9 he9 hlim hbody
  have hbad : hasBadDiv forb (s8 * powSum p9 e9) = false :=
    hasBadDiv_eq_false (rest := 1) (by simpa using hnd)
  rw [hbad] at h10; simp only [Bool.false_eq_true, ↓reduceIte] at h10
  exact checkP10_sound (Nat.mul_pos hn8_pos (pow_pos hp9.pos e9)) hdef hp9_odd hp10 hp10_odd
    (by omega) h910 he10 hbound hab h10

private def checkP8 (L : ℕ) (forb : List ℕ) (n7 s7 p7 : ℕ) : Bool :=
  allOddLoop
    (fun q => decide (LIMIT ≤ n7 * q * (q + 2) * (q + 4)) ||
      decide (s7 * q * (q + 2) * (q + 4) ≤ 2 * n7 * (q - 1) * (q + 1) * (q + 3)))
    (fun q =>
      if !not357 q then true
      else
        allPow q (LIMIT / (n7 * (q + 2) * (q + 4))) (fun pe sp =>
          let s8 := s7 * sp
          if hasBadDiv forb s8 then true
          else checkP9 L forb (n7 * pe) s8 q)
          15 q (q + 1))
    60 (p7 + 2)

private lemma checkP8_sound {L n7 s7 p7 p8 e8 p9 e9 p10 e10 : ℕ} {forb : List ℕ}
    (hn7_pos : 0 < n7)
    (hp7_odd : Odd p7) (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 11 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s7 * powSum p8 e8 * powSum p9 e9 < 2 * (n7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) < s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ forb, ¬ q ∣ (s7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP8 L forb n7 s7 p7 = true) :
    L ≤ s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 - 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p8 = (p7 + 2) + 2 * k := by
    rcases hp7_odd with ⟨a, rfl⟩; rcases hp8_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p7 + 2 ≤ q → q ≤ (p7 + 2) + 2 * k →
      (decide (LIMIT ≤ n7 * q * (q + 2) * (q + 4)) ||
        decide (s7 * q * (q + 2) * (q + 4) ≤ 2 * n7 * (q - 1) * (q + 1) * (q + 3))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p8 := by omega
    have hq_lim : n7 * q * (q + 2) * (q + 4) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n7 (le_trans hqp hpe8))
        (le_trans (by omega : q + 2 ≤ p9) hpe9)) (le_trans (by omega : q + 4 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n7 * (q - 1) * (q + 1) * (q + 3) < s7 * q * (q + 2) * (q + 4) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 4) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 2) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q) hqp t2
      have s1 : q + 4 - 1 = q + 3 := by omega
      have s2 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2] at t3
      have hL : 2 * n7 * (q - 1) * (q + 1) * (q + 3) = 2 * (q + 3) * (q + 1) * (q - 1) * n7 := by ring
      have hR : s7 * q * (q + 2) * (q + 4) = 1 * (q + 4) * (q + 2) * q * s7 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP8] at hok
  have hbody := allOddLoop_sound 60 (p7 + 2) k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp8 hp8_ge] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p8 ^ e8 ≤ LIMIT / (n7 * (p8 + 2) * (p8 + 4)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (n7 * p8 ^ e8) (le_trans h89 hpe9))
        (le_trans (by omega : p8 + 4 ≤ p10) hpe10)
      have h1 : p8 ^ e8 * (n7 * (p8 + 2) * (p8 + 4)) = n7 * p8 ^ e8 * (p8 + 2) * (p8 + 4) := by ring
      omega)
  have h9 := allPow_sound_1 hp8.pos 15 e8 he8 hlim hbody
  have hbad : hasBadDiv forb (s7 * powSum p8 e8) = false :=
    hasBadDiv_eq_false (rest := powSum p9 e9) hnd
  rw [hbad] at h9; simp only [Bool.false_eq_true, ↓reduceIte] at h9
  exact checkP9_sound (Nat.mul_pos hn7_pos (pow_pos hp8.pos e8)) hp8_odd hp9 hp9_odd (by omega) h89 he9
    hp10 hp10_odd h910 he10 hbound hdef hab hnd h9

private def checkP7 (L : ℕ) (forb : List ℕ) (n6 s6 p6 : ℕ) : Bool :=
  allOddLoop
    (fun q => decide (LIMIT ≤ n6 * q * (q + 2) * (q + 4) * (q + 6)) ||
      decide (s6 * q * (q + 2) * (q + 4) * (q + 6) ≤
        2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5)))
    (fun q =>
      if !not357 q then true
      else
        allPow q (LIMIT / (n6 * (q + 2) * (q + 4) * (q + 6))) (fun pe sp =>
          let s7 := s6 * sp
          if hasBadDiv forb s7 then true
          else checkP8 L forb (n6 * pe) s7 q)
          15 q (q + 1))
    40 (p6 + 2)

private lemma checkP7_sound {L n6 s6 p6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {forb : List ℕ}
    (hn6_pos : 0 < n6)
    (hp6_odd : Odd p6) (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 11 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 < 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ forb, ¬ q ∣ (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP7 L forb n6 s6 p6 = true) :
    L ≤ s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p7 = (p6 + 2) + 2 * k := by
    rcases hp6_odd with ⟨a, rfl⟩; rcases hp7_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p6 + 2 ≤ q → q ≤ (p6 + 2) + 2 * k →
      (decide (LIMIT ≤ n6 * q * (q + 2) * (q + 4) * (q + 6)) ||
        decide (s6 * q * (q + 2) * (q + 4) * (q + 6) ≤
          2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p7 := by omega
    have hq_lim : n6 * q * (q + 2) * (q + 4) * (q + 6) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n6 (le_trans hqp hpe7))
        (le_trans (by omega : q + 2 ≤ p8) hpe8)) (le_trans (by omega : q + 4 ≤ p9) hpe9))
        (le_trans (by omega : q + 6 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5) < s6 * q * (q + 2) * (q + 4) * (q + 6) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 6) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 4) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 2) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q) hqp t3
      have s1 : q + 6 - 1 = q + 5 := by omega
      have s2 : q + 4 - 1 = q + 3 := by omega
      have s3 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3] at t4
      have hL : 2 * n6 * (q - 1) * (q + 1) * (q + 3) * (q + 5) =
        2 * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n6 := by ring
      have hR : s6 * q * (q + 2) * (q + 4) * (q + 6) = 1 * (q + 6) * (q + 4) * (q + 2) * q * s6 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP7] at hok
  have hbody := allOddLoop_sound 40 (p6 + 2) k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp7 hp7_ge] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p7 ^ e7 ≤ LIMIT / (n6 * (p7 + 2) * (p7 + 4) * (p7 + 6)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (n6 * p7 ^ e7) (le_trans h78 hpe8))
        (le_trans (by omega : p7 + 4 ≤ p9) hpe9)) (le_trans (by omega : p7 + 6 ≤ p10) hpe10)
      have h1 : p7 ^ e7 * (n6 * (p7 + 2) * (p7 + 4) * (p7 + 6)) =
        n6 * p7 ^ e7 * (p7 + 2) * (p7 + 4) * (p7 + 6) := by ring
      omega)
  have h8 := allPow_sound_1 hp7.pos 15 e7 he7 hlim hbody
  have hS7 : s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s6 * powSum p7 e7) * (powSum p8 e8 * powSum p9 e9) := by ring
  have hbad : hasBadDiv forb (s6 * powSum p7 e7) = false :=
    hasBadDiv_eq_false (rest := powSum p8 e8 * powSum p9 e9) (fun q hq => hS7 ▸ hnd q hq)
  rw [hbad] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
  exact checkP8_sound (Nat.mul_pos hn6_pos (pow_pos hp7.pos e7)) hp7_odd hp8 hp8_odd (by omega) h78 he8
    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hbound hdef hab hnd h8

private def checkP6 (L : ℕ) (forb : List ℕ) (n5 s5 p5 : ℕ) : Bool :=
  allOddLoop
    (fun q => decide (LIMIT ≤ n5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ||
      decide (s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) ≤
        2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7)))
    (fun q =>
      if !not357 q then true
      else
        allPow q (LIMIT / (n5 * (q + 2) * (q + 4) * (q + 6) * (q + 8))) (fun pe sp =>
          let s6 := s5 * sp
          if hasBadDiv forb s6 then true
          else checkP7 L forb (n5 * pe) s6 q)
          15 q (q + 1))
    25 (p5 + 2)

private lemma checkP6_sound {L n5 s5 p5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {forb : List ℕ}
    (hn5_pos : 0 < n5)
    (hp5_odd : Odd p5) (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : 11 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ forb, ¬ q ∣ (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP6 L forb n5 s5 p5 = true) :
    L ≤ s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p6 = (p5 + 2) + 2 * k := by
    rcases hp5_odd with ⟨a, rfl⟩; rcases hp6_odd with ⟨b, rfl⟩
    exact ⟨b - a - 1, by omega⟩
  have hnot : ∀ q, p5 + 2 ≤ q → q ≤ (p5 + 2) + 2 * k →
      (decide (LIMIT ≤ n5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) ||
        decide (s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) ≤
          2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p6 := by omega
    have hq_lim : n5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left n5 (le_trans hqp hpe6)) (le_trans (by omega : q + 2 ≤ p7) hpe7))
        (le_trans (by omega : q + 4 ≤ p8) hpe8)) (le_trans (by omega : q + 6 ≤ p9) hpe9))
        (le_trans (by omega : q + 8 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) <
        s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 8) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 6) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 4) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q + 2) (by omega) t3
      have t5 := peel_ratio hp6 (by omega : 2 ≤ q) hqp t4
      have s1 : q + 8 - 1 = q + 7 := by omega
      have s2 : q + 6 - 1 = q + 5 := by omega
      have s3 : q + 4 - 1 = q + 3 := by omega
      have s4 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3, s4] at t5
      have hL : 2 * n5 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) =
        2 * (q + 7) * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n5 := by ring
      have hR : s5 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) =
        1 * (q + 8) * (q + 6) * (q + 4) * (q + 2) * q * s5 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP6] at hok
  have hbody := allOddLoop_sound 25 (p5 + 2) k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp6 hp6_ge] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p6 ^ e6 ≤ LIMIT / (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (n5 * p6 ^ e6) (le_trans h67 hpe7)) (le_trans (by omega : p6 + 4 ≤ p8) hpe8))
        (le_trans (by omega : p6 + 6 ≤ p9) hpe9)) (le_trans (by omega : p6 + 8 ≤ p10) hpe10)
      have h1 : p6 ^ e6 * (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) =
        n5 * p6 ^ e6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) := by ring
      omega)
  have h7 := allPow_sound_1 hp6.pos 15 e6 he6 hlim hbody
  have hS6 : s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s5 * powSum p6 e6) * (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have hbad : hasBadDiv forb (s5 * powSum p6 e6) = false :=
    hasBadDiv_eq_false (rest := powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (fun q hq => hS6 ▸ hnd q hq)
  rw [hbad] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
  exact checkP7_sound (Nat.mul_pos hn5_pos (pow_pos hp6.pos e6)) hp6_odd hp7 hp7_odd (by omega) h67 he7
    hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hbound hdef hab hnd h7

private def checkP5 (L : ℕ) (forb : List ℕ) (n4 s4 start5 : ℕ) : Bool :=
  allOddLoop
    (fun q => decide (LIMIT ≤ n4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ||
      decide (s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) ≤
        2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9)))
    (fun q =>
      if !not357 q then true
      else
        allPow q (LIMIT / (n4 * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10))) (fun pe sp =>
          let s5 := s4 * sp
          if hasBadDiv forb s5 then true
          else checkP6 L forb (n4 * pe) s5 q)
          15 q (q + 1))
    20 start5

private lemma checkP5_sound {L n4 s4 start5 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ} {forb : List ℕ}
    (hn4_pos : 0 < n4) (hstart5_odd : Odd start5) (hstart5_ge : 11 ≤ start5)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : start5 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ forb, ¬ q ∣ (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkP5 L forb n4 s4 start5 = true) :
    L ≤ s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have hpe5 : p5 ≤ p5 ^ e5 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
  have hpe10 : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
  have hab' : 2 * (n4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      1 * (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) := by
    simpa only [one_mul] using hab
  obtain ⟨k, hk⟩ : ∃ k, p5 = start5 + 2 * k := by
    rcases hstart5_odd with ⟨a, ha⟩; rcases hp5_odd with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  have hnot : ∀ q, start5 ≤ q → q ≤ start5 + 2 * k →
      (decide (LIMIT ≤ n4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)) ||
        decide (s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) ≤
          2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9))) = false := by
    intro q hq1 hq2
    have hqp : q ≤ p5 := by omega
    have hq_lim : n4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) < LIMIT := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left n4 (le_trans hqp hpe5)) (le_trans (by omega : q + 2 ≤ p6) hpe6))
        (le_trans (by omega : q + 4 ≤ p7) hpe7)) (le_trans (by omega : q + 6 ≤ p8) hpe8))
        (le_trans (by omega : q + 8 ≤ p9) hpe9)) (le_trans (by omega : q + 10 ≤ p10) hpe10)
      omega
    have hq_ab : 2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9) <
        s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) := by
      have t1 := peel_ratio hp10 (by omega : 2 ≤ q + 10) (by omega) hab'
      have t2 := peel_ratio hp9 (by omega : 2 ≤ q + 8) (by omega) t1
      have t3 := peel_ratio hp8 (by omega : 2 ≤ q + 6) (by omega) t2
      have t4 := peel_ratio hp7 (by omega : 2 ≤ q + 4) (by omega) t3
      have t5 := peel_ratio hp6 (by omega : 2 ≤ q + 2) (by omega) t4
      have t6 := peel_ratio hp5 (by omega : 2 ≤ q) hqp t5
      have s1 : q + 10 - 1 = q + 9 := by omega
      have s2 : q + 8 - 1 = q + 7 := by omega
      have s3 : q + 6 - 1 = q + 5 := by omega
      have s4' : q + 4 - 1 = q + 3 := by omega
      have s5 : q + 2 - 1 = q + 1 := by omega
      rw [s1, s2, s3, s4', s5] at t6
      have hL : 2 * n4 * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) * (q + 9) =
        2 * (q + 9) * (q + 7) * (q + 5) * (q + 3) * (q + 1) * (q - 1) * n4 := by ring
      have hR : s4 * q * (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10) =
        1 * (q + 10) * (q + 8) * (q + 6) * (q + 4) * (q + 2) * q * s4 := by ring
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  dsimp only [checkP5] at hok
  have hbody := allOddLoop_sound 20 start5 k hnot hok
  rw [← hk] at hbody
  rw [prime_ge11_not357 hp5 (by omega)] at hbody
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbody
  have hlim : p5 ^ e5 ≤ LIMIT / (n4 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (n4 * p5 ^ e5) (le_trans h56 hpe6)) (le_trans (by omega : p5 + 4 ≤ p7) hpe7))
        (le_trans (by omega : p5 + 6 ≤ p8) hpe8)) (le_trans (by omega : p5 + 8 ≤ p9) hpe9))
        (le_trans (by omega : p5 + 10 ≤ p10) hpe10)
      have h1 : p5 ^ e5 * (n4 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) =
        n4 * p5 ^ e5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) := by ring
      omega)
  have h6 := allPow_sound_1 hp5.pos 15 e5 he5 hlim hbody
  have hS5 : s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 =
      (s4 * powSum p5 e5) * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by ring
  have hbad : hasBadDiv forb (s4 * powSum p5 e5) = false :=
    hasBadDiv_eq_false (rest := powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => hS5 ▸ hnd q hq)
  rw [hbad] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
  exact checkP6_sound (Nat.mul_pos hn4_pos (pow_pos hp5.pos e5)) hp5_odd hp6 hp6_odd (by omega) h56 he6
    hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10
    hbound hdef hab hnd h6

/- ### Part 6: Solving Cases B, C, A3, and A2 -/

private lemma explicit_div_sum {n : ℕ} (hn0 : n ≠ 0) {ds : List ℕ} (hnd : ds.Nodup)
    (hdvd : ∀ d ∈ ds, d ∣ n) :
    ∃ T ⊆ n.divisors, T.sum id = ds.sum := by
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp hd), hn0⟩
  · rw [List.sum_toFinset _ hnd, List.map_id]

private lemma solve_caseB {p5 p6 p7 p8 p9 p10 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : 29 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 < p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 < p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 < p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 < p10) (he10 : 1 ≤ e10)
    (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hbound : 3 ^ 2 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (ha : (3 ^ 2 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Abundant) :
    (3 ^ 2 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Pseudoperfect := by
  have hp6_ge : 31 ≤ p6 := by by_contra h; push Not at h; interval_cases p6 <;> norm_num at hp6 <;> omega
  have hp7_ge : 37 ≤ p7 := by by_contra h; push Not at h; interval_cases p7 <;> norm_num at hp7 <;> omega
  have hp8_ge : 41 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 43 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 47 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  set M4 := 3 ^ 2 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
  set M := M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set n := M * p10 ^ e10
  have hn0 : n ≠ 0 := by
    have := hp5.pos; have := hp6.pos; have := hp7.pos; have := hp8.pos; have := hp9.pos; have := hp10.pos
    dsimp [n, M, M4]; positivity
  have hM4_ge : 45747 ≤ M4 := by
    have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
    have h3 : 17 ≤ 17 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he3)
    have h4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (3 ^ 2)) h2) h3) h4
    exact le_trans (by decide) hm
  have hcopM4 : ∀ q, q.Prime → 29 ≤ q → M4.Coprime q := fun q hq hq29 =>
    ((((cop_p (by decide) hq (by omega)).pow_left 2).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e2)).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e3)).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e4)
  have hcopM_p10 : M.Coprime p10 :=
    (((((hcopM4 p10 hp10 (by omega)).mul_left ((cop_p hp5 hp10 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp10 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_p hp9 hp10 (by omega)).pow_left e9)
  have hsig_M : sigma 1 M =
      powSum 3 2 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 :=
    sigma_prod_9 (by decide) (by decide) (by decide) (by decide) hp5 hp6 hp7 hp8 hp9
      (by decide) (by decide) (by decide) (by omega) h56 h67 h78 h89
  have hsig_n : sigma 1 n = sigma 1 M * powSum p10 e10 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p10.pow_right e10), sigma_one_apply_prime_pow hp10]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma ha
  have h5_2 : 2 * sigma 1 n < 5 * n := by
    rw [hsig_n, hsig_M]
    exact upper_5_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hp5 hp5_ge hp6 hp6_ge hp7 hp7_ge hp8 hp8_ge hp9 hp9_ge hp10 hp10_ge
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hE59 : 59 ≤ E
  · rcases covers_M4_gen (k1 := 2) (q2 := 13) (q3 := 17) (q4 := 23) (L := 59) (U := 32818)
      (R1 := 14) (R2 := 41) (R3 := 45) (R4 := 61)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (le_refl 2) he2 he3 he4
      base_covers_45747 resCovers_B_3 resCovers_B_13 resCovers_B_17 resCovers_B_23
      (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩
    rcases lift_tail_6 (M0 := 45747) (U4 := 32818) (b5 := 29) (b6 := 31) (b7 := 37) (b8 := 41) (b9 := 43)
      (p5max := 528) (p6max := 945) (p7max := 2220) (p8max := 8694) (p9max := 126603) (p10max := 372755150)
      (by decide) (by decide) hM4_ge hcov4 hSA4_ge hM4_ratio hcopM4
      hp5 hp5_ge he5 hp6 h56 hp6_ge he6 hp7 h67 hp7_ge he7 hp8 h78 hp8_ge he8
      hp9 h89 hp9_ge he9 hp10 h910 he10 hbound
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨SA10, hcov10, hn_ratio⟩
    have hn_ratio' : n ≤ 2 * SA10 := hn_ratio
    have hE_le : E ≤ SA10 := by dsimp [E]; omega
    rcases hcov10 E hE59 hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum
  · have hE_lt : E < 59 := Nat.lt_of_not_ge hE59
    have hE_pos : 0 < E := by dsimp [E]; omega
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_M]
      exact four_dvd_sigma_10 hM4_ge he5 he6 he7 he8 he9 he10
        hp5 hp5_odd hp5_ge hp6 hp6_odd hp6_ge hp7 hp7_odd hp7_ge
        hp8 hp8_odd hp8_ge hp9 hp9_odd hp9_ge hp10 hp10_odd hp10_ge hbound
    have h2E : 2 ∣ E := by
      rcases h4sig with ⟨a, ha'⟩
      refine ⟨2 * a - n, ?_⟩; dsimp [E]; omega
    have h13sig : 13 ∣ sigma 1 n := by
      rw [hsig_n, hsig_M]
      have h13eq : powSum 3 2 = 13 := by decide
      rw [h13eq]
      exact ⟨powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by ring⟩
    have h13n : 13 ∣ n := by
      have h13e : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      rcases h13e with ⟨r, hr⟩
      exact ⟨3 ^ 2 * r * 17 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
        by dsimp [n, M, M4]; rw [hr]; ring⟩
    have h13E : 13 ∣ E := by
      rcases h13sig with ⟨a, ha'⟩; rcases h13n with ⟨b, hb'⟩
      refine ⟨a - 2 * b, ?_⟩; dsimp [E]; rw [ha', hb']; omega
    have h26E : 26 ∣ E := (by decide : Nat.Coprime 2 13).mul_dvd_of_dvd_of_dvd h2E h13E
    have hE_cases : E = 26 ∨ E = 52 := by rcases h26E with ⟨k, hk⟩; omega
    have hbase_dvd : 45747 ∣ n := by
      have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
      have h17d : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
      have h23d : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
      rcases h13d with ⟨r2, hr2⟩; rcases h17d with ⟨r3, hr3⟩; rcases h23d with ⟨r4, hr4⟩
      exact ⟨r2 * r3 * r4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
        by dsimp [n, M, M4]; rw [hr2, hr3, hr4]; ring⟩
    rcases hE_cases with h26 | h52
    · rcases explicit_div_sum hn0 (ds := [3, 23]) (by decide)
        (fun d hd => dvd_trans (by simp at hd; rcases hd with rfl | rfl <;> decide) hbase_dvd) with
        ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum]; change [3, 23].sum = E; rw [h26]; decide)
    · rcases explicit_div_sum hn0 (ds := [13, 39]) (by decide)
        (fun d hd => dvd_trans (by simp at hd; rcases hd with rfl | rfl <;> decide) hbase_dvd) with
        ⟨T, hTsub, hTsum⟩
      exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum]; change [13, 39].sum = E; rw [h52]; decide)

private def checkSmallE_C : Bool :=
  let forb := [9, 13, 17, 23, 31, 37]
  allPow 3 (LIMIT / (13 * 289 * 23 * 31 * 37 * 41 * 43 * 47 * 53)) (fun p3e s1 =>
    if hasBadDiv forb s1 then true
    else
      allPow 13 (LIMIT / (p3e * 289 * 23 * 31 * 37 * 41 * 43 * 47 * 53)) (fun p13e s13 =>
        let n2 := p3e * p13e; let s2 := s1 * s13
        if hasBadDiv forb s2 then true
        else
          allEvenPow17 (LIMIT / (n2 * 23 * 31 * 37 * 41 * 43 * 47 * 53)) (fun p17e s17 =>
            let n3 := n2 * p17e; let s3 := s2 * s17
            if hasBadDiv forb s3 then true
            else
              allPow 23 (LIMIT / (n3 * 31 * 37 * 41 * 43 * 47 * 53)) (fun p23e s23 =>
                let n4 := n3 * p23e; let s4 := s3 * s23
                if hasBadDiv forb s4 then true
                else
                  allPow 31 (LIMIT / (n4 * 37 * 41 * 43 * 47 * 53)) (fun p31e s31 =>
                    let n5 := n4 * p31e; let s5 := s4 * s31
                    if hasBadDiv forb s5 then true
                    else
                      allPow 37 (LIMIT / (n5 * 41 * 43 * 47 * 53)) (fun p37e s37 =>
                        let n6 := n5 * p37e; let s6 := s5 * s37
                        if hasBadDiv forb s6 then true
                        else checkP7 39 forb n6 s6 37) 15 37 38) 15 31 32) 15 23 24) 10 289 307) 20 13 14) 45 27 40

private lemma checkSmallE_C_ok : checkSmallE_C = true := by decide +kernel

private lemma small_E_C_impossible {e1 e2 e3 e4 e5 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3_even : Even e3) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 41 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 43 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : 47 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : 53 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd : ∀ q ∈ [9, 13, 17, 23, 31, 37],
      ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9)) :
    39 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  obtain ⟨k3, hk3⟩ : ∃ k3, e3 = 2 * k3 ∧ 1 ≤ k3 := by
    rcases he3_even with ⟨k, hk⟩; exact ⟨k, by omega, by omega⟩
  have hpe2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
  have he3_2 : 2 ≤ e3 := by omega
  have hpe3 : 289 ≤ 17 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he3_2)
  have hpe4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
  have hpe5 : 31 ≤ 31 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 31) he5)
  have hpe6 : 37 ≤ 37 ^ e6 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 37) he6)
  have hpe7 : 41 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7))
  have hpe8 : 43 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8))
  have hpe9 : 47 ≤ p9 ^ e9 := le_trans hp9_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9))
  have hpe10 : 53 ≤ p10 ^ e10 := le_trans hp10_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10))
  set forb : List ℕ := [9, 13, 17, 23, 31, 37]
  set S := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  have h0 := checkSmallE_C_ok
  dsimp only [checkSmallE_C] at h0
  have hlim1 : 3 ^ e1 ≤ LIMIT / (13 * 289 * 23 * 31 * 37 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe2 hpe3) hpe4) hpe5) hpe6) hpe7) hpe8) hpe9) hpe10)
      have heq : 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h1 := allPow_sound_3_27 45 e1 he1 hlim1 h0
  have hb1 : hasBadDiv forb (powSum 3 e1) = false :=
    hasBadDiv_eq_false (rest := powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (fun q hq => by
      have : S = powSum 3 e1 * (powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
      exact this ▸ hnd q hq)
  rw [hb1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hlim2 : 13 ^ e2 ≤ LIMIT / (3 ^ e1 * 289 * 23 * 31 * 37 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe3 hpe4) hpe5) hpe6) hpe7) hpe8) hpe9) hpe10)
      have heq1 : 13 ^ e2 * (3 ^ e1 * 289 * 23 * 31 * 37 * 41 * 43 * 47 * 53) =
        3 ^ e1 * 13 ^ e2 * (289 * 23 * 31 * 37 * 41 * 43 * 47 * 53) := by ring
      have heq2 : 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h2 := allPow_sound_1 (by decide : 0 < 13) 20 e2 he2 hlim2 h1
  have hb2 : hasBadDiv forb (powSum 3 e1 * powSum 13 e2) = false :=
    hasBadDiv_eq_false (rest := powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (fun q hq => by
      have : S = (powSum 3 e1 * powSum 13 e2) * (powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
      exact this ▸ hnd q hq)
  rw [hb2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hlim3 : 17 ^ (2 * k3) ≤ LIMIT / (3 ^ e1 * 13 ^ e2 * 23 * 31 * 37 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [← hk3.1]
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 17 ^ e3)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe4 hpe5) hpe6) hpe7) hpe8) hpe9) hpe10)
      have heq1 : 17 ^ e3 * (3 ^ e1 * 13 ^ e2 * 23 * 31 * 37 * 41 * 43 * 47 * 53) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 * 31 * 37 * 41 * 43 * 47 * 53) := by ring
      have heq2 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h3 := allEvenPow17_sound 10 k3 hk3.2 hlim3 h2
  rw [← hk3.1] at h3
  have hb3 : hasBadDiv forb (powSum 3 e1 * powSum 13 e2 * powSum 17 e3) = false :=
    hasBadDiv_eq_false (rest := powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9) (fun q hq => by
      have : S = (powSum 3 e1 * powSum 13 e2 * powSum 17 e3) * (powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
      exact this ▸ hnd q hq)
  rw [hb3] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hlim4 : 23 ^ e4 ≤ LIMIT / (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 31 * 37 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe5 hpe6) hpe7) hpe8) hpe9) hpe10)
      have heq1 : 23 ^ e4 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 31 * 37 * 41 * 43 * 47 * 53) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (31 * 37 * 41 * 43 * 47 * 53) := by ring
      have heq2 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h4 := allPow_sound_1 (by decide : 0 < 23) 15 e4 he4 hlim4 h3
  have hb4 : hasBadDiv forb (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4) = false :=
    hasBadDiv_eq_false (rest := powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4) *
          (powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb4] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  have hlim5 : 31 ^ e5 ≤ LIMIT / (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 37 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe6 hpe7) hpe8) hpe9) hpe10)
      have heq1 : 31 ^ e5 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 37 * 41 * 43 * 47 * 53) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * (37 * 41 * 43 * 47 * 53) := by ring
      have heq2 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * (37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h5 := allPow_sound_1 (by decide : 0 < 31) 15 e5 he5 hlim5 h4
  have hb5 : hasBadDiv forb (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5) = false :=
    hasBadDiv_eq_false (rest := powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5) *
          (powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb5] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
  have hlim6 : 37 ^ e6 ≤ LIMIT / (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 41 * 43 * 47 * 53) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe7 hpe8) hpe9) hpe10)
      have heq1 : 37 ^ e6 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 41 * 43 * 47 * 53) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 * (41 * 43 * 47 * 53) := by ring
      have heq2 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h6 := allPow_sound_1 (by decide : 0 < 37) 15 e6 he6 hlim6 h5
  have hb6 : hasBadDiv forb (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum 31 e5 * powSum 37 e6) = false :=
    hasBadDiv_eq_false (rest := powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
          powSum 31 e5 * powSum 37 e6) * (powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb6] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
  exact checkP7_sound (by positivity) (by decide : Odd 37) hp7 hp7_odd (by omega) (by omega) he7
    hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hbound hdef hab hnd h6

private lemma solve_caseC {p7 p8 p9 p10 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : 41 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 < p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 < p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 < p10) (he10 : 1 ≤ e10)
    (hbound : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (ha : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Abundant)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Pseudoperfect := by
  have hp8_ge : 43 ≤ p8 := by by_contra h; push Not at h; interval_cases p8 <;> norm_num at hp8 <;> omega
  have hp9_ge : 47 ≤ p9 := by by_contra h; push Not at h; interval_cases p9 <;> norm_num at hp9 <;> omega
  have hp10_ge : 53 ≤ p10 := by by_contra h; push Not at h; interval_cases p10 <;> norm_num at hp10 <;> omega
  have h78' : p7 + 2 ≤ p8 := by rcases hp7_odd with ⟨a, rfl⟩; rcases hp8_odd with ⟨b, rfl⟩; omega
  have h89' : p8 + 2 ≤ p9 := by rcases hp8_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩; omega
  have h910' : p9 + 2 ≤ p10 := by rcases hp9_odd with ⟨a, rfl⟩; rcases hp10_odd with ⟨b, rfl⟩; omega
  set M4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4
  set M := M4 * 31 ^ e5 * 37 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set n := M * p10 ^ e10
  have hn0 : n ≠ 0 := by
    have := hp7.pos; have := hp8.pos; have := hp9.pos; have := hp10.pos
    dsimp [n, M, M4]; positivity
  have hM4_ge : 137241 ≤ M4 := by
    have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
    have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
    have h3 : 17 ≤ 17 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he3)
    have h4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
  have hcopM4 : ∀ q, q.Prime → 31 ≤ q → M4.Coprime q := fun q hq hq31 =>
    ((((cop_p (by decide) hq (by omega)).pow_left e1).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e2)).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e3)).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e4)
  have hcopM_p10 : M.Coprime p10 :=
    (((((hcopM4 p10 hp10 (by omega)).mul_left ((cop_p (by decide) hp10 (by omega)).pow_left e5)).mul_left
      ((cop_p (by decide) hp10 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_p hp9 hp10 (by omega)).pow_left e9)
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
      powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 :=
    sigma_prod_9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp7 hp8 hp9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h78 h89
  have hsig_n : sigma 1 n = sigma 1 M * powSum p10 e10 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p10.pow_right e10), sigma_one_apply_prime_pow hp10]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma ha
  have h5_2 : 2 * sigma 1 n < 5 * n := by
    rw [hsig_n, hsig_M]
    exact upper_5_2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hp7 (by omega) hp8 (by omega) hp9 (by omega) hp10 (by omega)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hE39 : 39 ≤ E
  · rcases covers_M4_gen (k1 := 3) (q2 := 13) (q3 := 17) (q4 := 23) (L := 39) (U := 104640)
      (R1 := 14) (R2 := 41) (R3 := 45) (R4 := 61)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he1 he2 he3 he4
      base_covers_137241 resCovers_B_3 resCovers_C_13 resCovers_C_17 resCovers_C_23
      (by decide) (by decide) (by decide) (by decide) (by decide) with ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩
    rcases lift_tail_6 (M0 := 137241) (U4 := 104640) (b5 := 31) (b6 := 37) (b7 := 41) (b8 := 43) (b9 := 47)
      (p5max := 440) (p6max := 748) (p7max := 1587) (p8max := 5371) (p9max := 60027) (p10max := 76665952)
      (by decide) (by decide) hM4_ge hcov4 hSA4_ge hM4_ratio hcopM4
      (by decide) (le_refl 31) he5 (by decide) (by decide) (le_refl 37) he6
      hp7 (by omega) hp7_ge he7 hp8 h78 hp8_ge he8 hp9 h89 hp9_ge he9 hp10 h910 he10 hbound
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) with
      ⟨SA10, hcov10, hn_ratio⟩
    have hn_ratio' : n ≤ 2 * SA10 := hn_ratio
    have hE_le : E ≤ SA10 := by dsimp [E]; omega
    rcases hcov10 E hE39 hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum
  · by_contra hnp
    have hE_lt : E < 39 := Nat.lt_of_not_ge hE39
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_M]
      exact four_dvd_sigma_10 (by omega : 45747 ≤ M4) he5 he6 he7 he8 he9 he10
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hp7 hp7_odd (by omega) hp8 hp8_odd (by omega) hp9 hp9_odd (by omega) hp10 hp10_odd (by omega) hbound
    have hn_odd : Odd n := by
      dsimp [n, M, M4]
      exact (((((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 13))).mul
        (Odd.pow (by decide : Odd 17))).mul (Odd.pow (by decide : Odd 23))).mul
        (Odd.pow (by decide : Odd 31))).mul (Odd.pow (by decide : Odd 37))).mul
        (Odd.pow hp7_odd)).mul (Odd.pow hp8_odd)).mul (Odd.pow hp9_odd)).mul (Odd.pow hp10_odd)
    have hE_mod4 : E % 4 = 2 := by
      rcases h4sig with ⟨a, ha'⟩; rcases hn_odd with ⟨b, hb'⟩; dsimp [E]; omega
    have hbase_dvd : 137241 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      rcases h1 with ⟨r1, hr1⟩
      rcases dvd_pow_self 13 (by omega : e2 ≠ 0) with ⟨r2, hr2⟩
      rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨r3, hr3⟩
      rcases dvd_pow_self 23 (by omega : e4 ≠ 0) with ⟨r4, hr4⟩
      exact ⟨r1 * r2 * r3 * r4 * 31 ^ e5 * 37 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
        by dsimp [n, M, M4]; rw [hr1, hr2, hr3, hr4]; ring⟩
    have hno_sum : ∀ ds : List ℕ, ds.Nodup → (∀ d ∈ ds, d ∣ 137241) → ds.sum ≠ E := by
      intro ds hnd_ds hdvd_ds hsum
      rcases explicit_div_sum hn0 hnd_ds (fun d hd => dvd_trans (hdvd_ds d hd) hbase_dvd) with ⟨T, hTsub, hTsum⟩
      exact hnp (pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum, hsum]))
    have hE_ne18 : E ≠ 18 := fun h => hno_sum [1, 17] (by decide) (by decide) (by rw [h]; decide)
    have hE_ne26 : E ≠ 26 := fun h => hno_sum [3, 23] (by decide) (by decide) (by rw [h]; decide)
    have hE_ne34 : E ≠ 34 := fun h => hno_sum [1, 3, 13, 17] (by decide) (by decide) (by rw [h]; decide)
    have hnd_E : ∀ q ∈ [9, 13, 17, 23, 31, 37], ¬ q ∣ E := by
      intro q hq ⟨k, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hq_dvd_n : ∀ q ∈ [9, 13, 17, 23, 31, 37], q ∣ n := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact dvd_trans (by decide : 9 ∣ 137241) hbase_dvd
      · exact dvd_trans (by decide : 13 ∣ 137241) hbase_dvd
      · exact dvd_trans (by decide : 17 ∣ 137241) hbase_dvd
      · exact dvd_trans (by decide : 23 ∣ 137241) hbase_dvd
      · rcases dvd_pow_self 31 (by omega : e5 ≠ 0) with ⟨r, hr⟩
        exact ⟨3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * r * 37 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
          by dsimp [n, M, M4]; rw [hr]; ring⟩
      · rcases dvd_pow_self 37 (by omega : e6 ≠ 0) with ⟨r, hr⟩
        exact ⟨3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * r * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
          by dsimp [n, M, M4]; rw [hr]; ring⟩
    have hnd_sig : ∀ q ∈ [9, 13, 17, 23, 31, 37], ¬ q ∣ sigma 1 n := by
      intro q hq hqsig
      apply hnd_E q hq
      rcases hqsig with ⟨a, ha'⟩; rcases hq_dvd_n q hq with ⟨b, hb'⟩
      refine ⟨a - 2 * b, ?_⟩
      have hmul : q * (2 * b) = 2 * (q * b) := by ring
      dsimp [E]; rw [ha', hb', Nat.mul_sub_left_distrib, hmul]
    have he3_even : Even e3 := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      apply hnd_sig 9 (by simp)
      rw [hsig_n, hsig_M]
      rcases nine_dvd_powSum_17_of_odd hodd with ⟨r, hr⟩
      exact ⟨powSum 3 e1 * powSum 13 e2 * r * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by rw [hr]; ring⟩
    have hnd_M : ∀ q ∈ [9, 13, 17, 23, 31, 37],
        ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
          powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by
      intro q hq hd
      exact hnd_sig q hq (by rw [hsig_n, hsig_M]; exact dvd_mul_of_dvd_left hd _)
    have hM_def : sigma 1 M < 2 * M := by
      have hM_ne : M ≠ 0 := by
        have := hp7.pos; have := hp8.pos; have := hp9.pos; dsimp [M, M4]; positivity
      have hM_lt : M < n := by
        have : 1 < p10 ^ e10 := by
          have : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
          omega
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM_ne) this
      exact deficient_sigma hM_ne (hprim M (Nat.mem_properDivisors.mpr ⟨dvd_mul_right M _, hM_lt⟩))
    have hdef_exp : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
        powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
        2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      simpa only [M, M4, hsig_M] using hM_def
    have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
        powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 31 e5 * powSum 37 e6 *
          powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
      simpa only [n, M, M4, hsig_n, hsig_M] using hab_n
    have hge39 := small_E_C_impossible he1 he2 he3_even he3 he4 he5 he6
      hp7 hp7_odd hp7_ge he7 hp8 hp8_odd hp8_ge h78' he8 hp9 hp9_odd hp9_ge h89' he9
      hp10 hp10_odd hp10_ge h910' he10 hbound hdef_exp hab_exp hnd_M
    have hE_eq : E = powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 *
        powSum 31 e5 * powSum 37 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 31 ^ e5 * 37 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      dsimp [E, n, M, M4]; rw [hsig_n, hsig_M]
    omega

private def checkSmallE_A (q4 start5 b6 b7 b8 b9 b10 L : ℕ) : Bool :=
  let forb := [9]
  let tail5 := start5 * b6 * b7 * b8 * b9 * b10
  allPow 3 (LIMIT / (289 * 19 * q4 * tail5)) (fun p3e s1 =>
    if hasBadDiv forb s1 then true
    else
      allEvenPow17 (LIMIT / (p3e * 19 * q4 * tail5)) (fun p17e s17 =>
        let n2 := p3e * p17e; let s2 := s1 * s17
        if hasBadDiv forb s2 then true
        else
          allPow 19 (LIMIT / (n2 * q4 * tail5)) (fun p19e s19 =>
            let n3 := n2 * p19e; let s3 := s2 * s19
            if hasBadDiv forb s3 then true
            else
              allPow q4 (LIMIT / (n3 * tail5)) (fun pq4e sq4 =>
                let n4 := n3 * pq4e; let s4 := s3 * sq4
                if hasBadDiv forb s4 then true
                else checkP5 L forb n4 s4 start5) 15 q4 (q4 + 1)) 15 19 20) 10 289 307) 45 27 40

private lemma checkSmallE_A3_ok : checkSmallE_A 23 29 31 37 41 43 47 66 = true := by decide +kernel
private lemma checkSmallE_A2_ok : checkSmallE_A 29 31 37 41 43 47 53 63 = true := by decide +kernel

private lemma small_E_A_impossible {q4 start5 b6 b7 b8 b9 b10 L
    e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hq4_pos : 0 < q4) (hstart5_odd : Odd start5) (hstart5_ge : 11 ≤ start5)
    (he1 : 3 ≤ e1) (he2_even : Even e2) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : start5 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (hp6_ge : b6 ≤ p6) (h56 : p5 + 2 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp7_ge : b7 ≤ p7) (h67 : p6 + 2 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : b8 ≤ p8) (h78 : p7 + 2 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_ge : b9 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_ge : b10 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hb6_pos : 0 < b6) (hb7_pos : 0 < b7) (hb8_pos : 0 < b8) (hb9_pos : 0 < b9) (hb10_pos : 0 < b10)
    (hbound : 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (hdef : powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
      2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hab : 2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnd9 : ¬ 9 ∣ (powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9))
    (hok : checkSmallE_A q4 start5 b6 b7 b8 b9 b10 L = true) :
    L ≤ powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  obtain ⟨k2, hk2⟩ : ∃ k2, e2 = 2 * k2 ∧ 1 ≤ k2 := by
    rcases he2_even with ⟨k, hk⟩; exact ⟨k, by omega, by omega⟩
  have he2_2 : 2 ≤ e2 := by omega
  have hpe2 : 289 ≤ 17 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he2_2)
  have hpe3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
  have hpe4 : q4 ≤ q4 ^ e4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hq4_pos he4)
  have hpe5 : start5 ≤ p5 ^ e5 := le_trans hp5_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp5.pos he5))
  have hpe6 : b6 ≤ p6 ^ e6 := le_trans hp6_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp6.pos he6))
  have hpe7 : b7 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp7.pos he7))
  have hpe8 : b8 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp8.pos he8))
  have hpe9 : b9 ≤ p9 ^ e9 := le_trans hp9_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9))
  have hpe10 : b10 ≤ p10 ^ e10 := le_trans hp10_ge (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10))
  set tail5 := start5 * b6 * b7 * b8 * b9 * b10
  have htail5_pos : 0 < tail5 := by dsimp [tail5]; positivity
  have htail5_le : tail5 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe5 hpe6) hpe7) hpe8) hpe9) hpe10
  have hnd : ∀ q ∈ ([9] : List ℕ), ¬ q ∣ (powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by
    intro q hq; simp at hq; subst hq; exact hnd9
  set S := powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  dsimp only [checkSmallE_A] at hok
  have hlim1 : 3 ^ e1 ≤ LIMIT / (289 * 19 * q4 * tail5) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe2 hpe3) hpe4) htail5_le)
      have heq : 3 ^ e1 * (17 ^ e2 * 19 ^ e3 * q4 ^ e4 *
          (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) =
        3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h1 := allPow_sound_3_27 45 e1 he1 hlim1 hok
  have hb1 : hasBadDiv [9] (powSum 3 e1) = false :=
    hasBadDiv_eq_false (rest := powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = powSum 3 e1 * (powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hlim2 : 17 ^ (2 * k2) ≤ LIMIT / (3 ^ e1 * 19 * q4 * tail5) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [← hk2.1]
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 17 ^ e2)
        (Nat.mul_le_mul (Nat.mul_le_mul hpe3 hpe4) htail5_le)
      have heq1 : 17 ^ e2 * (3 ^ e1 * 19 * q4 * tail5) = 3 ^ e1 * 17 ^ e2 * (19 * q4 * tail5) := by ring
      have heq2 : 3 ^ e1 * 17 ^ e2 * (19 ^ e3 * q4 ^ e4 *
          (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) =
        3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h2 := allEvenPow17_sound 10 k2 hk2.2 hlim2 h1
  rw [← hk2.1] at h2
  have hb2 : hasBadDiv [9] (powSum 3 e1 * powSum 17 e2) = false :=
    hasBadDiv_eq_false (rest := powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 17 e2) * (powSum 19 e3 * powSum q4 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hlim3 : 19 ^ e3 ≤ LIMIT / (3 ^ e1 * 17 ^ e2 * q4 * tail5) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 17 ^ e2 * 19 ^ e3) (Nat.mul_le_mul hpe4 htail5_le)
      have heq1 : 19 ^ e3 * (3 ^ e1 * 17 ^ e2 * q4 * tail5) = 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * (q4 * tail5) := by ring
      have heq2 : 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * (q4 ^ e4 *
          (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) =
        3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h3 := allPow_sound_1 (by decide : 0 < 19) 15 e3 he3 hlim3 h2
  have hb3 : hasBadDiv [9] (powSum 3 e1 * powSum 17 e2 * powSum 19 e3) = false :=
    hasBadDiv_eq_false (rest := powSum q4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 17 e2 * powSum 19 e3) *
          (powSum q4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb3] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hlim4 : q4 ^ e4 ≤ LIMIT / (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * tail5) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4) htail5_le
      have heq1 : q4 ^ e4 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * tail5) =
        3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * tail5 := by ring
      have heq2 : 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 *
          (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
        3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
      omega)
  have h4 := allPow_sound_1 hq4_pos 15 e4 he4 hlim4 h3
  have hb4 : hasBadDiv [9] (powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4) = false :=
    hasBadDiv_eq_false (rest := powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
      (fun q hq => by
        have : S = (powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4) *
          (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by dsimp [S]; ring
        exact this ▸ hnd q hq)
  rw [hb4] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  exact checkP5_sound (by positivity) hstart5_odd hstart5_ge hp5 hp5_odd hp5_ge he5
    hp6 hp6_odd h56 he6 hp7 hp7_odd h67 he7 hp8 hp8_odd h78 he8 hp9 hp9_odd h89 he9
    hp10 hp10_odd h910 he10 hbound hdef hab hnd h4

private lemma solve_caseA_gen {q4 start5 b6 b7 b8 b9 b10 L M0 U4 R1 R2 R3 R4
    p5max p6max p7max p8max p9max p10max
    e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hq4 : q4.Prime) (hq4_odd : Odd q4) (hq4_ge : 23 ≤ q4) (hq4_lt_s5 : q4 < start5)
    (hstart5_odd : Odd start5) (hstart5_ge : 29 ≤ start5)
    (hb6_ge : 31 ≤ b6) (hb7_ge : 37 ≤ b7) (hb8_ge : 41 ≤ b8) (hb9_ge : 43 ≤ b9) (hb10_ge : 47 ≤ b10)
    (hL_ge : 1 ≤ L) (hL_le : L ≤ 66) (hM0_eq : M0 = 27 * 17 * 19 * q4)
    (hc14 : Nat.Coprime 3 q4) (hc24 : Nat.Coprime 17 q4) (hc34 : Nat.Coprime 19 q4)
    (hbase : Covers (3 ^ 3 * 17 * 19 * q4) L U4)
    (hrc1 : ResCovers (17 * 19 * q4) 3 R1)
    (hrc2 : ResCovers (3 ^ 3 * 19 * q4) 17 R2)
    (hrc3 : ResCovers (3 ^ 3 * 17 * q4) 19 R3)
    (hrc4 : ResCovers (3 ^ 3 * 17 * 19) q4 R4)
    (hLU1 : 3 * L + R1 ≤ U4) (hLU2 : 17 * L + R2 ≤ U4)
    (hLU3 : 19 * L + R3 ≤ U4) (hLU4 : q4 * L + R4 ≤ U4)
    (hratio : 3 ^ 3 * 17 * 19 * q4 ≤ 2 * U4)
    (hc5 : LIMIT ≤ M0 * (p5max + 1) ^ 6)
    (hc6 : LIMIT ≤ M0 * start5 * (p6max + 1) ^ 5)
    (hc7 : LIMIT ≤ M0 * start5 * b6 * (p7max + 1) ^ 4)
    (hc8 : LIMIT ≤ M0 * start5 * b6 * b7 * (p8max + 1) ^ 3)
    (hc9 : LIMIT ≤ M0 * start5 * b6 * b7 * b8 * (p9max + 1) ^ 2)
    (hc10 : LIMIT ≤ M0 * start5 * b6 * b7 * b8 * b9 * (p10max + 1))
    (hl5 : L * (p5max + 1) ≤ U4 + 1)
    (hl6 : L * (p6max + 1) ≤ U4 * (start5 + 1) + 1)
    (hl7 : L * (p7max + 1) ≤ U4 * (start5 + 1) * (b6 + 1) + 1)
    (hl8 : L * (p8max + 1) ≤ U4 * (start5 + 1) * (b6 + 1) * (b7 + 1) + 1)
    (hl9 : L * (p9max + 1) ≤ U4 * (start5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) + 1)
    (hl10 : L * (p10max + 1) ≤ U4 * (start5 + 1) * (b6 + 1) * (b7 + 1) * (b8 + 1) * (b9 + 1) + 1)
    (hLU4_ge : L ≤ U4)
    (hscan : checkSmallE_A q4 start5 b6 b7 b8 b9 b10 L = true)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : start5 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 < p6) (hp6_ge : b6 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 < p7) (hp7_ge : b7 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 < p8) (hp8_ge : b8 ≤ p8) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 < p9) (hp9_ge : b9 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (h910 : p9 < p10) (hp10_ge : b10 ≤ p10) (he10 : 1 ≤ e10)
    (hbound : 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIMIT)
    (ha : (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Abundant)
    (hprim : ∀ d ∈ (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
      p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Pseudoperfect := by
  have h56' : p5 + 2 ≤ p6 := by rcases hp5_odd with ⟨a, rfl⟩; rcases hp6_odd with ⟨b, rfl⟩; omega
  have h67' : p6 + 2 ≤ p7 := by rcases hp6_odd with ⟨a, rfl⟩; rcases hp7_odd with ⟨b, rfl⟩; omega
  have h78' : p7 + 2 ≤ p8 := by rcases hp7_odd with ⟨a, rfl⟩; rcases hp8_odd with ⟨b, rfl⟩; omega
  have h89' : p8 + 2 ≤ p9 := by rcases hp8_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩; omega
  have h910' : p9 + 2 ≤ p10 := by rcases hp9_odd with ⟨a, rfl⟩; rcases hp10_odd with ⟨b, rfl⟩; omega
  set M4 := 3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4
  set M := M4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set n := M * p10 ^ e10
  have hn0 : n ≠ 0 := by
    have := hq4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos
    have := hp8.pos; have := hp9.pos; have := hp10.pos
    dsimp [n, M, M4]; positivity
  have hM0_pos : 0 < M0 := by rw [hM0_eq]; have := hq4.pos; positivity
  have hM4_ge : M0 ≤ M4 := by
    rw [hM0_eq]
    have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
    have h2 : 17 ≤ 17 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 17) he2)
    have h3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
    have h4 : q4 ≤ q4 ^ e4 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hq4.pos he4)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hcopM4 : ∀ q, q.Prime → start5 ≤ q → M4.Coprime q := fun q hq hqs =>
    ((((cop_p (by decide) hq (by omega)).pow_left e1).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e2)).mul_left
      ((cop_p (by decide) hq (by omega)).pow_left e3)).mul_left
      ((cop_p hq4 hq (by omega)).pow_left e4)
  have hcopM_p10 : M.Coprime p10 :=
    (((((hcopM4 p10 hp10 (by omega)).mul_left ((cop_p hp5 hp10 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp10 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp10 (by omega)).pow_left e7)).mul_left
      ((cop_p hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_p hp9 hp10 (by omega)).pow_left e9)
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 :=
    sigma_prod_9 (by decide) (by decide) (by decide) hq4 hp5 hp6 hp7 hp8 hp9
      (by decide) (by decide) (by omega) (by omega) h56 h67 h78 h89
  have hsig_n : sigma 1 n = sigma 1 M * powSum p10 e10 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p10.pow_right e10), sigma_one_apply_prime_pow hp10]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma ha
  have h5_2 : 2 * sigma 1 n < 5 * n := by
    rw [hsig_n, hsig_M]
    exact upper_5_2 (by decide) (by decide) (by decide) (by decide) hq4 hq4_ge
      hp5 (by omega) hp6 (by omega) hp7 (by omega) hp8 (by omega) hp9 (by omega) hp10 (by omega)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hEL : L ≤ E
  · rcases covers_M4_gen (k1 := 3) (q2 := 17) (q3 := 19) (q4 := q4) (L := L) (U := U4)
      (R1 := R1) (R2 := R2) (R3 := R3) (R4 := R4)
      (by decide) (by decide) hq4 (by decide) (by decide) hc14 (by decide) hc24 hc34
      he1 he2 he3 he4 hbase hrc1 hrc2 hrc3 hrc4 hLU1 hLU2 hLU3 hLU4 hratio with
      ⟨SA4, hcov4, hSA4_ge, hM4_ratio⟩
    rcases lift_tail_6 (M0 := M0) (U4 := U4) (b5 := start5) (b6 := b6) (b7 := b7) (b8 := b8) (b9 := b9)
      (p5max := p5max) (p6max := p6max) (p7max := p7max) (p8max := p8max) (p9max := p9max) (p10max := p10max)
      hL_ge hM0_pos hM4_ge hcov4 hSA4_ge hM4_ratio hcopM4
      hp5 hp5_ge he5 hp6 h56 hp6_ge he6 hp7 h67 hp7_ge he7 hp8 h78 hp8_ge he8
      hp9 h89 hp9_ge he9 hp10 h910 he10 hbound
      hc5 hc6 hc7 hc8 hc9 hc10 hl5 hl6 hl7 hl8 hl9 hl10 hLU4_ge with
      ⟨SA10, hcov10, hn_ratio⟩
    have hn_ratio' : n ≤ 2 * SA10 := hn_ratio
    have hE_le : E ≤ SA10 := by dsimp [E]; omega
    rcases hcov10 E hEL hE_le with ⟨T, hTsub, hTsum⟩
    exact pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum
  · by_contra hnp
    have hE_lt : E < L := Nat.lt_of_not_ge hEL
    have hM4_45747 : 45747 ≤ M4 := by
      have : 45747 ≤ M0 := by rw [hM0_eq]; omega
      omega
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_n, hsig_M]
      exact four_dvd_sigma_10 hM4_45747 he5 he6 he7 he8 he9 he10
        hp5 hp5_odd (by omega) hp6 hp6_odd (by omega) hp7 hp7_odd (by omega)
        hp8 hp8_odd (by omega) hp9 hp9_odd (by omega) hp10 hp10_odd (by omega) hbound
    have hn_odd : Odd n := by
      dsimp [n, M, M4]
      exact (((((((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 17))).mul
        (Odd.pow (by decide : Odd 19))).mul (Odd.pow hq4_odd)).mul
        (Odd.pow hp5_odd)).mul (Odd.pow hp6_odd)).mul (Odd.pow hp7_odd)).mul
        (Odd.pow hp8_odd)).mul (Odd.pow hp9_odd)).mul (Odd.pow hp10_odd)
    have hE_mod4 : E % 4 = 2 := by
      rcases h4sig with ⟨a, ha'⟩; rcases hn_odd with ⟨b, hb'⟩; dsimp [E]; omega
    have h459_dvd : 459 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      rcases h1 with ⟨r1, hr1⟩
      rcases dvd_pow_self 17 (by omega : e2 ≠ 0) with ⟨r2, hr2⟩
      exact ⟨r1 * r2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10,
        by dsimp [n, M, M4]; rw [hr1, hr2]; ring⟩
    have hno_sum : ∀ ds : List ℕ, ds.Nodup → (∀ d ∈ ds, d ∣ 459) → ds.sum ≠ E := by
      intro ds hnd_ds hdvd_ds hsum
      rcases explicit_div_sum hn0 hnd_ds (fun d hd => dvd_trans (hdvd_ds d hd) h459_dvd) with ⟨T, hTsub, hTsum⟩
      exact hnp (pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub (by rw [hTsum, hsum]))
    have hE_ne18 : E ≠ 18 := fun h => hno_sum [1, 17] (by decide) (by decide) (by rw [h]; decide)
    have hE_ne54 : E ≠ 54 := fun h => hno_sum [1, 9, 17, 27] (by decide) (by decide) (by rw [h]; decide)
    have h9_ndvd_E : ¬ 9 ∣ E := by rintro ⟨k, hk⟩; omega
    have h9_dvd_n : 9 ∣ n := dvd_trans (by decide : 9 ∣ 459) h459_dvd
    have h9_ndvd_sig : ¬ 9 ∣ sigma 1 n := by
      intro h9sig
      apply h9_ndvd_E
      rcases h9sig with ⟨a, ha'⟩; rcases h9_dvd_n with ⟨b, hb'⟩
      refine ⟨a - 2 * b, ?_⟩
      have hmul : 9 * (2 * b) = 2 * (9 * b) := by ring
      dsimp [E]; rw [ha', hb', Nat.mul_sub_left_distrib, hmul]
    have he2_even : Even e2 := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      apply h9_ndvd_sig
      rw [hsig_n, hsig_M]
      rcases nine_dvd_powSum_17_of_odd hodd with ⟨r, hr⟩
      exact ⟨powSum 3 e1 * r * powSum 19 e3 * powSum q4 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10, by rw [hr]; ring⟩
    have h9_ndvd_M : ¬ 9 ∣ (powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
      fun hd => h9_ndvd_sig (by rw [hsig_n, hsig_M]; exact dvd_mul_of_dvd_left hd _)
    have hM_def : sigma 1 M < 2 * M := by
      have hM_ne : M ≠ 0 := by
        have := hq4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos; have := hp8.pos; have := hp9.pos
        dsimp [M, M4]; positivity
      have hM_lt : M < n := by
        have : 1 < p10 ^ e10 := by
          have : p10 ≤ p10 ^ e10 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp10.pos he10)
          omega
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM_ne) this
      exact deficient_sigma hM_ne (hprim M (Nat.mem_properDivisors.mpr ⟨dvd_mul_right M _, hM_lt⟩))
    have hdef_exp : powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
        2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      simpa only [M, M4, hsig_M] using hM_def
    have hab_exp : 2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
          p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
        powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
      simpa only [n, M, M4, hsig_n, hsig_M] using hab_n
    have hgeL := small_E_A_impossible hq4.pos hstart5_odd (by omega)
      he1 he2_even he2 he3 he4 hp5 hp5_odd hp5_ge he5 hp6 hp6_odd hp6_ge h56' he6
      hp7 hp7_odd hp7_ge h67' he7 hp8 hp8_odd hp8_ge h78' he8 hp9 hp9_odd hp9_ge h89' he9
      hp10 hp10_odd hp10_ge h910' he10 (by omega) (by omega) (by omega) (by omega) (by omega)
      hbound hdef_exp hab_exp h9_ndvd_M hscan
    have hE_eq : E = powSum 3 e1 * powSum 17 e2 * powSum 19 e3 * powSum q4 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
      2 * (3 ^ e1 * 17 ^ e2 * 19 ^ e3 * q4 ^ e4 * p5 ^ e5 * p6 ^ e6 *
        p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
      dsimp [E, n, M, M4]; rw [hsig_n, hsig_M]
    omega

/- ### Part 7: Top-level 10-prime connective and OMA.solution -/

private lemma ys_foldr_ok : ∀ (ys : List (ℕ × ℕ)) (next : ℕ),
    (∀ x ∈ ys, next ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next
  | [], _, _, _ => trivial
  | x :: rest, next, hmem, hpw => by
    rw [List.pairwise_cons] at hpw
    have hx := hmem x (by simp)
    refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, ?_⟩
    apply ys_foldr_ok rest (x.1 + 2) _ hpw.2
    intro y hy
    have hy0 := hmem y (by simp [hy])
    have hxy : x.1 < y.1 := hpw.1 y hy
    have hstep : x.1 + 2 ≤ y.1 := by
      rcases hx.2.2.2.1 with ⟨a, ha⟩; rcases hy0.2.2.2.1 with ⟨b, hb⟩; omega
    exact ⟨hstep, hy0.2.1, hy0.2.2.1, hy0.2.2.2.1, hy0.2.2.2.2⟩

private lemma prime_ge_of_gt {p a b : ℕ} (hp : p.Prime) (ha : a < p)
    (hno : ∀ r < b, a < r → ¬ r.Prime) : b ≤ p := by
  by_contra hlt; push Not at hlt
  exact hno p hlt ha hp

private lemma prod_map_10 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ × ℕ) :
    (([a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).map fun (p, e) => p ^ e).prod =
    a1.1 ^ a1.2 * a2.1 ^ a2.2 * a3.1 ^ a3.2 * a4.1 ^ a4.2 * a5.1 ^ a5.2 *
      a6.1 ^ a6.2 * a7.1 ^ a7.2 * a8.1 ^ a8.2 * a9.1 ^ a9.2 * a10.1 ^ a10.2 := by
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring

private lemma main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1]
  intro ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ n hbound hodd ha hprim h3 hcard h9 _h3_14 hn5 hn7
  have hn0 : n ≠ 0 := by rintro rfl; rw [Nat.Abundant] at ha; simp at ha
  have hp3 : Nat.Prime 3 := by decide
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have he1_lo : 2 ≤ n.factorization 3 := by
    have h := (hp3.pow_dvd_iff_le_factorization hn0).mp (by simpa using h9 : 3 ^ 2 ∣ n)
    exact h
  set rem := n.primeFactors \ {3}
  have hrem_card : rem.card = 9 := by
    have hsub : ({3} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr h3_mem
    have h1 : rem.card = n.primeFactors.card - ({3} : Finset ℕ).card := by
      dsimp [rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h2 : ({3} : Finset ℕ).card = 1 := by decide
    omega
  set ps := rem.sort (· ≤ ·)
  have hps_len : ps.length = 9 := by rw [Finset.length_sort, hrem_card]
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort rem)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 3 := by
    intro p hp
    have hrm := Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hp)
    exact ⟨Nat.prime_of_mem_primeFactors hrm.1, Nat.dvd_of_mem_primeFactors hrm.1,
      by simpa using hrm.2⟩
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10, hps_eq⟩ :
      ∃ p2 p3 p4 p5 p6 p7 p8 p9 p10, ps = [p2, p3, p4, p5, p6, p7, p8, p9, p10] := by
    rcases ps with _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10, rfl⟩
  rw [hps_eq] at hps_pw hps_mem
  have hm2 := hps_mem p2 (by simp)
  have hm3 := hps_mem p3 (by simp)
  have hm4 := hps_mem p4 (by simp)
  have hm5 := hps_mem p5 (by simp)
  have hm6 := hps_mem p6 (by simp)
  have hm7 := hps_mem p7 (by simp)
  have hm8 := hps_mem p8 (by simp)
  have hm9 := hps_mem p9 (by simp)
  have hm10 := hps_mem p10 (by simp)
  have hlt23 : p2 < p3 := (List.pairwise_cons.mp hps_pw).1 p3 (by simp)
  have hpw3 := (List.pairwise_cons.mp hps_pw).2
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp hpw3).1 p4 (by simp)
  have hpw4 := (List.pairwise_cons.mp hpw3).2
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp hpw4).1 p5 (by simp)
  have hpw5 := (List.pairwise_cons.mp hpw4).2
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp hpw5).1 p6 (by simp)
  have hpw6 := (List.pairwise_cons.mp hpw5).2
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp hpw6).1 p7 (by simp)
  have hpw7 := (List.pairwise_cons.mp hpw6).2
  have hlt78 : p7 < p8 := (List.pairwise_cons.mp hpw7).1 p8 (by simp)
  have hpw8 := (List.pairwise_cons.mp hpw7).2
  have hlt89 : p8 < p9 := (List.pairwise_cons.mp hpw8).1 p9 (by simp)
  have hpw9 := (List.pairwise_cons.mp hpw8).2
  have hlt910 : p9 < p10 := (List.pairwise_cons.mp hpw9).1 p10 (by simp)
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ n → Odd p := by
    intro p hp hdvd
    apply hp.odd_of_ne_two
    rintro rfl
    rcases hodd with ⟨k, hk⟩; rcases hdvd with ⟨m, hm⟩; omega
  have ho2 := hodd_p hm2.1 hm2.2.1
  have ho3 := hodd_p hm3.1 hm3.2.1
  have ho4 := hodd_p hm4.1 hm4.2.1
  have ho5 := hodd_p hm5.1 hm5.2.1
  have ho6 := hodd_p hm6.1 hm6.2.1
  have ho7 := hodd_p hm7.1 hm7.2.1
  have ho8 := hodd_p hm8.1 hm8.2.1
  have ho9 := hodd_p hm9.1 hm9.2.1
  have ho10 := hodd_p hm10.1 hm10.2.1
  have hp2_ge11 : 11 ≤ p2 := by
    have hne2 : p2 ≠ 2 := by rintro rfl; rcases ho2 with ⟨k, hk⟩; omega
    have hne3 : p2 ≠ 3 := hm2.2.2
    have hne5 : p2 ≠ 5 := by rintro rfl; exact hn5 hm2.2.1
    have hne7 : p2 ≠ 7 := by rintro rfl; exact hn7 hm2.2.1
    have hpr := hm2.1
    by_contra hlt; push Not at hlt
    interval_cases p2 <;> norm_num at hpr <;> contradiction
  set e1 := n.factorization 3
  set e2 := n.factorization p2
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  set e9 := n.factorization p9
  set e10 := n.factorization p10
  have he2 : 1 ≤ e2 := hm2.1.factorization_pos_of_dvd hn0 hm2.2.1
  have he3 : 1 ≤ e3 := hm3.1.factorization_pos_of_dvd hn0 hm3.2.1
  have he4 : 1 ≤ e4 := hm4.1.factorization_pos_of_dvd hn0 hm4.2.1
  have he5 : 1 ≤ e5 := hm5.1.factorization_pos_of_dvd hn0 hm5.2.1
  have he6 : 1 ≤ e6 := hm6.1.factorization_pos_of_dvd hn0 hm6.2.1
  have he7 : 1 ≤ e7 := hm7.1.factorization_pos_of_dvd hn0 hm7.2.1
  have he8 : 1 ≤ e8 := hm8.1.factorization_pos_of_dvd hn0 hm8.2.1
  have he9 : 1 ≤ e9 := hm9.1.factorization_pos_of_dvd hn0 hm9.2.1
  have he10 : 1 ≤ e10 := hm10.1.factorization_pos_of_dvd hn0 hm10.2.1
  have hpf_eq : n.primeFactors = {3, p2, p3, p4, p5, p6, p7, p8, p9, p10} := by
    ext q
    have hrem_mem : q ∈ rem ↔ q ∈ ps := (Finset.mem_sort (· ≤ ·)).symm
    rw [hps_eq] at hrem_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      by_cases hq3 : q = 3
      · exact Or.inl hq3
      · have hqr : q ∈ rem := Finset.mem_sdiff.mpr ⟨hq, by simp [hq3]⟩
        have hqp := hrem_mem.mp hqr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
        rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · intro hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3_mem
      · exact Nat.mem_primeFactors.mpr ⟨hm2.1, hm2.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm3.1, hm3.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm4.1, hm4.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm5.1, hm5.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm6.1, hm6.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm7.1, hm7.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm8.1, hm8.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm9.1, hm9.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm10.1, hm10.2.1, hn0⟩
  have hn_eq : n = 3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hprod
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hprod
    calc n = 3 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 *
          (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * (p9 ^ e9 * p10 ^ e10)))))))) := hprod.symm
      _ = 3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
          p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
  have hsig_n : sigma 1 n =
      powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    rw [hn_eq]
    have hcop10 : (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Coprime (p10 ^ e10) :=
      (((((((((cop_p hp3 hm10.1 (by omega)).pow_left e1).mul_left ((cop_p hm2.1 hm10.1 (by omega)).pow_left e2)).mul_left
        ((cop_p hm3.1 hm10.1 (by omega)).pow_left e3)).mul_left ((cop_p hm4.1 hm10.1 (by omega)).pow_left e4)).mul_left
        ((cop_p hm5.1 hm10.1 (by omega)).pow_left e5)).mul_left ((cop_p hm6.1 hm10.1 (by omega)).pow_left e6)).mul_left
        ((cop_p hm7.1 hm10.1 (by omega)).pow_left e7)).mul_left ((cop_p hm8.1 hm10.1 (by omega)).pow_left e8) |>.mul_left
        ((cop_p hm9.1 hm10.1 (by omega)).pow_left e9)).pow_right e10
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime hcop10,
      sigma_prod_9 hp3 hm2.1 hm3.1 hm4.1 hm5.1 hm6.1 hm7.1 hm8.1 hm9.1
        (by omega) hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89,
      sigma_one_apply_prime_pow hm10.1]
  have hab_exp : 2 * (3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
      p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
      powSum 3 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
    have h := abundant_sigma ha
    rwa [hsig_n, hn_eq] at h
  have hp2_p := hm2.1; have hp3_p := hm3.1; have hp4_p := hm4.1; have hp5_p := hm5.1
  have hp6_p := hm6.1; have hp7_p := hm7.1; have hp8_p := hm8.1; have hp9_p := hm9.1; have hp10_p := hm10.1
  rw [hn_eq] at hbound ha hprim ⊢
  clear hsig_n hn_eq hpf_eq hodd_p hps_pw hps_mem hps_eq hps_len hrem_card h3_mem h3 hcard h9 hn5 hn7 hodd hn0 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10
  set allPairs : List (ℕ × ℕ) :=
    [(3, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
  have hall_prime : ∀ x ∈ allPairs, x.1.Prime := by
    intro x hx; simp only [allPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hall_pw : allPairs.Pairwise (fun x y => x.1 < y.1) := by
    simp only [allPairs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true, forall_eq_or_imp, forall_eq]
    omega
  have hprod_all : (allPairs.map fun (p, e) => p ^ e).prod =
      3 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 *
        p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 :=
    prod_map_10 _ _ _ _ _ _ _ _ _ _
  -- Helper to dispatch any prefix/suffix split of allPairs to a `closes` hypothesis
  by_cases hp2_11 : p2 = 11
  · by_contra hnp
    subst hp2_11
    have hp3_13 : 13 ≤ p3 := prime_ge_of_gt hp3_p hlt23 (by decide)
    have hsplit : [(3, e1), (11, e2)] ++ [(p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
    apply hc1 [(3, e1), (11, e2)] [(p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
    · refine ⟨?_, ?_, rfl⟩
      · exact List.Forall₂.cons ⟨hp3, rfl, he1_lo, by simp⟩
          (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩ List.Forall₂.nil)
      · apply ys_foldr_ok
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
        · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
    · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
    · rw [hsplit, hprod_all]; exact hbound
    · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
    · rw [hsplit, hprod_all]; exact hprim
  · have hp2_ge13 : 13 ≤ p2 := prime_ge_of_gt hp2_p (by omega : 11 < p2) (by decide)
    by_cases hp2_13 : p2 = 13
    · subst hp2_13
      have hp3_ge17 : 17 ≤ p3 := prime_ge_of_gt hp3_p hlt23 (by decide)
      by_cases hp3_17 : p3 = 17
      · subst hp3_17
        have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt hp4_p hlt34 (by decide)
        by_cases hp4_19 : p4 = 19
        · by_contra hnp
          subst hp4_19
          have hp5_21 : 21 ≤ p5 := prime_ge_of_gt hp5_p hlt45 (by decide)
          have hsplit : [(3, e1), (13, e2), (17, e3), (19, e4)] ++ [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
          apply hc3 [(3, e1), (13, e2), (17, e3), (19, e4)] [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
          · refine ⟨?_, ?_, rfl⟩
            · exact List.Forall₂.cons ⟨hp3, rfl, he1_lo, by simp⟩
                (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩
                  (List.Forall₂.cons ⟨hp3_p, rfl, he3, by simp⟩
                    (List.Forall₂.cons ⟨hp4_p, rfl, he4, by simp⟩ List.Forall₂.nil)))
            · apply ys_foldr_ok
              · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
              · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
          · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
          · rw [hsplit, hprod_all]; exact hbound
          · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
          · rw [hsplit, hprod_all]; exact hprim
        · have hp4_ge23 : 23 ≤ p4 := prime_ge_of_gt hp4_p (by omega : 19 < p4) (by decide)
          by_cases hp4_23 : p4 = 23
          · subst hp4_23
            have hp5_ge29 : 29 ≤ p5 := prime_ge_of_gt hp5_p hlt45 (by decide)
            by_cases he1_2 : e1 = 2
            · rw [he1_2] at hbound ha ⊢
              exact solve_caseB hp5_p ho5 hp5_ge29 he5 hp6_p ho6 hlt56 he6 hp7_p ho7 hlt67 he7
                hp8_p ho8 hlt78 he8 hp9_p ho9 hlt89 he9 hp10_p ho10 hlt910 he10
                he2 he3 he4 hbound ha
            · have he1_3 : 3 ≤ e1 := by omega
              by_cases hp5_29 : p5 = 29
              · by_contra hnp
                subst hp5_29
                have hp6_31 : 31 ≤ p6 := prime_ge_of_gt hp6_p hlt56 (by decide)
                have hsplit : [(3, e1), (13, e2), (17, e3), (23, e4), (29, e5)] ++ [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
                apply hc5 [(3, e1), (13, e2), (17, e3), (23, e4), (29, e5)] [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
                · refine ⟨?_, ?_, rfl⟩
                  · exact List.Forall₂.cons ⟨hp3, rfl, he1_3, by simp⟩
                      (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩
                        (List.Forall₂.cons ⟨hp3_p, rfl, he3, by simp⟩
                          (List.Forall₂.cons ⟨hp4_p, rfl, he4, by simp⟩
                            (List.Forall₂.cons ⟨hp5_p, rfl, he5, by simp⟩ List.Forall₂.nil))))
                  · apply ys_foldr_ok
                    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
                        exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
                    · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
                · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
                · rw [hsplit, hprod_all]; exact hbound
                · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
                · rw [hsplit, hprod_all]; exact hprim
              · have hp5_ge31 : 31 ≤ p5 := prime_ge_of_gt hp5_p (by omega : 29 < p5) (by decide)
                by_cases hp5_31 : p5 = 31
                · subst hp5_31
                  have hp6_ge37 : 37 ≤ p6 := prime_ge_of_gt hp6_p hlt56 (by decide)
                  by_cases hp6_37 : p6 = 37
                  · subst hp6_37
                    have hp7_41 : 41 ≤ p7 := prime_ge_of_gt hp7_p hlt67 (by decide)
                    exact solve_caseC he1_3 he2 he3 he4 he5 he6 hp7_p ho7 hp7_41 he7
                      hp8_p ho8 hlt78 he8 hp9_p ho9 hlt89 he9 hp10_p ho10 hlt910 he10
                      hbound ha hprim
                  · by_contra hnp
                    have hp6_39 : 39 ≤ p6 := prime_ge_of_gt hp6_p (by omega : 37 < p6) (by decide)
                    have hsplit : [(3, e1), (13, e2), (17, e3), (23, e4), (31, e5)] ++ [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
                    apply hc7 [(3, e1), (13, e2), (17, e3), (23, e4), (31, e5)] [(p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
                    · refine ⟨?_, ?_, rfl⟩
                      · exact List.Forall₂.cons ⟨hp3, rfl, he1_3, by simp⟩
                          (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩
                            (List.Forall₂.cons ⟨hp3_p, rfl, he3, by simp⟩
                              (List.Forall₂.cons ⟨hp4_p, rfl, he4, by simp⟩
                                (List.Forall₂.cons ⟨hp5_p, rfl, he5, by simp⟩ List.Forall₂.nil))))
                      · apply ys_foldr_ok
                        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
                            exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
                        · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
                    · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
                    · rw [hsplit, hprod_all]; exact hbound
                    · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
                    · rw [hsplit, hprod_all]; exact hprim
                · by_contra hnp
                  have hp5_33 : 33 ≤ p5 := prime_ge_of_gt hp5_p (by omega : 31 < p5) (by decide)
                  have hsplit : [(3, e1), (13, e2), (17, e3), (23, e4)] ++ [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
                  apply hc6 [(3, e1), (13, e2), (17, e3), (23, e4)] [(p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
                  · refine ⟨?_, ?_, rfl⟩
                    · exact List.Forall₂.cons ⟨hp3, rfl, he1_3, by simp⟩
                        (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩
                          (List.Forall₂.cons ⟨hp3_p, rfl, he3, by simp⟩
                            (List.Forall₂.cons ⟨hp4_p, rfl, he4, by simp⟩ List.Forall₂.nil)))
                    · apply ys_foldr_ok
                      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                          exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
                      · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
                  · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
                  · rw [hsplit, hprod_all]; exact hbound
                  · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
                  · rw [hsplit, hprod_all]; exact hprim
          · by_contra hnp
            have hp4_25 : 25 ≤ p4 := prime_ge_of_gt hp4_p (by omega : 23 < p4) (by decide)
            have hsplit : [(3, e1), (13, e2), (17, e3)] ++ [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
            apply hc4 [(3, e1), (13, e2), (17, e3)] [(p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
            · refine ⟨?_, ?_, rfl⟩
              · exact List.Forall₂.cons ⟨hp3, rfl, he1_lo, by simp⟩
                  (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩
                    (List.Forall₂.cons ⟨hp3_p, rfl, he3, by simp⟩ List.Forall₂.nil))
              · apply ys_foldr_ok
                · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
                · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
            · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
            · rw [hsplit, hprod_all]; exact hbound
            · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
            · rw [hsplit, hprod_all]; exact hprim
      · by_contra hnp
        have hp3_19 : 19 ≤ p3 := prime_ge_of_gt hp3_p (by omega : 17 < p3) (by decide)
        have hsplit : [(3, e1), (13, e2)] ++ [(p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)] = allPairs := rfl
        apply hc2 [(3, e1), (13, e2)] [(p3, e3), (p4, e4), (p5, e5), (p6, e6), (p7, e7), (p8, e8), (p9, e9), (p10, e10)]
        · refine ⟨?_, ?_, rfl⟩
          · exact List.Forall₂.cons ⟨hp3, rfl, he1_lo, by simp⟩
              (List.Forall₂.cons ⟨hp2_p, rfl, he2, by simp⟩ List.Forall₂.nil)
          · apply ys_foldr_ok
            · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact ⟨by omega, by omega, by assumption, by assumption, by omega⟩
            · exact (List.pairwise_append.mp (hsplit ▸ hall_pw)).2.1
        · rw [hsplit]; exact ⟨hall_prime, hall_pw⟩
        · rw [hsplit, hprod_all]; exact hbound
        · rw [hsplit, hprod_all]; exact ⟨ha, hnp⟩
        · rw [hsplit, hprod_all]; exact hprim
    · have hp2_ge17 : 17 ≤ p2 := prime_ge_of_gt hp2_p (by omega : 13 < p2) (by decide)
      by_cases hp2_17 : p2 = 17
      · subst hp2_17
        by_cases he1_2 : e1 = 2
        · exfalso; rw [he1_2] at hab_exp
          exact elim_e1_eq2_p2_ge17 hp2_p hp3_p hp4_p hp5_p hp6_p hp7_p hp8_p hp9_p hp10_p
            (le_refl 17) hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89 hlt910 hab_exp
        · have he1_3 : 3 ≤ e1 := by omega
          have hp3_ge19 : 19 ≤ p3 := prime_ge_of_gt hp3_p hlt23 (by decide)
          by_cases hp3_19 : p3 = 19
          · subst hp3_19
            have hp4_ge23 : 23 ≤ p4 := prime_ge_of_gt hp4_p hlt34 (by decide)
            by_cases hp4_23 : p4 = 23
            · subst hp4_23
              have hp5_29 : 29 ≤ p5 := prime_ge_of_gt hp5_p hlt45 (by decide)
              have hp6_31 : 31 ≤ p6 := prime_ge_of_gt hp6_p (by omega : 29 < p6) (by decide)
              have hp7_37 : 37 ≤ p7 := prime_ge_of_gt hp7_p (by omega : 31 < p7) (by decide)
              have hp8_41 : 41 ≤ p8 := prime_ge_of_gt hp8_p (by omega : 37 < p8) (by decide)
              have hp9_43 : 43 ≤ p9 := prime_ge_of_gt hp9_p (by omega : 41 < p9) (by decide)
              have hp10_47 : 47 ≤ p10 := prime_ge_of_gt hp10_p (by omega : 43 < p10) (by decide)
              exact solve_caseA_gen (q4 := 23) (start5 := 29) (b6 := 31) (b7 := 37) (b8 := 41) (b9 := 43) (b10 := 47)
                (L := 66) (M0 := 200583) (U4 := 144951) (R1 := 17) (R2 := 42) (R3 := 53) (R4 := 61)
                (p5max := 413) (p6max := 703) (p7max := 1534) (p8max := 5311) (p9max := 60461) (p10max := 85014332)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide)
                base_covers_200583 resCovers_A3_3 resCovers_A3_17 resCovers_A3_19 resCovers_A3_23
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                checkSmallE_A3_ok
                he1_3 he2 he3 he4 hp5_p ho5 hp5_29 he5 hp6_p ho6 hlt56 hp6_31 he6
                hp7_p ho7 hlt67 hp7_37 he7 hp8_p ho8 hlt78 hp8_41 he8
                hp9_p ho9 hlt89 hp9_43 he9 hp10_p ho10 hlt910 hp10_47 he10
                hbound ha hprim
            · have hp4_ge29 : 29 ≤ p4 := prime_ge_of_gt hp4_p (by omega : 23 < p4) (by decide)
              by_cases hp4_29 : p4 = 29
              · subst hp4_29
                have hp5_31 : 31 ≤ p5 := prime_ge_of_gt hp5_p hlt45 (by decide)
                have hp6_37 : 37 ≤ p6 := prime_ge_of_gt hp6_p (by omega : 31 < p6) (by decide)
                have hp7_41 : 41 ≤ p7 := prime_ge_of_gt hp7_p (by omega : 37 < p7) (by decide)
                have hp8_43 : 43 ≤ p8 := prime_ge_of_gt hp8_p (by omega : 41 < p8) (by decide)
                have hp9_47 : 47 ≤ p9 := prime_ge_of_gt hp9_p (by omega : 43 < p9) (by decide)
                have hp10_53 : 53 ≤ p10 := prime_ge_of_gt hp10_p (by omega : 47 < p10) (by decide)
                exact solve_caseA_gen (q4 := 29) (start5 := 31) (b6 := 37) (b7 := 41) (b8 := 43) (b9 := 47) (b10 := 53)
                  (L := 63) (M0 := 252909) (U4 := 179028) (R1 := 17) (R2 := 42) (R3 := 81) (R4 := 72)
                  (p5max := 397) (p6max := 662) (p7max := 1362) (p8max := 4380) (p9max := 44219) (p10max := 41602758)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)
                  base_covers_252909 resCovers_A2_3 resCovers_A2_17 resCovers_A2_19 resCovers_A2_29
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  checkSmallE_A2_ok
                  he1_3 he2 he3 he4 hp5_p ho5 hp5_31 he5 hp6_p ho6 hlt56 hp6_37 he6
                  hp7_p ho7 hlt67 hp7_41 he7 hp8_p ho8 hlt78 hp8_43 he8
                  hp9_p ho9 hlt89 hp9_47 he9 hp10_p ho10 hlt910 hp10_53 he10
                  hbound ha hprim
              · exfalso
                have hp4_ge31 : 31 ≤ p4 := prime_ge_of_gt hp4_p (by omega : 29 < p4) (by decide)
                exact elim_p2_17_p3_19_p4_ge31 hp4_p hp5_p hp6_p hp7_p hp8_p hp9_p hp10_p
                  hp4_ge31 hlt45 hlt56 hlt67 hlt78 hlt89 hlt910 hab_exp
          · exfalso
            have hp3_ge23 : 23 ≤ p3 := prime_ge_of_gt hp3_p (by omega : 19 < p3) (by decide)
            exact elim_p2_17_p3_ge23 hp3_p hp4_p hp5_p hp6_p hp7_p hp8_p hp9_p hp10_p
              he1_3 he2 he3 he4 he5 he6 he7 he8 he9 he10
              hp3_ge23 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89 hlt910 hbound hab_exp
      · exfalso
        have hp2_ge19 : 19 ≤ p2 := prime_ge_of_gt hp2_p (by omega : 17 < p2) (by decide)
        exact elim_p2_ge19 hp2_p hp3_p hp4_p hp5_p hp6_p hp7_p hp8_p hp9_p hp10_p
          hp2_ge19 hlt23 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89 hlt910 hab_exp

end Erdos470Connective10p

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Erdos470Connective10p.main_solution
