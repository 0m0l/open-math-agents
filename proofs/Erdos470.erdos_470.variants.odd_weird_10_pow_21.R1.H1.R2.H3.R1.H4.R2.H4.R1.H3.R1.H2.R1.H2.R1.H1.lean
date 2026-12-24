import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of H1 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H2.R1.H2.R1`.

Given `hclose : closes [(3,3,false),(13,1,false),(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 33 3 (10^21)`,
we prove that every odd primitive abundant `n < 10^21` with `9` distinct prime factors, `3 | n`,
`13 | n`, `2 <= v_3(n) < 22`, and `5, 7, 11, 17` not dividing `n` is pseudoperfect:
1. `v_3(n) = 2` is impossible by abundancy.
2. When `(p3, p4, p5, p6) = (19, 23, 29, 31)`, `hclose` closes `n` directly.
3. Case A (`23 <= p3`): abundancy forces `(p3..p9) = (23, 29, 31, 37, 41, 43, 47)`, `e1 >= 5`,
   `e2 >= 2`, `e3 >= 2`, and a 64-case parity check (`caseA_64_ok`) rules out all exponent tuples
   below `10^21`.
4. Case B (`p3 = 19`, `29 <= p4`): abundancy forces `p4 = 29`, `p5 = 31`, `p8 <= 59`.
   Proper divisors of `3^3 * 13 * 19 * 29 = 193401` cover `[35, 142564]` (verified by an O(1)
   bitmask check), lifted via `mul_lift_iter` and `lift_prime_pow` to cover all `E >= 35`.
   Values `E < 35` are eliminated by `checkSmallE_B_ok`.
5. Case CD (`p3 = 19`, `p4 = 23`, `not (p5 = 29 and p6 = 31)`): abundancy forces `p8 <= 89`.
   Proper divisors of `3^3 * 13 * 19 * 23 = 153387` cover `[39, 115374]` (verified by an O(1)
   bitmask check), lifted via `mul_lift_iter` and `lift_prime_pow` to cover all `E >= 39`.
   Values `E < 39` are eliminated by `checkSmallE_CD_ok`.
-/

namespace Erdos470Branch3x13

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

private lemma upper_ratio_9 {p1 p2 p3 p4 p5 p6 p7 p8 p9 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℕ}
    (e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hq1_2 : 2 ≤ q1) (hq1 : q1 ≤ p1) (hq2_2 : 2 ≤ q2) (hq2 : q2 ≤ p2)
    (hq3_2 : 2 ≤ q3) (hq3 : q3 ≤ p3) (hq4_2 : 2 ≤ q4) (hq4 : q4 ≤ p4)
    (hq5_2 : 2 ≤ q5) (hq5 : q5 ≤ p5) (hq6_2 : 2 ≤ q6) (hq6 : q6 ≤ p6)
    (hq7_2 : 2 ≤ q7) (hq7 : q7 ≤ p7) (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9) :
    powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 *
      ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)) ≤
    (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) *
      (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9) := by
  have r1 := powSum_ratio_le (e := e1) hp1 hq1_2 hq1
  have r2 := powSum_ratio_le (e := e2) hp2 hq2_2 hq2
  have r3 := powSum_ratio_le (e := e3) hp3 hq3_2 hq3
  have r4 := powSum_ratio_le (e := e4) hp4 hq4_2 hq4
  have r5 := powSum_ratio_le (e := e5) hp5 hq5_2 hq5
  have r6 := powSum_ratio_le (e := e6) hp6 hq6_2 hq6
  have r7 := powSum_ratio_le (e := e7) hp7 hq7_2 hq7
  have r8 := powSum_ratio_le (e := e8) hp8 hq8_2 hq8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9_2 hq9
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4) r5) r6) r7) r8) r9
  have hL : powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 *
      ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)) =
    powSum p1 e1 * (q1 - 1) * (powSum p2 e2 * (q2 - 1)) * (powSum p3 e3 * (q3 - 1)) *
      (powSum p4 e4 * (q4 - 1)) * (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) *
      (powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) := by ring
  have hR : p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 *
      (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9) =
    p1 ^ e1 * q1 * (p2 ^ e2 * q2) * (p3 ^ e3 * q3) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) *
      (p6 ^ e6 * q6) * (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) := by ring
  rw [hL, hR]; exact hmul

private lemma abundant_contra_9 {p1 p2 p3 p4 p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9
    q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hq1_2 : 2 ≤ q1) (hq1 : q1 ≤ p1) (hq2_2 : 2 ≤ q2) (hq2 : q2 ≤ p2)
    (hq3_2 : 2 ≤ q3) (hq3 : q3 ≤ p3) (hq4_2 : 2 ≤ q4) (hq4 : q4 ≤ p4)
    (hq5_2 : 2 ≤ q5) (hq5 : q5 ≤ p5) (hq6_2 : 2 ≤ q6) (hq6 : q6 ≤ p6)
    (hq7_2 : 2 ≤ q7) (hq7 : q7 ≤ p7) (hq8_2 : 2 ≤ q8) (hq8 : q8 ≤ p8)
    (hq9_2 : 2 ≤ q9) (hq9 : q9 ≤ p9)
    (hab : 2 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hfail : q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 ≤
      2 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1))) :
    False := by
  have hup := upper_ratio_9 e1 e2 e3 e4 e5 e6 e7 e8 e9 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9
    hq1_2 hq1 hq2_2 hq2 hq3_2 hq3 hq4_2 hq4 hq5_2 hq5 hq6_2 hq6 hq7_2 hq7 hq8_2 hq8 hq9_2 hq9
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
  set S := powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9
  set D := (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1)
  set Q := q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9
  have hDpos : 0 < D := by
    dsimp [D]
    repeat (apply Nat.mul_pos)
    all_goals omega
  have h1 : 2 * N * D < S * D := Nat.mul_lt_mul_of_pos_right hab hDpos
  have h2 : N * Q ≤ N * (2 * D) := Nat.mul_le_mul_left N hfail
  have h3 : N * (2 * D) = 2 * N * D := by ring
  omega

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

private lemma sigma_prod_8 {p1 p2 p3 p4 p5 p6 p7 p8 e1 e2 e3 e4 e5 e6 e7 e8 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) =
    powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 := by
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
  rw [hm.map_mul_of_coprime c8, hm.map_mul_of_coprime c7, hm.map_mul_of_coprime c6,
    hm.map_mul_of_coprime c5, hm.map_mul_of_coprime c4, hm.map_mul_of_coprime c3,
    hm.map_mul_of_coprime c12,
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2, sigma_one_apply_prime_pow hp3,
    sigma_one_apply_prime_pow hp4, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
    sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8]

/- ### Part 2: Prime-gap helpers -/

private lemma prime_ge_23 {p : ℕ} (hp : p.Prime) (h : 19 < p) : 23 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_29 {p : ℕ} (hp : p.Prime) (h : 23 < p) : 29 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_31 {p : ℕ} (hp : p.Prime) (h : 29 < p) : 31 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p; norm_num at hp

private lemma prime_ge_37 {p : ℕ} (hp : p.Prime) (h : 31 < p) : 37 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 37 < p) : 41 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_43 {p : ℕ} (hp : p.Prime) (h : 41 < p) : 43 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p; norm_num at hp

private lemma prime_ge_47 {p : ℕ} (hp : p.Prime) (h : 43 < p) : 47 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge_53 {p : ℕ} (hp : p.Prime) (h : 47 < p) : 53 ≤ p := by
  by_contra hlt; push Not at hlt; interval_cases p <;> norm_num at hp

private lemma odd_prime_ge_add2 {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩; omega

/- ### Part 3: Bitmask subset sums, base covers, and ResCovers -/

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

private def divs153387 : List ℕ :=
  [1, 3, 9, 13, 19, 23, 27, 39, 57, 69, 117, 171, 207, 247, 299, 351,
   437, 513, 621, 741, 897, 1311, 2223, 2691, 3933, 5681, 6669, 8073,
   11799, 17043, 51129]

private lemma divs153387_nodup : divs153387.Nodup := by decide
private lemma divs153387_dvd : ∀ d ∈ divs153387, d ∣ 153387 := by decide

private def checkBase153387 : Bool :=
  let b := ssBits divs153387
  let W := 115374 - 39 + 1
  let mask := (1 <<< W) - 1
  ((b >>> 39) &&& mask) == mask

private lemma checkBase153387_ok : checkBase153387 = true := by decide +kernel

private lemma base_covers_153387 : Covers 153387 39 115374 := by
  set W := 115374 - 39 + 1
  have hmask : ((ssBits divs153387 >>> 39) &&& ((1 <<< W) - 1)) = (1 <<< W) - 1 := by
    have h := checkBase153387_ok
    unfold checkBase153387 at h
    exact beq_iff_eq.mp h
  intro t hlo hhi
  have hlt : t - 39 < W := by dsimp [W]; omega
  have h1 : ((1 <<< W) - 1).testBit (t - 39) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have h2 : (((ssBits divs153387 >>> 39) &&& ((1 <<< W) - 1)).testBit (t - 39)) = true := by
    rw [hmask]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h2
  have ht : (ssBits divs153387).testBit t = true := by
    have heq : 39 + (t - 39) = t := by omega
    rw [heq] at h2
    exact h2.1
  rcases ssBits_sound divs153387 divs153387_nodup t ht with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs153387_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

private def divs193401 : List ℕ :=
  [1, 3, 9, 13, 19, 27, 29, 39, 57, 87, 117, 171, 247, 261, 351, 377,
   513, 551, 741, 783, 1131, 1653, 2223, 3393, 4959, 6669, 7163, 10179,
   14877, 21489, 64467]

private lemma divs193401_nodup : divs193401.Nodup := by decide
private lemma divs193401_dvd : ∀ d ∈ divs193401, d ∣ 193401 := by decide

private def checkBase193401 : Bool :=
  let b := ssBits divs193401
  let W := 142564 - 35 + 1
  let mask := (1 <<< W) - 1
  ((b >>> 35) &&& mask) == mask

private lemma checkBase193401_ok : checkBase193401 = true := by decide +kernel

private lemma base_covers_193401 : Covers 193401 35 142564 := by
  set W := 142564 - 35 + 1
  have hmask : ((ssBits divs193401 >>> 35) &&& ((1 <<< W) - 1)) = (1 <<< W) - 1 := by
    have h := checkBase193401_ok
    unfold checkBase193401 at h
    exact beq_iff_eq.mp h
  intro t hlo hhi
  have hlt : t - 35 < W := by dsimp [W]; omega
  have h1 : ((1 <<< W) - 1).testBit (t - 35) = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  have h2 : (((ssBits divs193401 >>> 35) &&& ((1 <<< W) - 1)).testBit (t - 35)) = true := by
    rw [hmask]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h2
  have ht : (ssBits divs193401).testBit t = true := by
    have heq : 35 + (t - 35) = t := by omega
    rw [heq] at h2
    exact h2.1
  rcases ssBits_sound divs193401 divs193401_nodup t ht with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨divs193401_dvd d (List.mem_toFinset.mp (hTsub hd)), by decide⟩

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

private def divsRes3 : List ℕ := [1, 13]
private def divsRes13_CD : List ℕ := [1, 3, 9, 19, 23, 27]
private def divsRes19_CD : List ℕ := [1, 3, 9, 13, 23, 27, 39]
private def divsRes23_CD : List ℕ := [1, 3, 9, 13, 19, 27, 39, 57]

private lemma resCovers_3_CD : ResCovers (13 * 19 * 23) 3 14 :=
  resCovers_of_checkResBits (ds := divsRes3) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_13_CD : ResCovers (27 * 19 * 23) 13 47 :=
  resCovers_of_checkResBits (ds := divsRes13_CD) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_19_CD : ResCovers (27 * 13 * 23) 19 53 :=
  resCovers_of_checkResBits (ds := divsRes19_CD) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_23_CD : ResCovers (27 * 13 * 19) 23 61 :=
  resCovers_of_checkResBits (ds := divsRes23_CD) (by decide) (by decide) (by decide) (by decide +kernel)

private def divsRes13_B : List ℕ := [1, 3, 9, 19, 27, 29]
private def divsRes19_B : List ℕ := [1, 3, 9, 13, 27, 29, 39]
private def divsRes29_B : List ℕ := [1, 3, 9, 13, 19, 27, 39, 57]

private lemma resCovers_3_B : ResCovers (13 * 19 * 29) 3 14 :=
  resCovers_of_checkResBits (ds := divsRes3) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_13_B : ResCovers (27 * 19 * 29) 13 47 :=
  resCovers_of_checkResBits (ds := divsRes13_B) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_19_B : ResCovers (27 * 13 * 29) 19 53 :=
  resCovers_of_checkResBits (ds := divsRes19_B) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma resCovers_29_B : ResCovers (27 * 13 * 19) 29 63 :=
  resCovers_of_checkResBits (ds := divsRes29_B) (by decide) (by decide) (by decide) (by decide +kernel)

/- ### Part 4: Generic mul_lift_iter and lift_prime_pow -/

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

/- ### Part 5: Generic allPow and allOddP9 checkers -/

private def allPow (p limit : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, ps =>
    if limit < pe then true
    else f pe ps && allPow p limit f fuel (pe * p) (ps * p + 1)

private lemma allPow_sound {p limit : ℕ} {f : ℕ → ℕ → Bool} (hp : 1 ≤ p) :
    ∀ fuel e0 e, e0 ≤ e → p ^ e ≤ limit →
      allPow p limit f fuel (p ^ e0) (powSum p e0) = true →
      f (p ^ e) (powSum p e) = true
  | 0, _, _, _, _, h => by simp [allPow] at h
  | fuel + 1, e0, e, hle, hlim, h => by
    have hpe0_le : p ^ e0 ≤ limit := le_trans (Nat.pow_le_pow_right hp hle) hlim
    have hnot : ¬ (limit < p ^ e0) := Nat.not_lt.mpr hpe0_le
    simp only [allPow, hnot, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · have hstep : p ^ e0 * p = p ^ (e0 + 1) := by ring
      have hps : powSum p e0 * p + 1 = powSum p (e0 + 1) := rfl
      rw [hstep, hps] at h
      exact allPow_sound hp fuel (e0 + 1) e hlt hlim h.2

private lemma allPow_sound_1 {p limit : ℕ} {f : ℕ → ℕ → Bool} (hp : 1 ≤ p)
    (fuel e : ℕ) (he : 1 ≤ e) (hlim : p ^ e ≤ limit)
    (h : allPow p limit f fuel p (p + 1) = true) :
    f (p ^ e) (powSum p e) = true := by
  have h1 : p ^ 1 = p := pow_one p
  have h2 : powSum p 1 = p + 1 := by simp [powSum]
  exact allPow_sound hp fuel 1 e he hlim (by rw [h1, h2]; exact h)

private lemma allPow_sound_3_27 {limit : ℕ} {f : ℕ → ℕ → Bool}
    (fuel e : ℕ) (he : 3 ≤ e) (hlim : 3 ^ e ≤ limit)
    (h : allPow 3 limit f fuel 27 40 = true) :
    f (3 ^ e) (powSum 3 e) = true :=
  allPow_sound (by decide : 1 ≤ 3) fuel 3 e he hlim h

private def allOddP9 (L M S D : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p9 =>
    if LIMIT ≤ M * (p9 * p9) || 2 * M ≤ D * p9 then true
    else
      allPow p9 (LIMIT / M) (fun pe ps =>
        !(2 * M * pe < S * ps && S * ps - 2 * M * pe < L)) 40 (p9 * p9) (p9 * p9 + p9 + 1)
      && allOddP9 L M S D fuel (p9 + 2)

private lemma allOddP9_sound {L M S D : ℕ} :
    ∀ fuel start k,
      M * ((start + 2 * k) * (start + 2 * k)) < LIMIT →
      D * (start + 2 * k) < 2 * M →
      allOddP9 L M S D fuel start = true →
      allPow (start + 2 * k) (LIMIT / M) (fun pe ps =>
        !(2 * M * pe < S * ps && S * ps - 2 * M * pe < L)) 40
        ((start + 2 * k) * (start + 2 * k))
        ((start + 2 * k) * (start + 2 * k) + (start + 2 * k) + 1) = true
  | 0, _, _, _, _, h => by simp [allOddP9] at h
  | fuel + 1, start, k, hsq, hdm, h => by
    have hle : start ≤ start + 2 * k := by omega
    have hsq0 : M * (start * start) < LIMIT :=
      lt_of_le_of_lt (Nat.mul_le_mul_left M (Nat.mul_le_mul hle hle)) hsq
    have hdm0 : D * start < 2 * M :=
      lt_of_le_of_lt (Nat.mul_le_mul_left D hle) hdm
    have hcond : (decide (LIMIT ≤ M * (start * start)) || decide (2 * M ≤ D * start)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [allOddP9, hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have heq : start + 2 * (k' + 1) = (start + 2) + 2 * k' := by omega
      rw [heq] at hsq hdm ⊢
      exact allOddP9_sound fuel (start + 2) k' hsq hdm h.2

private lemma checkMS_core {L M S p8 p9 e9 : ℕ}
    (hMpos : 0 < M) (hdef : S < 2 * M)
    (hp8_odd : Odd p8) (hp9_prime : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : M * p9 ^ e9 < LIMIT)
    (hab : 2 * (M * p9 ^ e9) < S * powSum p9 e9)
    (h_e1 : (if S % (2 * M - S) == 0 then decide (L ≤ 2 * M - S) else decide (L ≤ S % (2 * M - S))) = true)
    (h_e2 : allOddP9 L M S (2 * M - S) 500 (p8 + 2) = true) :
    L ≤ S * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  set D := 2 * M - S
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDp9 : D * p9 < 2 * M := by
    have hlt := powSum_mul_pred_lt p9 e9 hp9_prime.two_le
    have h1 : 2 * M * (p9 - 1) * p9 ^ e9 < S * p9 * p9 ^ e9 := by
      calc 2 * M * (p9 - 1) * p9 ^ e9 = 2 * (M * p9 ^ e9) * (p9 - 1) := by ring
        _ < (S * powSum p9 e9) * (p9 - 1) := Nat.mul_lt_mul_of_pos_right hab (by have := hp9_prime.two_le; omega)
        _ = S * (powSum p9 e9 * (p9 - 1)) := by ring
        _ ≤ S * (p9 * p9 ^ e9) := Nat.mul_le_mul_left S (le_of_lt hlt)
        _ = S * p9 * p9 ^ e9 := by ring
    have h2 : 2 * M * (p9 - 1) < S * p9 := Nat.lt_of_mul_lt_mul_right h1
    have h3 : 2 * M * (p9 - 1) + 2 * M = 2 * M * p9 := by
      cases hp9_eq : p9 with | zero => have := hp9_prime.pos; omega | succ q => simp; ring
    have h4 : D * p9 + S * p9 = 2 * M * p9 := by
      have : D + S = 2 * M := by dsimp [D]; omega
      calc D * p9 + S * p9 = (D + S) * p9 := by ring
        _ = 2 * M * p9 := by rw [this]
    omega
  rcases eq_or_lt_of_le he9 with rfl | he9_ge2
  · have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
    rw [hps1, pow_one] at hab ⊢
    set E := S * (p9 + 1) - 2 * (M * p9)
    have hE_eq : E + D * p9 = S := by
      have hDS : D * p9 + S * p9 = 2 * (M * p9) := by
        have : D + S = 2 * M := by dsimp [D]; omega
        calc D * p9 + S * p9 = (D + S) * p9 := by ring
          _ = 2 * M * p9 := by rw [this]
          _ = 2 * (M * p9) := by ring
      have hSp : S * (p9 + 1) = S * p9 + S := by ring
      dsimp [E]; omega
    have hEpos : 0 < E := by dsimp [E]; omega
    have hmod : E % D = S % D := by
      rw [← hE_eq, Nat.add_mul_mod_self_left]
    by_cases hr0 : S % D = 0
    · have hcond : (S % D == 0) = true := beq_iff_eq.mpr hr0
      rw [hcond] at h_e1
      simp only [↓reduceIte, decide_eq_true_eq] at h_e1
      have hE0 : E % D = 0 := by omega
      have hDle : D ≤ E := Nat.le_of_dvd hEpos (Nat.dvd_of_mod_eq_zero hE0)
      omega
    · have hcond : (S % D == 0) = false := beq_eq_false_iff_ne.mpr hr0
      rw [hcond] at h_e1
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h_e1
      have hle : E % D ≤ E := Nat.mod_le E D
      omega
  · have he9_2 : 2 ≤ e9 := he9_ge2
    have hp9_sq_le : p9 * p9 ≤ p9 ^ e9 := by
      have h1 : p9 ^ 2 ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9_prime.pos he9_2
      calc p9 * p9 = p9 ^ 2 := by ring
        _ ≤ p9 ^ e9 := h1
    have hsq : M * (p9 * p9) < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M hp9_sq_le) hbound
    obtain ⟨k, hk⟩ : ∃ k, p9 = (p8 + 2) + 2 * k := by
      rcases hp8_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩
      exact ⟨b - a - 1, by omega⟩
    have hall := allOddP9_sound 500 (p8 + 2) k (hk ▸ hsq) (hk ▸ hDp9) h_e2
    rw [← hk] at hall
    have hp2_eq : p9 ^ 2 = p9 * p9 := by ring
    have hps2_eq : powSum p9 2 = p9 ^ 2 + p9 + 1 := by simp [powSum]; ring
    rw [← hp2_eq, ← hps2_eq] at hall
    have hlim : p9 ^ e9 ≤ LIMIT / M := Nat.le_div_iff_mul_le hMpos |>.mpr (by
      have : p9 ^ e9 * M = M * p9 ^ e9 := mul_comm _ _; omega)
    have hres := allPow_sound hp9_prime.pos 40 2 e9 he9_2 hlim hall
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hres
    have h1 : 2 * M * p9 ^ e9 < S * powSum p9 e9 := by
      have : 2 * M * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      omega
    rcases hres with h | h
    · exact absurd h1 h
    · have : 2 * M * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      omega

/- ### Part 6: Case A (23 <= p3) — completely vacuous -/

private lemma powSum_bound_b {p e : ℕ} (hp : p.Prime) (b : Bool) (hb : b = decide (e = 1)) :
    powSum p e * (if b then p else p - 1) ≤ p ^ e * (if b then p + 1 else p) := by
  by_cases h1 : e = 1
  · subst h1; subst hb; simp [powSum, mul_comm]
  · have hbf : b = false := by rw [hb]; exact decide_eq_false h1
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact powSum_ratio_le hp hp.two_le (le_refl p)

private lemma pow_ge_b {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (b : Bool) (hb : b = decide (e = 1)) :
    p * (if b then 1 else p) ≤ p ^ e := by
  by_cases h1 : e = 1
  · subst h1; subst hb; simp
  · have hbf : b = false := by rw [hb]; exact decide_eq_false h1
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h2 : 2 ≤ e := by omega
    calc p * p = p ^ 2 := by ring
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos h2

private lemma caseA_64_ok :
    ∀ b4 b5 b6 b7 b8 b9 : Bool,
      LIMIT ≤ 59877028042743249 *
        (if b4 then 1 else 29) * (if b5 then 1 else 31) * (if b6 then 1 else 37) *
        (if b7 then 1 else 41) * (if b8 then 1 else 43) * (if b9 then 1 else 47) ∨
      3 * 13 * 23 *
        (if b4 then 30 else 29) * (if b5 then 32 else 31) * (if b6 then 38 else 37) *
        (if b7 then 42 else 41) * (if b8 then 44 else 43) * (if b9 then 48 else 47) ≤
      2 * (2 * 12 * 22 *
        (if b4 then 29 else 28) * (if b5 then 31 else 30) * (if b6 then 37 else 36) *
        (if b7 then 41 else 40) * (if b8 then 43 else 42) * (if b9 then 47 else 46)) := by
  decide

private lemma caseA_tuple_impossible {e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * 31 ^ e5 * 37 ^ e6 * 41 ^ e7 * 43 ^ e8 * 47 ^ e9 < LIMIT)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * 31 ^ e5 * 37 ^ e6 * 41 ^ e7 * 43 ^ e8 * 47 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 23 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum 37 e6 * powSum 41 e7 * powSum 43 e8 * powSum 47 e9) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hp37 : Nat.Prime 37 := by decide
  have hp41 : Nat.Prime 41 := by decide
  have hp43 : Nat.Prime 43 := by decide
  have hp47 : Nat.Prime 47 := by decide
  have r1 := powSum_ratio_le (e := e1) hp3 (by decide) (le_refl 3)
  have r2 := powSum_ratio_le (e := e2) hp13 (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) hp23 (by decide) (le_refl 23)
  have r4 := powSum_ratio_le (e := e4) hp29 (by decide) (le_refl 29)
  have r5 := powSum_ratio_le (e := e5) hp31 (by decide) (le_refl 31)
  have r6 := powSum_ratio_le (e := e6) hp37 (by decide) (le_refl 37)
  have r7 := powSum_ratio_le (e := e7) hp41 (by decide) (le_refl 41)
  have r8 := powSum_ratio_le (e := e8) hp43 (by decide) (le_refl 43)
  have r9 := powSum_ratio_le (e := e9) hp47 (by decide) (le_refl 47)
  set N := 3 ^ e1 * 13 ^ e2 * 23 ^ e3 * 29 ^ e4 * 31 ^ e5 * 37 ^ e6 * 41 ^ e7 * 43 ^ e8 * 47 ^ e9
  set S := powSum 3 e1 * powSum 13 e2 * powSum 23 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum 37 e6 * powSum 41 e7 * powSum 43 e8 * powSum 47 e9
  have he1_5 : 5 ≤ e1 := by
    by_contra hlt; push Not at hlt
    have r1' : powSum 3 e1 * 81 ≤ 3 ^ e1 * 121 := by
      interval_cases e1 <;> decide
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1' r2) r3) r4) r5) r6) r7) r8) r9
    have hL : S * (81 * 12 * 22 * 28 * 30 * 36 * 40 * 42 * 46) =
      powSum 3 e1 * 81 * (powSum 13 e2 * 12) * (powSum 23 e3 * 22) * (powSum 29 e4 * 28) *
      (powSum 31 e5 * 30) * (powSum 37 e6 * 36) * (powSum 41 e7 * 40) *
      (powSum 43 e8 * 42) * (powSum 47 e9 * 46) := by dsimp [S]; ring
    have hR : N * (121 * 13 * 23 * 29 * 31 * 37 * 41 * 43 * 47) =
      3 ^ e1 * 121 * (13 ^ e2 * 13) * (23 ^ e3 * 23) * (29 ^ e4 * 29) *
      (31 ^ e5 * 31) * (37 ^ e6 * 37) * (41 ^ e7 * 41) *
      (43 ^ e8 * 43) * (47 ^ e9 * 47) := by dsimp [N]; ring
    have hup : S * (81 * 12 * 22 * 28 * 30 * 36 * 40 * 42 * 46) ≤
      N * (121 * 13 * 23 * 29 * 31 * 37 * 41 * 43 * 47) := by rw [hL, hR]; exact hmul
    have h1 := Nat.mul_lt_mul_of_pos_right hab (by decide : 0 < 81 * 12 * 22 * 28 * 30 * 36 * 40 * 42 * 46)
    have h2 : N * (121 * 13 * 23 * 29 * 31 * 37 * 41 * 43 * 47) ≤
      2 * N * (81 * 12 * 22 * 28 * 30 * 36 * 40 * 42 * 46) := by
      have hc : 121 * 13 * 23 * 29 * 31 * 37 * 41 * 43 * 47 ≤
        2 * (81 * 12 * 22 * 28 * 30 * 36 * 40 * 42 * 46) := by decide
      have := Nat.mul_le_mul_left N hc; linarith
    omega
  have he2_2 : 2 ≤ e2 := by
    by_contra hlt; push Not at hlt
    have he2_1 : e2 = 1 := by omega
    have r2' : powSum 13 e2 * 13 ≤ 13 ^ e2 * 14 := by rw [he2_1]; decide
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2') r3) r4) r5) r6) r7) r8) r9
    have hL : S * (2 * 13 * 22 * 28 * 30 * 36 * 40 * 42 * 46) =
      powSum 3 e1 * 2 * (powSum 13 e2 * 13) * (powSum 23 e3 * 22) * (powSum 29 e4 * 28) *
      (powSum 31 e5 * 30) * (powSum 37 e6 * 36) * (powSum 41 e7 * 40) *
      (powSum 43 e8 * 42) * (powSum 47 e9 * 46) := by dsimp [S]; ring
    have hR : N * (3 * 14 * 23 * 29 * 31 * 37 * 41 * 43 * 47) =
      3 ^ e1 * 3 * (13 ^ e2 * 14) * (23 ^ e3 * 23) * (29 ^ e4 * 29) *
      (31 ^ e5 * 31) * (37 ^ e6 * 37) * (41 ^ e7 * 41) *
      (43 ^ e8 * 43) * (47 ^ e9 * 47) := by dsimp [N]; ring
    have hup : S * (2 * 13 * 22 * 28 * 30 * 36 * 40 * 42 * 46) ≤
      N * (3 * 14 * 23 * 29 * 31 * 37 * 41 * 43 * 47) := by rw [hL, hR]; exact hmul
    have h1 := Nat.mul_lt_mul_of_pos_right hab (by decide : 0 < 2 * 13 * 22 * 28 * 30 * 36 * 40 * 42 * 46)
    have h2 : N * (3 * 14 * 23 * 29 * 31 * 37 * 41 * 43 * 47) ≤
      2 * N * (2 * 13 * 22 * 28 * 30 * 36 * 40 * 42 * 46) := by
      have hc : 3 * 14 * 23 * 29 * 31 * 37 * 41 * 43 * 47 ≤
        2 * (2 * 13 * 22 * 28 * 30 * 36 * 40 * 42 * 46) := by decide
      have := Nat.mul_le_mul_left N hc; linarith
    omega
  have he3_2 : 2 ≤ e3 := by
    by_contra hlt; push Not at hlt
    have he3_1 : e3 = 1 := by omega
    have r3' : powSum 23 e3 * 23 ≤ 23 ^ e3 * 24 := by rw [he3_1]; decide
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3') r4) r5) r6) r7) r8) r9
    have hL : S * (2 * 12 * 23 * 28 * 30 * 36 * 40 * 42 * 46) =
      powSum 3 e1 * 2 * (powSum 13 e2 * 12) * (powSum 23 e3 * 23) * (powSum 29 e4 * 28) *
      (powSum 31 e5 * 30) * (powSum 37 e6 * 36) * (powSum 41 e7 * 40) *
      (powSum 43 e8 * 42) * (powSum 47 e9 * 46) := by dsimp [S]; ring
    have hR : N * (3 * 13 * 24 * 29 * 31 * 37 * 41 * 43 * 47) =
      3 ^ e1 * 3 * (13 ^ e2 * 13) * (23 ^ e3 * 24) * (29 ^ e4 * 29) *
      (31 ^ e5 * 31) * (37 ^ e6 * 37) * (41 ^ e7 * 41) *
      (43 ^ e8 * 43) * (47 ^ e9 * 47) := by dsimp [N]; ring
    have hup : S * (2 * 12 * 23 * 28 * 30 * 36 * 40 * 42 * 46) ≤
      N * (3 * 13 * 24 * 29 * 31 * 37 * 41 * 43 * 47) := by rw [hL, hR]; exact hmul
    have h1 := Nat.mul_lt_mul_of_pos_right hab (by decide : 0 < 2 * 12 * 23 * 28 * 30 * 36 * 40 * 42 * 46)
    have h2 : N * (3 * 13 * 24 * 29 * 31 * 37 * 41 * 43 * 47) ≤
      2 * N * (2 * 12 * 23 * 28 * 30 * 36 * 40 * 42 * 46) := by
      have hc : 3 * 13 * 24 * 29 * 31 * 37 * 41 * 43 * 47 ≤
        2 * (2 * 12 * 23 * 28 * 30 * 36 * 40 * 42 * 46) := by decide
      have := Nat.mul_le_mul_left N hc; linarith
    omega
  set b4 := decide (e4 = 1); set b5 := decide (e5 = 1); set b6 := decide (e6 = 1)
  set b7 := decide (e7 = 1); set b8 := decide (e8 = 1); set b9 := decide (e9 = 1)
  rcases caseA_64_ok b4 b5 b6 b7 b8 b9 with hbig | hsmall
  · have h1 : 3 ^ 5 ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide : 0 < 3) he1_5
    have h2 : 13 ^ 2 ≤ 13 ^ e2 := Nat.pow_le_pow_right (by decide : 0 < 13) he2_2
    have h3 : 23 ^ 2 ≤ 23 ^ e3 := Nat.pow_le_pow_right (by decide : 0 < 23) he3_2
    have h4 := pow_ge_b hp29 he4 b4 rfl
    have h5 := pow_ge_b hp31 he5 b5 rfl
    have h6 := pow_ge_b hp37 he6 b6 rfl
    have h7 := pow_ge_b hp41 he7 b7 rfl
    have h8 := pow_ge_b hp43 he8 b8 rfl
    have h9 := pow_ge_b hp47 he9 b9 rfl
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8) h9
    have heq : 3 ^ 5 * 13 ^ 2 * 23 ^ 2 * (29 * if b4 then 1 else 29) * (31 * if b5 then 1 else 31) *
        (37 * if b6 then 1 else 37) * (41 * if b7 then 1 else 41) * (43 * if b8 then 1 else 43) *
        (47 * if b9 then 1 else 47) =
      59877028042743249 *
        (if b4 then 1 else 29) * (if b5 then 1 else 31) * (if b6 then 1 else 37) *
        (if b7 then 1 else 41) * (if b8 then 1 else 43) * (if b9 then 1 else 47) := by ring
    rw [heq] at hmul
    omega
  · have s4 := powSum_bound_b hp29 b4 rfl
    have s5 := powSum_bound_b hp31 b5 rfl
    have s6 := powSum_bound_b hp37 b6 rfl
    have s7 := powSum_bound_b hp41 b7 rfl
    have s8 := powSum_bound_b hp43 b8 rfl
    have s9 := powSum_bound_b hp47 b9 rfl
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) s4) s5) s6) s7) s8) s9
    set D := 2 * 12 * 22 *
      (if b4 then 29 else 28) * (if b5 then 31 else 30) * (if b6 then 37 else 36) *
      (if b7 then 41 else 40) * (if b8 then 43 else 42) * (if b9 then 47 else 46)
    set Q := 3 * 13 * 23 *
      (if b4 then 30 else 29) * (if b5 then 32 else 31) * (if b6 then 38 else 37) *
      (if b7 then 42 else 41) * (if b8 then 44 else 43) * (if b9 then 48 else 47)
    have hL : S * D =
      powSum 3 e1 * 2 * (powSum 13 e2 * 12) * (powSum 23 e3 * 22) *
      (powSum 29 e4 * if b4 then 29 else 28) * (powSum 31 e5 * if b5 then 31 else 30) *
      (powSum 37 e6 * if b6 then 37 else 36) * (powSum 41 e7 * if b7 then 41 else 40) *
      (powSum 43 e8 * if b8 then 43 else 42) * (powSum 47 e9 * if b9 then 47 else 46) := by
      dsimp [S, D]; ring
    have hR : N * Q =
      3 ^ e1 * 3 * (13 ^ e2 * 13) * (23 ^ e3 * 23) *
      (29 ^ e4 * if b4 then 30 else 29) * (31 ^ e5 * if b5 then 32 else 31) *
      (37 ^ e6 * if b6 then 38 else 37) * (41 ^ e7 * if b7 then 42 else 41) *
      (43 ^ e8 * if b8 then 44 else 43) * (47 ^ e9 * if b9 then 48 else 47) := by
      dsimp [N, Q]; ring
    have hup : S * D ≤ N * Q := by rw [hL, hR]; exact hmul
    have hDpos : 0 < D := by
      dsimp [D]
      repeat (apply Nat.mul_pos)
      all_goals first | decide | (split <;> decide)
    have h1 := Nat.mul_lt_mul_of_pos_right hab hDpos
    have h2 : N * Q ≤ 2 * N * D := by
      have := Nat.mul_le_mul_left N hsmall; linarith
    omega

private lemma caseA_impossible {p3 p4 p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp3_ge : 23 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) : False := by
  have hp3_eq : p3 = 23 := by
    by_contra hne
    have h3 : 29 ≤ p3 := prime_ge_29 hp3 (by omega)
    have h4 : 31 ≤ p4 := prime_ge_31 hp4 (by omega)
    have h5 : 37 ≤ p5 := prime_ge_37 hp5 (by omega)
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) h3 (by decide) h4
      (by decide) h5 (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab (by decide)
  subst hp3_eq
  have hp4_ge : 29 ≤ p4 := prime_ge_29 hp4 h34
  have hp4_eq : p4 = 29 := by
    by_contra hne
    have h4 : 31 ≤ p4 := prime_ge_31 hp4 (by omega)
    have h5 : 37 ≤ p5 := prime_ge_37 hp5 (by omega)
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) h4
      (by decide) h5 (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab (by decide)
  subst hp4_eq
  have hp5_ge : 31 ≤ p5 := prime_ge_31 hp5 h45
  have hp5_eq : p5 = 31 := by
    by_contra hne
    have h5 : 37 ≤ p5 := prime_ge_37 hp5 (by omega)
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) (le_refl 29)
      (by decide) h5 (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab (by decide)
  subst hp5_eq
  have hp6_ge : 37 ≤ p6 := prime_ge_37 hp6 h56
  have hp6_eq : p6 = 37 := by
    by_contra hne
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab (by decide)
  subst hp6_eq
  have hp7_ge : 41 ≤ p7 := prime_ge_41 hp7 h67
  have hp7_eq : p7 = 41 := by
    by_contra hne
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) (le_refl 37) (by decide) h7 (by decide) h8 (by decide) h9 hab (by decide)
  subst hp7_eq
  have hp8_ge : 43 ≤ p8 := prime_ge_43 hp8 h78
  have hp8_eq : p8 = 43 := by
    by_contra hne
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) (le_refl 37) (by decide) (le_refl 41) (by decide) h8 (by decide) h9 hab (by decide)
  subst hp8_eq
  have hp9_ge : 47 ≤ p9 := prime_ge_47 hp9 h89
  have hp9_eq : p9 = 47 := by
    by_contra hne
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 (by decide) (by decide) hp3 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 23) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) (le_refl 37) (by decide) (le_refl 41) (by decide) (le_refl 43)
      (by decide) h9 hab (by decide)
  subst hp9_eq
  exact caseA_tuple_impossible he1 he2 he3 he4 he5 he6 he7 he8 he9 hbound hab

/- ### Part 7: Case B (p3 = 19, 29 <= p4) -/

private def smallDivsB : List ℕ := [1, 3, 9, 13, 19, 27, 29, 31]

private def checkSmallDivsB : Bool :=
  let b := ssBits smallDivsB
  (List.range 35).all fun x =>
    if x == 2 || x == 5 || x == 6 || x == 7 || x == 8 ||
       x == 11 || x == 15 || x == 18 || x == 21 || x == 24
    then true
    else b.testBit x

private lemma checkSmallDivsB_ok : checkSmallDivsB = true := by decide +kernel
private lemma smallDivsB_nodup : smallDivsB.Nodup := by decide
private lemma smallDivsB_dvd : ∀ d ∈ smallDivsB, d ∣ 5995431 := by decide

private lemma small_E_not_rep_B {n E : ℕ} (hn0 : n ≠ 0) (hB : 5995431 ∣ n)
    (hElt : E < 35) (hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E) :
    E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 11 ∨ E = 15 ∨ E = 18 ∨ E = 21 ∨ E = 24 := by
  by_contra hnot
  have h1 := List.all_eq_true.mp checkSmallDivsB_ok E (List.mem_range.mpr hElt)
  have hcond : (E == 2 || E == 5 || E == 6 || E == 7 || E == 8 ||
      E == 11 || E == 15 || E == 18 || E == 21 || E == 24) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound smallDivsB smallDivsB_nodup E h1 with ⟨T, hTsub, hTsum⟩
  apply hno
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (smallDivsB_dvd d (List.mem_toFinset.mp (hTsub hd))) hB, hn0⟩

private def prefB : List (ℕ × ℕ × ℕ) :=
  [(37, 41, 43), (37, 41, 47), (37, 41, 53), (37, 41, 59),
   (37, 43, 47), (37, 43, 53), (37, 47, 53), (41, 43, 47)]

private def primes37To59 : List ℕ := [37, 41, 43, 47, 53, 59]

private lemma prime_mem_primes37To59 {q : ℕ} (hq : q.Prime) (hlo : 37 ≤ q) (hhi : q ≤ 59) :
    q ∈ primes37To59 := by
  have hnd : ∀ d, 2 ≤ d → d ≤ 7 → q % d ≠ 0 := by
    intro d hd2 hd7 h0
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hall : (List.range 60).all (fun x =>
      if 37 ≤ x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0
      then x ∈ primes37To59 else true) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr (by omega))
  have hc : (decide (37 ≤ q) && (q % 2 != 0) && (q % 3 != 0) &&
      (q % 5 != 0) && (q % 7 != 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨hlo, hnd 2 (by decide) (by decide)⟩, hnd 3 (by decide) (by decide)⟩,
      hnd 5 (by decide) (by decide)⟩, hnd 7 (by decide) (by decide)⟩
  rw [hc] at h1
  simpa using h1

private lemma mem_prefB {p6 p7 p8 : ℕ}
    (hp6 : p6 ∈ primes37To59) (hp7 : p7 ∈ primes37To59) (hp8 : p8 ∈ primes37To59)
    (h67 : p6 < p7) (h78 : p7 < p8)
    (hgt : 2 * (2 * 12 * 18 * 28 * 30 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1)) <
      3 * 13 * 19 * 29 * 31 * p6 * p7 * p8 * (p8 + 2)) :
    (p6, p7, p8) ∈ prefB := by
  have hall : primes37To59.all (fun a => primes37To59.all (fun b => primes37To59.all (fun c =>
      if a < b && b < c &&
        2 * (2 * 12 * 18 * 28 * 30 * (a - 1) * (b - 1) * (c - 1) * (c + 1)) <
          3 * 13 * 19 * 29 * 31 * a * b * c * (c + 2)
      then (a, b, c) ∈ prefB else true))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall p6 hp6) p7 hp7) p8 hp8
  have hc : (decide (p6 < p7) && decide (p7 < p8) &&
      decide (2 * (2 * 12 * 18 * 28 * 30 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1)) <
        3 * 13 * 19 * 29 * 31 * p6 * p7 * p8 * (p8 + 2))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h67, h78⟩, hgt⟩
  rw [hc] at h1
  simpa using h1

private def checkMS_B (M S p6 p7 p8 : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else
    let D := 2 * M - S
    if 2 * M ≤ D * (p8 + 2) then true
    else if S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 29 == 0 || S % 31 == 0 ||
            S % p6 == 0 || S % p7 == 0 || S % p8 == 0 then true
    else
      let r := S % D
      (if r == 0 then 35 ≤ D else 35 ≤ r) &&
      allOddP9 35 M S D 500 (p8 + 2)

private lemma checkMS_B_sound {M S p6 p7 p8 p9 e9 : ℕ}
    (hMpos : 0 < M) (hdef : S < 2 * M)
    (hp8_odd : Odd p8) (hp9_prime : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : M * p9 ^ e9 < LIMIT)
    (hab : 2 * (M * p9 ^ e9) < S * powSum p9 e9)
    (hnd27 : S % 27 ≠ 0) (hnd13 : S % 13 ≠ 0) (hnd19 : S % 19 ≠ 0)
    (hnd29 : S % 29 ≠ 0) (hnd31 : S % 31 ≠ 0)
    (hnd6 : S % p6 ≠ 0) (hnd7 : S % p7 ≠ 0) (hnd8 : S % p8 ≠ 0)
    (hok : checkMS_B M S p6 p7 p8 = true) :
    35 ≤ S * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  set D := 2 * M - S
  have hDp8 : D * (p8 + 2) < 2 * M := by
    have hab' : (2 * M) * p9 ^ e9 < S * powSum p9 e9 := by
      have h : (2 * M) * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      exact h.symm ▸ hab
    have h1 := mul_ratio_step (A := 2 * M) (B := S) (e := e9) hp9_prime (by omega : 2 ≤ p8 + 2) h89 hab'
    have hsub : p8 + 2 - 1 = p8 + 1 := by omega
    rw [hsub] at h1
    have h2 : 2 * M * (p8 + 1) + 2 * M = 2 * M * (p8 + 2) := by ring
    have h3 : D * (p8 + 2) + S * (p8 + 2) = 2 * M * (p8 + 2) := by
      have : D + S = 2 * M := by dsimp [D]; omega
      calc D * (p8 + 2) + S * (p8 + 2) = (D + S) * (p8 + 2) := by ring
        _ = 2 * M * (p8 + 2) := by rw [this]
    omega
  have hcond1 : ¬ (2 * M ≤ S) := by omega
  have hcond2 : ¬ (2 * M ≤ D * (p8 + 2)) := by omega
  have hcond3 : (S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 29 == 0 || S % 31 == 0 ||
      S % p6 == 0 || S % p7 == 0 || S % p8 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨hnd27, hnd13⟩, hnd19⟩, hnd29⟩, hnd31⟩, hnd6⟩, hnd7⟩, hnd8⟩
  dsimp only [checkMS_B] at hok
  simp only [hcond1, ↓reduceIte] at hok
  change (if 2 * M ≤ D * (p8 + 2) then true
    else if (S % 27 == 0 || S % 13 == 0 || S % 19 == 0 || S % 29 == 0 || S % 31 == 0 ||
        S % p6 == 0 || S % p7 == 0 || S % p8 == 0) = true then true
    else (if (S % D == 0) = true then decide (35 ≤ D) else decide (35 ≤ S % D)) &&
      allOddP9 35 M S D 500 (p8 + 2)) = true at hok
  rw [if_neg hcond2, hcond3] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  exact checkMS_core hMpos hdef hp8_odd hp9_prime hp9_odd h89 he9 hbound hab hok.1 hok.2

private def checkSmallE_B : Bool :=
  let maxN5 := LIMIT / (37 * 41 * 43 * 45)
  allPow 3 (maxN5 / (13 * 19 * 29 * 31)) (fun pe1 ps1 =>
    if ps1 % 27 == 0 || ps1 % 13 == 0 || ps1 % 19 == 0 || ps1 % 29 == 0 || ps1 % 31 == 0 then true
    else
    allPow 13 (maxN5 / (pe1 * 19 * 29 * 31)) (fun pe2 ps2 =>
      let s2 := ps1 * ps2
      if s2 % 27 == 0 || s2 % 13 == 0 || s2 % 19 == 0 || s2 % 29 == 0 || s2 % 31 == 0 then true
      else
      allPow 19 (maxN5 / (pe1 * pe2 * 29 * 31)) (fun pe3 ps3 =>
        let s3 := s2 * ps3
        if s3 % 27 == 0 || s3 % 13 == 0 || s3 % 19 == 0 || s3 % 29 == 0 || s3 % 31 == 0 then true
        else
        allPow 29 (maxN5 / (pe1 * pe2 * pe3 * 31)) (fun pe4 ps4 =>
          let s4 := s3 * ps4
          if s4 % 27 == 0 || s4 % 13 == 0 || s4 % 19 == 0 || s4 % 29 == 0 || s4 % 31 == 0 then true
          else
          allPow 31 (maxN5 / (pe1 * pe2 * pe3 * pe4)) (fun pe5 ps5 =>
            let n5 := pe1 * pe2 * pe3 * pe4 * pe5
            let s5 := s4 * ps5
            if s5 % 27 == 0 || s5 % 13 == 0 || s5 % 19 == 0 || s5 % 29 == 0 || s5 % 31 == 0 then true
            else if s5 * 37 * 41 * 43 * 45 ≤ 2 * n5 * 36 * 40 * 42 * 44 then true
            else
              prefB.all fun (p6, p7, p8) =>
                if s5 % p6 == 0 || s5 % p7 == 0 || s5 % p8 == 0 then true
                else if s5 * p6 * p7 * p8 * (p8 + 2) ≤ 2 * n5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1) then true
                else
                  allPow p6 (LIMIT / (n5 * p7 * p8 * (p8 + 2))) (fun pe6 ps6 =>
                    let n6 := n5 * pe6; let s6 := s5 * ps6
                    if s6 % 27 == 0 || s6 % 13 == 0 || s6 % 19 == 0 || s6 % 29 == 0 || s6 % 31 == 0 ||
                       s6 % p6 == 0 || s6 % p7 == 0 || s6 % p8 == 0 then true
                    else if s6 * p7 * p8 * (p8 + 2) ≤ 2 * n6 * (p7 - 1) * (p8 - 1) * (p8 + 1) then true
                    else
                      allPow p7 (LIMIT / (n6 * p8 * (p8 + 2))) (fun pe7 ps7 =>
                        let n7 := n6 * pe7; let s7 := s6 * ps7
                        if s7 % 27 == 0 || s7 % 13 == 0 || s7 % 19 == 0 || s7 % 29 == 0 || s7 % 31 == 0 ||
                           s7 % p6 == 0 || s7 % p7 == 0 || s7 % p8 == 0 then true
                        else if s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1) then true
                        else
                          allPow p8 (LIMIT / (n7 * (p8 + 2))) (fun pe8 ps8 =>
                            checkMS_B (n7 * pe8) (s7 * ps8) p6 p7 p8) 15 p8 (p8 + 1))
                        15 p7 (p7 + 1))
                    15 p6 (p6 + 1))
            15 31 32)
          15 29 30)
        15 19 20)
      20 13 14)
    45 27 40

private lemma checkSmallE_B_ok : checkSmallE_B = true := by decide +kernel

private lemma mod_ne_zero_of_mul_ndvd {q a b : ℕ} (h : ¬ q ∣ a * b) : a % q ≠ 0 := by
  intro h0
  exact h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) b)

private lemma small_E_impossible_B {e1 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_ge : 37 ≤ p6) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_ge : 41 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_ge : 43 ≤ p8) (he8 : 1 ≤ e8)
    (hpref : (p6, p7, p8) ∈ prefB)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hdefM : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnd : ∀ q ∈ [27, 13, 19, 29, 31, p6, p7, p8],
      ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8)) :
    35 ≤ powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  set n5 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5
  set s5 := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5
  set n6 := n5 * p6 ^ e6; set s6 := s5 * powSum p6 e6
  set n7 := n6 * p7 ^ e7; set s7 := s6 * powSum p7 e7
  set M := n7 * p8 ^ e8; set S := s7 * powSum p8 e8
  have hpe2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
  have hpe3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
  have hpe4 : 29 ≤ 29 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 29) he4)
  have hpe5 : 31 ≤ 31 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 31) he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by simp) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (le_trans (by simp) (Nat.pow_le_pow_right hp9.pos he9))
  have htail : 37 * 41 * 43 * 45 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp6_ge hpe6) (le_trans hp7_ge hpe7))
      (le_trans hp8_ge hpe8)) (le_trans (by omega) hpe9)
  have hn5_le : n5 ≤ LIMIT / (37 * 41 * 43 * 45) :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      have := Nat.mul_le_mul_left n5 htail
      have h1 : n5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M, n7, n6]; ring
      omega)
  have hS_nd : ∀ q ∈ [27, 13, 19, 29, 31, p6, p7, p8], ¬ q ∣ S := hnd
  have hmod_pref : ∀ (a b : ℕ), S = a * b →
      (a % 27 == 0 || a % 13 == 0 || a % 19 == 0 || a % 29 == 0 || a % 31 == 0) = false := by
    intro a b hab_eq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 19 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 29 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 31 (by simp))⟩
  have hlim1 : 3 ^ e1 ≤ LIMIT / (37 * 41 * 43 * 45) / (13 * 19 * 29 * 31) :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe2 hpe3) hpe4) hpe5)
      have h1 : 3 ^ e1 * (13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5) = n5 := by dsimp [n5]; ring
      omega)
  have h0 := checkSmallE_B_ok
  dsimp only [checkSmallE_B] at h0
  have h1 := allPow_sound_3_27 45 e1 he1 hlim1 h0
  have h1c := hmod_pref (powSum 3 e1) (powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5]; ring)
  rw [h1c] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hlim2 : 13 ^ e2 ≤ LIMIT / (37 * 41 * 43 * 45) / (3 ^ e1 * 19 * 29 * 31) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2) (Nat.mul_le_mul (Nat.mul_le_mul hpe3 hpe4) hpe5)
      have h1 : 13 ^ e2 * (3 ^ e1 * 19 * 29 * 31) = 3 ^ e1 * 13 ^ e2 * (19 * 29 * 31) := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * (19 ^ e3 * 29 ^ e4 * 31 ^ e5) = n5 := by dsimp [n5]; ring
      omega)
  have h2 := allPow_sound_1 (by decide : 1 ≤ 13) 20 e2 he2 hlim2 h1
  have h2c := hmod_pref (powSum 3 e1 * powSum 13 e2) (powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5]; ring)
  rw [h2c] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hlim3 : 19 ^ e3 ≤ LIMIT / (37 * 41 * 43 * 45) / (3 ^ e1 * 13 ^ e2 * 29 * 31) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 19 ^ e3) (Nat.mul_le_mul hpe4 hpe5)
      have h1 : 19 ^ e3 * (3 ^ e1 * 13 ^ e2 * 29 * 31) = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * (29 * 31) := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * (29 ^ e4 * 31 ^ e5) = n5 := by dsimp [n5]; ring
      omega)
  have h3 := allPow_sound_1 (by decide : 1 ≤ 19) 15 e3 he3 hlim3 h2
  have h3c := hmod_pref (powSum 3 e1 * powSum 13 e2 * powSum 19 e3) (powSum 29 e4 * powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5]; ring)
  rw [h3c] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hlim4 : 29 ^ e4 ≤ LIMIT / (37 * 41 * 43 * 45) / (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 31) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4) hpe5
      have h1 : 29 ^ e4 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 31) = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 = n5 := rfl
      omega)
  have h4 := allPow_sound_1 (by decide : 1 ≤ 29) 15 e4 he4 hlim4 h3
  have h4c := hmod_pref (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4) (powSum 31 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5]; ring)
  rw [h4c] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  have hlim5 : 31 ^ e5 ≤ LIMIT / (37 * 41 * 43 * 45) / (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have h1 : 31 ^ e5 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4) = n5 := by dsimp [n5]; ring
      omega)
  have h5 := allPow_sound_1 (by decide : 1 ≤ 31) 15 e5 he5 hlim5 h4
  have h5c := hmod_pref s5 (powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6]; ring)
  change (if (s5 % 27 == 0 || s5 % 13 == 0 || s5 % 19 == 0 || s5 % 29 == 0 || s5 % 31 == 0) = true then true else _) = true at h5
  rw [h5c] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
  -- Ratio bounds for n5, n6, n7
  have hab' : 2 * (M * p9 ^ e9) < 1 * (S * powSum p9 e9) := by simpa only [one_mul] using hab
  have hr7 := peel_ratio hp9 (by omega : 2 ≤ p8 + 2) h89 hab'
  have hr7' := peel_ratio hp8 hp8.two_le (le_refl p8) hr7
  have hr6 := peel_ratio hp7 hp7.two_le (le_refl p7) hr7'
  have hr5 := peel_ratio hp6 hp6.two_le (le_refl p6) hr6
  have hr5_min : 2 * n5 * 36 * 40 * 42 * 44 < s5 * 37 * 41 * 43 * 45 := by
    have t1 := peel_ratio hp9 (by decide : 2 ≤ 45) (by omega) hab'
    have t2 := peel_ratio hp8 (by decide : 2 ≤ 43) hp8_ge t1
    have t3 := peel_ratio hp7 (by decide : 2 ≤ 41) hp7_ge t2
    have t4 := peel_ratio hp6 (by decide : 2 ≤ 37) hp6_ge t3
    have hL : 2 * n5 * 36 * 40 * 42 * 44 = 2 * 44 * 42 * 40 * 36 * n5 := by ring
    have hR : s5 * 37 * 41 * 43 * 45 = 1 * 45 * 43 * 41 * 37 * s5 := by ring
    omega
  rw [if_neg (by omega)] at h5
  have hpref_ok := List.all_eq_true.mp h5 (p6, p7, p8) hpref
  dsimp only at hpref_ok
  have h5m : (s5 % p6 == 0 || s5 % p7 == 0 || s5 % p8 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    have hS5 : S = s5 * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by dsimp [S, s7, s6]; ring
    exact ⟨⟨mod_ne_zero_of_mul_ndvd (hS5 ▸ hS_nd p6 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hS_nd p7 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5 ▸ hS_nd p8 (by simp))⟩
  rw [h5m] at hpref_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hpref_ok
  have hr5_c : ¬ (s5 * p6 * p7 * p8 * (p8 + 2) ≤ 2 * n5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1)) := by
    have hL : 2 * n5 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1) =
      2 * (p8 + 2 - 1) * (p8 - 1) * (p7 - 1) * (p6 - 1) * n5 := by
      have : p8 + 2 - 1 = p8 + 1 := by omega
      rw [this]; ring
    have hR : s5 * p6 * p7 * p8 * (p8 + 2) = 1 * (p8 + 2) * p8 * p7 * p6 * s5 := by ring
    omega
  rw [if_neg hr5_c] at hpref_ok
  have hn5_pos : 0 < n5 := by
    dsimp [n5]
    repeat (apply Nat.mul_pos)
    all_goals exact pow_pos (by decide) _
  have hlim6 : p6 ^ e6 ≤ LIMIT / (n5 * p7 * p8 * (p8 + 2)) :=
    Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn5_pos hp7.pos) hp8.pos) (by omega)) |>.mpr (by
      have hm := Nat.mul_le_mul_left n6 (Nat.mul_le_mul (Nat.mul_le_mul hpe7 hpe8) hpe9)
      have h1 : p6 ^ e6 * (n5 * p7 * p8 * (p8 + 2)) = n6 * (p7 * p8 * (p8 + 2)) := by dsimp [n6]; ring
      have h2 : n6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M, n7]; ring
      omega)
  have h6 := allPow_sound_1 hp6.pos 15 e6 he6 hlim6 hpref_ok
  have h6c : (s6 % 27 == 0 || s6 % 13 == 0 || s6 % 19 == 0 || s6 % 29 == 0 || s6 % 31 == 0 ||
      s6 % p6 == 0 || s6 % p7 == 0 || s6 % p8 == 0) = false := by
    have hS6 : S = s6 * (powSum p7 e7 * powSum p8 e8) := by dsimp [S, s7]; ring
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd 19 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd 29 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd 31 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd p6 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd p7 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6 ▸ hS_nd p8 (by simp))⟩
  change (if (s6 % 27 == 0 || s6 % 13 == 0 || s6 % 19 == 0 || s6 % 29 == 0 || s6 % 31 == 0 ||
      s6 % p6 == 0 || s6 % p7 == 0 || s6 % p8 == 0) = true then true else _) = true at h6
  rw [h6c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
  have hr6_c : ¬ (s6 * p7 * p8 * (p8 + 2) ≤ 2 * n6 * (p7 - 1) * (p8 - 1) * (p8 + 1)) := by
    have hL : 2 * n6 * (p7 - 1) * (p8 - 1) * (p8 + 1) =
      2 * (p8 + 2 - 1) * (p8 - 1) * (p7 - 1) * n6 := by
      have : p8 + 2 - 1 = p8 + 1 := by omega
      rw [this]; ring
    have hR : s6 * p7 * p8 * (p8 + 2) = 1 * (p8 + 2) * p8 * p7 * s6 := by ring
    omega
  rw [if_neg hr6_c] at h6
  have hn6_pos : 0 < n6 := Nat.mul_pos hn5_pos (pow_pos hp6.pos e6)
  have hlim7 : p7 ^ e7 ≤ LIMIT / (n6 * p8 * (p8 + 2)) :=
    Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hn6_pos hp8.pos) (by omega)) |>.mpr (by
      have hm := Nat.mul_le_mul_left n7 (Nat.mul_le_mul hpe8 hpe9)
      have h1 : p7 ^ e7 * (n6 * p8 * (p8 + 2)) = n7 * (p8 * (p8 + 2)) := by dsimp [n7]; ring
      have h2 : n7 * (p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M]; ring
      omega)
  have h7 := allPow_sound_1 hp7.pos 15 e7 he7 hlim7 h6
  have h7c : (s7 % 27 == 0 || s7 % 13 == 0 || s7 % 19 == 0 || s7 % 29 == 0 || s7 % 31 == 0 ||
      s7 % p6 == 0 || s7 % p7 == 0 || s7 % p8 == 0) = false := by
    have hS7 : S = s7 * powSum p8 e8 := rfl
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd 19 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd 29 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd 31 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd p6 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd p7 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7 ▸ hS_nd p8 (by simp))⟩
  change (if (s7 % 27 == 0 || s7 % 13 == 0 || s7 % 19 == 0 || s7 % 29 == 0 || s7 % 31 == 0 ||
      s7 % p6 == 0 || s7 % p7 == 0 || s7 % p8 == 0) = true then true else _) = true at h7
  rw [h7c] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
  have hr7_c : ¬ (s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1)) := by
    have hL : 2 * n7 * (p8 - 1) * (p8 + 1) = 2 * (p8 + 2 - 1) * (p8 - 1) * n7 := by
      have : p8 + 2 - 1 = p8 + 1 := by omega
      rw [this]; ring
    have hR : s7 * p8 * (p8 + 2) = 1 * (p8 + 2) * p8 * s7 := by ring
    omega
  rw [if_neg hr7_c] at h7
  have hn7_pos : 0 < n7 := Nat.mul_pos hn6_pos (pow_pos hp7.pos e7)
  have hlim8 : p8 ^ e8 ≤ LIMIT / (n7 * (p8 + 2)) :=
    Nat.le_div_iff_mul_le (Nat.mul_pos hn7_pos (by omega)) |>.mpr (by
      have hm := Nat.mul_le_mul_left M hpe9
      have h1 : p8 ^ e8 * (n7 * (p8 + 2)) = M * (p8 + 2) := by dsimp [M]; ring
      omega)
  have h8 := allPow_sound_1 hp8.pos 15 e8 he8 hlim8 h7
  have hMpos : 0 < M := Nat.mul_pos hn7_pos (pow_pos hp8.pos e8)
  have hnd_mod : ∀ q ∈ [27, 13, 19, 29, 31, p6, p7, p8], S % q ≠ 0 := fun q hq h0 =>
    hS_nd q hq (Nat.dvd_of_mod_eq_zero h0)
  exact checkMS_B_sound hMpos hdefM hp8_odd hp9 hp9_odd h89 he9 hbound hab
    (hnd_mod 27 (by simp)) (hnd_mod 13 (by simp)) (hnd_mod 19 (by simp))
    (hnd_mod 29 (by simp)) (hnd_mod 31 (by simp))
    (hnd_mod p6 (by simp)) (hnd_mod p7 (by simp)) (hnd_mod p8 (by simp)) h8

private lemma covers_M_from_35 {e1 e2 e3 e4 p6 p7 p8 : ℕ} (e5 e6 e7 e8 : ℕ)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp6 : p6.Prime) (hp6_ge : 37 ≤ p6) (hp6_le : p6 ≤ 59)
    (hp7 : p7.Prime) (h67 : p6 < p7) (hp7_le : p7 ≤ 59)
    (hp8 : p8.Prime) (h78 : p7 < p8) (hp8_le : p8 ≤ 59) :
    let M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
    ∃ SA8, Covers M 35 SA8 ∧ 142564 ≤ SA8 ∧ 5 * M ≤ 7 * SA8 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hp31 : Nat.Prime 31 := by decide
  set a0 := 13 * 19 * 29
  have hcov0 : Covers (a0 * 3 ^ 3) 35 142564 := by
    have : a0 * 3 ^ 3 = 193401 := by decide
    rw [this]; exact base_covers_193401
  have hcov1 : Covers (a0 * 3 ^ e1) 35 (3 ^ (e1 - 3) * 142564) := by
    have h := mul_lift_iter (u := a0) (p := 3) (k := 3) (L := 35) (U := 142564) (R := 14)
      (by decide) hp3 (by decide) resCovers_3_B (by decide) hcov0 (e1 - 3)
    have : 3 + (e1 - 3) = e1 := by omega
    rwa [this] at h
  set SA1 := 3 ^ (e1 - 3) * 142564
  have hSA1_ge : 142564 ≤ SA1 := Nat.le_mul_of_pos_left 142564 (pow_pos (by decide) _)
  set a1 := 3 ^ e1 * 19 * 29
  have ha1_ne : a1 ≠ 0 := by positivity
  have hcop1 : a1.Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).pow_left e1).mul_left (by decide)).mul_left (by decide)
  have hrc1 : ResCovers a1 13 47 := by
    refine resCovers_mono_dvd ha1_ne ?_ resCovers_13_B
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd3 19) 29
  have hcov1' : Covers (a1 * 13 ^ 1) 35 SA1 := by
    have : a1 * 13 ^ 1 = a0 * 3 ^ e1 := by dsimp [a1, a0]; ring
    rw [this]; exact hcov1
  have hcov2 : Covers (a1 * 13 ^ e2) 35 (13 ^ (e2 - 1) * SA1) := by
    have h := mul_lift_iter (u := a1) (p := 13) (k := 1) (L := 35) (U := SA1) (R := 47)
      ha1_ne hp13 hcop1 hrc1 (by omega) hcov1' (e2 - 1)
    have : 1 + (e2 - 1) = e2 := by omega
    rwa [this] at h
  set SA2 := 13 ^ (e2 - 1) * SA1
  have hSA2_ge : 142564 ≤ SA2 := le_trans hSA1_ge (Nat.le_mul_of_pos_left SA1 (pow_pos (by decide) _))
  set a2 := 3 ^ e1 * 13 ^ e2 * 29
  have ha2_ne : a2 ≠ 0 := by positivity
  have hcop2 : a2.Coprime 19 :=
    (((by decide : Nat.Coprime 3 19).pow_left e1).mul_left ((by decide : Nat.Coprime 13 19).pow_left e2)).mul_left (by decide)
  have hrc2 : ResCovers a2 19 53 := by
    refine resCovers_mono_dvd ha2_ne ?_ resCovers_19_B
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    have hd13 : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hd3 hd13) 29
  have hcov2' : Covers (a2 * 19 ^ 1) 35 SA2 := by
    have : a2 * 19 ^ 1 = a1 * 13 ^ e2 := by dsimp [a2, a1]; ring
    rw [this]; exact hcov2
  have hcov3 : Covers (a2 * 19 ^ e3) 35 (19 ^ (e3 - 1) * SA2) := by
    have h := mul_lift_iter (u := a2) (p := 19) (k := 1) (L := 35) (U := SA2) (R := 53)
      ha2_ne hp19 hcop2 hrc2 (by omega) hcov2' (e3 - 1)
    have : 1 + (e3 - 1) = e3 := by omega
    rwa [this] at h
  set SA3 := 19 ^ (e3 - 1) * SA2
  have hSA3_ge : 142564 ≤ SA3 := le_trans hSA2_ge (Nat.le_mul_of_pos_left SA2 (pow_pos (by decide) _))
  set a3 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3
  have ha3_ne : a3 ≠ 0 := by positivity
  have hcop3 : a3.Coprime 29 :=
    (((by decide : Nat.Coprime 3 29).pow_left e1).mul_left ((by decide : Nat.Coprime 13 29).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 19 29).pow_left e3)
  have hrc3 : ResCovers a3 29 63 := by
    refine resCovers_mono_dvd ha3_ne ?_ resCovers_29_B
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hd3 (dvd_pow_self 13 (by omega))) (dvd_pow_self 19 (by omega))
  have hcov3' : Covers (a3 * 29 ^ 1) 35 SA3 := by
    have : a3 * 29 ^ 1 = a2 * 19 ^ e3 := by dsimp [a3, a2]; ring
    rw [this]; exact hcov3
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4) 35 (29 ^ (e4 - 1) * SA3) := by
    have h := mul_lift_iter (u := a3) (p := 29) (k := 1) (L := 35) (U := SA3) (R := 63)
      ha3_ne hp29 hcop3 hrc3 (by omega) hcov3' (e4 - 1)
    have : 1 + (e4 - 1) = e4 := by omega
    rwa [this] at h
  set M4 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4
  set SA4 := 29 ^ (e4 - 1) * SA3
  have hSA4_ge : 142564 ≤ SA4 := le_trans hSA3_ge (Nat.le_mul_of_pos_left SA3 (pow_pos (by decide) _))
  have hM4_ratio : 5 * M4 ≤ 7 * SA4 := by
    have hM4_eq : M4 = 193401 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 29 ^ (e4 - 1)) := by
      have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = 13 * 13 ^ (e2 - 1) := by ring
      have h3 : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = 19 * 19 ^ (e3 - 1) := by ring
      have h4 : 29 ^ e4 = 29 * 29 ^ (e4 - 1) := by calc 29 ^ e4 = 29 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = 29 * 29 ^ (e4 - 1) := by ring
      dsimp [M4]; rw [h1, h2, h3, h4]; ring
    have hSA4_eq : SA4 = 142564 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 29 ^ (e4 - 1)) := by
      dsimp [SA4, SA3, SA2, SA1]; ring
    rw [hM4_eq, hSA4_eq]
    have hbase : 5 * 193401 ≤ 7 * 142564 := by decide
    have := Nat.mul_le_mul_right (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 29 ^ (e4 - 1)) hbase
    linarith
  have hM4_ne : M4 ≠ 0 := by positivity
  have hcop_M4 : ∀ q, q.Prime → 31 ≤ q → M4.Coprime q := fun q hq hq31 =>
    (((cop_p hp3 hq (by omega)).pow_left e1).mul_left ((cop_p hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p hp19 hq (by omega)).pow_left e3) |>.mul_left ((cop_p hp29 hq (by omega)).pow_left e4)
  have hcov5 := lift_prime_pow hM4_ne hp31 (hcop_M4 31 hp31 (le_refl 31))
    (by decide) (by omega) (by omega) hcov4 e5
  set M5 := M4 * 31 ^ e5; set SA5 := SA4 * powSum 31 e5
  have hSA5_ge : 142564 ≤ SA5 := le_trans hSA4_ge (Nat.le_mul_of_pos_right SA4 (powSum_pos 31 e5))
  have hM5_ne : M5 ≠ 0 := by positivity
  have hcov6 := lift_prime_pow hM5_ne hp6
    ((hcop_M4 p6 hp6 (by omega)).mul_left ((cop_p hp31 hp6 (by omega)).pow_left e5))
    (by decide) (by omega) (by omega) hcov5 e6
  set M6 := M5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
  have hSA6_ge : 142564 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right SA5 (powSum_pos p6 e6))
  have hM6_ne : M6 ≠ 0 := Nat.mul_ne_zero hM5_ne (pow_ne_zero _ hp6.ne_zero)
  have hcov7 := lift_prime_pow hM6_ne hp7
    (((hcop_M4 p7 hp7 (by omega)).mul_left ((cop_p hp31 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp7 (by omega)).pow_left e6))
    (by decide) (by omega) (by omega) hcov6 e7
  set M7 := M6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : 142564 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
  have hM7_ne : M7 ≠ 0 := Nat.mul_ne_zero hM6_ne (pow_ne_zero _ hp7.ne_zero)
  have hcov8 := lift_prime_pow hM7_ne hp8
    ((((hcop_M4 p8 hp8 (by omega)).mul_left ((cop_p hp31 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp8 (by omega)).pow_left e7))
    (by decide) (by omega) (by omega) hcov7 e8
  set M8 := M7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : 142564 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
  have hM8_ratio : 5 * M8 ≤ 7 * SA8 := by
    have h5 : 5 * M5 ≤ 7 * SA5 := by
      calc 5 * M5 = (5 * M4) * 31 ^ e5 := by dsimp [M5]; ring
        _ ≤ (7 * SA4) * powSum 31 e5 := Nat.mul_le_mul hM4_ratio (pow_le_powSum 31 e5)
        _ = 7 * SA5 := by dsimp [SA5]; ring
    have h6 : 5 * M6 ≤ 7 * SA6 := by
      calc 5 * M6 = (5 * M5) * p6 ^ e6 := by dsimp [M6]; ring
        _ ≤ (7 * SA5) * powSum p6 e6 := Nat.mul_le_mul h5 (pow_le_powSum p6 e6)
        _ = 7 * SA6 := by dsimp [SA6]; ring
    have h7 : 5 * M7 ≤ 7 * SA7 := by
      calc 5 * M7 = (5 * M6) * p7 ^ e7 := by dsimp [M7]; ring
        _ ≤ (7 * SA6) * powSum p7 e7 := Nat.mul_le_mul h6 (pow_le_powSum p7 e7)
        _ = 7 * SA7 := by dsimp [SA7]; ring
    calc 5 * M8 = (5 * M7) * p8 ^ e8 := by dsimp [M8]; ring
      _ ≤ (7 * SA7) * powSum p8 e8 := Nat.mul_le_mul h7 (pow_le_powSum p8 e8)
      _ = 7 * SA8 := by dsimp [SA8]; ring
  exact ⟨SA8, hcov8, hSA8_ge, hM8_ratio⟩

private lemma solve_caseB {p4 p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp9 : p9.Prime) (hp9_odd : Odd p9)
    (hp4_ge : 29 ≤ p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (ha : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Abundant)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors,
      d.Deficient) :
    (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Pseudoperfect := by
  by_contra hnot_pp
  set M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set n := M * p9 ^ e9
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos hp3.pos e1) (pow_pos hp13.pos e2)) (pow_pos hp19.pos e3)) (pow_pos hp4.pos e4))
      (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum p4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 :=
    sigma_prod_8 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8
      (by decide) (by decide) (by omega) h45 h56 h67 h78
  have hcopM_p9 : M.Coprime p9 :=
    (((((((cop_p hp3 hp9 (by omega)).pow_left e1).mul_left ((cop_p hp13 hp9 (by omega)).pow_left e2)).mul_left
      ((cop_p hp19 hp9 (by omega)).pow_left e3)).mul_left ((cop_p hp4 hp9 (by omega)).pow_left e4)).mul_left
      ((cop_p hp5 hp9 (by omega)).pow_left e5)).mul_left ((cop_p hp6 hp9 (by omega)).pow_left e6)).mul_left
      ((cop_p hp7 hp9 (by omega)).pow_left e7) |>.mul_left ((cop_p hp8 hp9 (by omega)).pow_left e8)
  have hsig_n : sigma 1 n = sigma 1 M * powSum p9 e9 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p9.pow_right e9), sigma_one_apply_prime_pow hp9]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma ha
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum p4 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    simpa only [n, M, hsig_n, hsig_M] using hab_n
  -- Force p4 = 29, p5 = 31, p8 <= 59
  have hp4_eq : p4 = 29 := by
    by_contra hne
    have h4 : 31 ≤ p4 := prime_ge_31 hp4 (by omega)
    have h5 : 37 ≤ p5 := prime_ge_37 hp5 (by omega)
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) h4
      (by decide) h5 (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab_exp (by decide)
  subst hp4_eq
  have hp5_ge : 31 ≤ p5 := prime_ge_31 hp5 h45
  have hp5_eq : p5 = 31 := by
    by_contra hne
    have h5 : 37 ≤ p5 := prime_ge_37 hp5 (by omega)
    have h6 : 41 ≤ p6 := prime_ge_41 hp6 (by omega)
    have h7 : 43 ≤ p7 := prime_ge_43 hp7 (by omega)
    have h8 : 47 ≤ p8 := prime_ge_47 hp8 (by omega)
    have h9 : 53 ≤ p9 := prime_ge_53 hp9 (by omega)
    exact abundant_contra_9 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 29)
      (by decide) h5 (by decide) h6 (by decide) h7 (by decide) h8 (by decide) h9 hab_exp (by decide)
  subst hp5_eq
  have hp6_ge : 37 ≤ p6 := prime_ge_37 hp6 h56
  have hp7_ge : 41 ≤ p7 := prime_ge_41 hp7 (by omega)
  have hp8_ge : 43 ≤ p8 := prime_ge_43 hp8 (by omega)
  have h89_2 : p8 + 2 ≤ p9 := odd_prime_ge_add2 hp8_odd hp9_odd h89
  have hp8_le : p8 ≤ 59 := by
    by_contra hgt; push Not at hgt
    have h8 : 61 ≤ p8 := by rcases hp8_odd with ⟨k, rfl⟩; omega
    have h9 : 63 ≤ p9 := by omega
    exact abundant_contra_9 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) hp6_ge (by decide) hp7_ge (by decide) h8 (by decide) h9 hab_exp (by decide)
  -- Excess E < n (in fact 10 * sigma 1 n < 21 * n)
  have h10_21 : 10 * sigma 1 n < 21 * n := by
    have hup := upper_ratio_9 e1 e2 e3 e4 e5 e6 e7 e8 e9 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 29)
      (by decide) (le_refl 31) (by decide) hp6_ge (by decide) hp7_ge (by decide) hp8_ge (by decide) (by omega : 45 ≤ p9)
    have hsig_eq : sigma 1 n = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 *
        powSum 31 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
      rw [hsig_n, hsig_M]
    rw [← hsig_eq] at hup
    have hD : (3 - 1) * (13 - 1) * (19 - 1) * (29 - 1) * (31 - 1) * (37 - 1) * (41 - 1) * (43 - 1) * (45 - 1) =
        965667225600 := by decide
    have hQ : 3 * 13 * 19 * 29 * 31 * 37 * 41 * 43 * 45 = 1955439797805 := by decide
    have hcmp : 10 * 1955439797805 < 21 * 965667225600 := by decide
    have hn_pos : 0 < n := Nat.mul_pos hMpos (pow_pos hp9.pos e9)
    rw [hD, hQ] at hup
    have h1 : 10 * sigma 1 n * 965667225600 ≤ 10 * (n * 1955439797805) := by
      have hup' : sigma 1 n * 965667225600 ≤ n * 1955439797805 := hup
      linarith
    have h2 : 10 * (n * 1955439797805) < 21 * n * 965667225600 := by
      calc 10 * (n * 1955439797805) = n * (10 * 1955439797805) := by ring
        _ < n * (21 * 965667225600) := Nat.mul_lt_mul_of_pos_left hcmp hn_pos
        _ = 21 * n * 965667225600 := by ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hE35 : 35 ≤ E
  · rcases covers_M_from_35 e5 e6 e7 e8 he1 he2 he3 he4 hp6 hp6_ge (by omega) hp7 h67 (by omega) hp8 h78 hp8_le with
      ⟨SA8, hcov8, hSA8_ge, hSA8_ratio⟩
    have hM_ge : 391087959561 ≤ M := by
      have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
      have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
      have h3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
      have h4 : 29 ≤ 29 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 29) he4)
      have h5 : 31 ≤ 31 ^ e5 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 31) he5)
      have h6 : 37 ≤ p6 ^ e6 := le_trans hp6_ge (le_trans (by simp) (Nat.pow_le_pow_right hp6.pos he6))
      have h7 : 41 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7))
      have h8 : 43 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8))
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
      exact le_trans (by decide) hm
    have hp9_le : p9 ≤ 2556969539 := by
      have hp9_pow : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
      have h1 : 391087959561 * p9 ≤ M * p9 ^ e9 := Nat.mul_le_mul hM_ge hp9_pow
      have hbound' : M * p9 ^ e9 < 10 ^ 21 := hbound
      omega
    have hcond9 : 35 * (p9 + 1) ≤ SA8 + 1 := by omega
    have hcov9 := lift_prime_pow (Nat.ne_of_gt hMpos) hp9 hcopM_p9 (by decide) (by omega) hcond9 hcov8 e9
    have hn_le : 5 * n ≤ 7 * (SA8 * powSum p9 e9) := by
      calc 5 * n = (5 * M) * p9 ^ e9 := by dsimp [n]; ring
        _ ≤ (7 * SA8) * powSum p9 e9 := Nat.mul_le_mul hSA8_ratio (pow_le_powSum p9 e9)
        _ = 7 * (SA8 * powSum p9 e9) := by ring
    have hE_le : E ≤ SA8 * powSum p9 e9 := by dsimp [E]; omega
    rcases hcov9 E hE35 hE_le with ⟨T, hTsub, hTsum⟩
    exact hnot_pp (pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum)
  · have hE_lt : E < 35 := Nat.lt_of_not_ge hE35
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hMpos (pow_pos hp9.pos e9))
    have hB_dvd : 5995431 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      have hB : 27 * 13 * 19 * 29 * 31 ∣ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1
          (dvd_pow_self 13 (by omega))) (dvd_pow_self 19 (by omega)))
          (dvd_pow_self 29 (by omega))) (dvd_pow_self 31 (by omega))
      exact dvd_trans hB (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
    have hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E := fun ⟨T, hT, hTs⟩ =>
      hnot_pp (pseudoperfect_of_divisor_sum ha hE_lt_n T hT hTs)
    have hmiss := small_E_not_rep_B hn0 hB_dvd hE_lt hno
    have hM_pd : M ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right M _, by
      have hp9_le_pow : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
      have hp9_gt : 1 < p9 ^ e9 := by have := hp9.two_le; omega
      exact lt_mul_of_one_lt_right hMpos hp9_gt⟩
    have hdefM : sigma 1 M < 2 * M := deficient_sigma (Nat.ne_of_gt hMpos) (hprim M hM_pd)
    rw [hsig_M] at hdefM
    have hq_dvd_n : ∀ q ∈ [27, 13, 19, 29, 31, p6, p7, p8], q ∣ n := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dvd_trans (by decide : 27 ∣ 5995431) hB_dvd
      · exact dvd_trans (by decide : 13 ∣ 5995431) hB_dvd
      · exact dvd_trans (by decide : 19 ∣ 5995431) hB_dvd
      · exact dvd_trans (by decide : 29 ∣ 5995431) hB_dvd
      · exact dvd_trans (by decide : 31 ∣ 5995431) hB_dvd
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    have hnd : ∀ q ∈ [27, 13, 19, 29, 31, p6, p7, p8],
        ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
          powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by
      intro q hq hqdvd
      have hq_sig : q ∣ sigma 1 n := by rw [hsig_n, hsig_M]; exact dvd_mul_of_dvd_left hqdvd _
      have hq_E : q ∣ E := Nat.dvd_sub hq_sig (dvd_mul_of_dvd_right (hq_dvd_n q hq) 2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · have hle := Nat.le_of_dvd (by rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega) hq_E
        rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega
      · have hle := Nat.le_of_dvd (by rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega) hq_E
        rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega
      · have hle := Nat.le_of_dvd (by rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega) hq_E
        rcases hmiss with h | h | h | h | h | h | h | h | h | h <;> omega
    have hgt_pref : 2 * (2 * 12 * 18 * 28 * 30 * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 1)) <
        3 * 13 * 19 * 29 * 31 * p6 * p7 * p8 * (p8 + 2) := by
      by_contra hle; push Not at hle
      have hfail : 3 * 13 * 19 * 29 * 31 * p6 * p7 * p8 * (p8 + 2) ≤
          2 * ((3 - 1) * (13 - 1) * (19 - 1) * (29 - 1) * (31 - 1) * (p6 - 1) * (p7 - 1) * (p8 - 1) * (p8 + 2 - 1)) := by
        have : p8 + 2 - 1 = p8 + 1 := by omega
        rw [this]; exact hle
      exact abundant_contra_9 hp3 hp13 hp19 hp4 hp5 hp6 hp7 hp8 hp9
        (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 29)
        (by decide) (le_refl 31) hp6.two_le (le_refl p6) hp7.two_le (le_refl p7) hp8.two_le (le_refl p8)
        (by omega) h89_2 hab_exp hfail
    have hpref : (p6, p7, p8) ∈ prefB :=
      mem_prefB (prime_mem_primes37To59 hp6 hp6_ge (by omega))
        (prime_mem_primes37To59 hp7 (by omega) (by omega))
        (prime_mem_primes37To59 hp8 (by omega) hp8_le) h67 h78 hgt_pref
    have hge35 := small_E_impossible_B he1 he2 he3 he4 he5 hp6 hp6_ge he6 hp7 hp7_ge he7
      hp8 hp8_odd hp8_ge he8 hpref hp9 hp9_odd h89_2 he9 hbound hdefM hab_exp hnd
    have hE_eq : E = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 29 e4 * powSum 31 e5 *
        powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 29 ^ e4 * 31 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      dsimp [E, n, M]; rw [hsig_n, hsig_M]
    omega

/- ### Part 8: Case CD (p3 = 19, p4 = 23, not (p5 = 29 and p6 = 31)) -/

private def smallDivsCD : List ℕ := [1, 3, 9, 13, 19, 23, 27]

private def checkSmallDivsCD : Bool :=
  let b := ssBits smallDivsCD
  (List.range 39).all fun x =>
    if x == 2 || x == 5 || x == 6 || x == 7 || x == 8 ||
       x == 11 || x == 15 || x == 18 || x == 21 || x == 34 || x == 38
    then true
    else b.testBit x

private lemma checkSmallDivsCD_ok : checkSmallDivsCD = true := by decide +kernel
private lemma smallDivsCD_nodup : smallDivsCD.Nodup := by decide
private lemma smallDivsCD_dvd : ∀ d ∈ smallDivsCD, d ∣ 153387 := by decide

private lemma small_E_not_rep_CD {n E : ℕ} (hn0 : n ≠ 0) (hB : 153387 ∣ n)
    (hElt : E < 39) (hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E) :
    E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 11 ∨ E = 15 ∨ E = 18 ∨ E = 21 ∨ E = 34 ∨ E = 38 := by
  by_contra hnot
  have h1 := List.all_eq_true.mp checkSmallDivsCD_ok E (List.mem_range.mpr hElt)
  have hcond : (E == 2 || E == 5 || E == 6 || E == 7 || E == 8 ||
      E == 11 || E == 15 || E == 18 || E == 21 || E == 34 || E == 38) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound smallDivsCD smallDivsCD_nodup E h1 with ⟨T, hTsub, hTsum⟩
  apply hno
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (smallDivsCD_dvd d (List.mem_toFinset.mp (hTsub hd))) hB, hn0⟩

private def primes29To89 : List ℕ :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private lemma prime_mem_primes29To89 {q : ℕ} (hq : q.Prime) (hlo : 29 ≤ q) (hhi : q ≤ 89) :
    q ∈ primes29To89 := by
  have hnd : ∀ d, 2 ≤ d → d ≤ 7 → q % d ≠ 0 := by
    intro d hd2 hd7 h0
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hall : (List.range 90).all (fun x =>
      if 29 ≤ x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0
      then x ∈ primes29To89 else true) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr (by omega))
  have hc : (decide (29 ≤ q) && (q % 2 != 0) && (q % 3 != 0) &&
      (q % 5 != 0) && (q % 7 != 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨hlo, hnd 2 (by decide) (by decide)⟩, hnd 3 (by decide) (by decide)⟩,
      hnd 5 (by decide) (by decide)⟩, hnd 7 (by decide) (by decide)⟩
  rw [hc] at h1
  simpa using h1

private def checkMS_CD (M S p5 p6 p7 p8 : ℕ) : Bool :=
  if 2 * M ≤ S then true
  else
    let D := 2 * M - S
    if 2 * M ≤ D * (p8 + 2) then true
    else if S % 27 == 0 || S % 13 == 0 || S % 23 == 0 ||
            S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0 then true
    else
      let r := S % D
      (if r == 0 then 39 ≤ D else 39 ≤ r) &&
      allOddP9 39 M S D 500 (p8 + 2)

private lemma checkMS_CD_sound {M S p5 p6 p7 p8 p9 e9 : ℕ}
    (hMpos : 0 < M) (hdef : S < 2 * M)
    (hp8_odd : Odd p8) (hp9_prime : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : M * p9 ^ e9 < LIMIT)
    (hab : 2 * (M * p9 ^ e9) < S * powSum p9 e9)
    (hnd27 : S % 27 ≠ 0) (hnd13 : S % 13 ≠ 0) (hnd23 : S % 23 ≠ 0)
    (hnd5 : S % p5 ≠ 0) (hnd6 : S % p6 ≠ 0) (hnd7 : S % p7 ≠ 0) (hnd8 : S % p8 ≠ 0)
    (hok : checkMS_CD M S p5 p6 p7 p8 = true) :
    39 ≤ S * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  set D := 2 * M - S
  have hDp8 : D * (p8 + 2) < 2 * M := by
    have hab' : (2 * M) * p9 ^ e9 < S * powSum p9 e9 := by
      have h : (2 * M) * p9 ^ e9 = 2 * (M * p9 ^ e9) := by ring
      exact h.symm ▸ hab
    have h1 := mul_ratio_step (A := 2 * M) (B := S) (e := e9) hp9_prime (by omega : 2 ≤ p8 + 2) h89 hab'
    have hsub : p8 + 2 - 1 = p8 + 1 := by omega
    rw [hsub] at h1
    have h2 : 2 * M * (p8 + 1) + 2 * M = 2 * M * (p8 + 2) := by ring
    have h3 : D * (p8 + 2) + S * (p8 + 2) = 2 * M * (p8 + 2) := by
      have : D + S = 2 * M := by dsimp [D]; omega
      calc D * (p8 + 2) + S * (p8 + 2) = (D + S) * (p8 + 2) := by ring
        _ = 2 * M * (p8 + 2) := by rw [this]
    omega
  have hcond1 : ¬ (2 * M ≤ S) := by omega
  have hcond2 : ¬ (2 * M ≤ D * (p8 + 2)) := by omega
  have hcond3 : (S % 27 == 0 || S % 13 == 0 || S % 23 == 0 ||
      S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨hnd27, hnd13⟩, hnd23⟩, hnd5⟩, hnd6⟩, hnd7⟩, hnd8⟩
  dsimp only [checkMS_CD] at hok
  simp only [hcond1, ↓reduceIte] at hok
  change (if 2 * M ≤ D * (p8 + 2) then true
    else if (S % 27 == 0 || S % 13 == 0 || S % 23 == 0 ||
        S % p5 == 0 || S % p6 == 0 || S % p7 == 0 || S % p8 == 0) = true then true
    else (if (S % D == 0) = true then decide (39 ≤ D) else decide (39 ≤ S % D)) &&
      allOddP9 39 M S D 500 (p8 + 2)) = true at hok
  rw [if_neg hcond2, hcond3] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  exact checkMS_core hMpos hdef hp8_odd hp9_prime hp9_odd h89 he9 hbound hab hok.1 hok.2

private def checkN4_CD (n4 s4 : ℕ) : Bool :=
  if s4 % 27 == 0 || s4 % 13 == 0 || s4 % 23 == 0 then true
  else if s4 * 29 * 37 * 41 * 43 * 45 ≤ 2 * n4 * 28 * 36 * 40 * 42 * 44 then true
  else
    primes29To89.all fun p5 =>
      if s4 % p5 == 0 then true
      else if s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) ≤
          2 * n4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) then true
      else
        allPow p5 (LIMIT / (n4 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8))) (fun pe5 ps5 =>
          let n5 := n4 * pe5; let s5 := s4 * ps5
          if s5 % 27 == 0 || s5 % 13 == 0 || s5 % 23 == 0 || s5 % p5 == 0 then true
          else
            primes29To89.all fun p6 =>
              if p6 ≤ p5 || (p5 == 29 && p6 == 31) then true
              else if s5 % p6 == 0 then true
              else if s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) ≤
                  2 * n5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) then true
              else
                allPow p6 (LIMIT / (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6))) (fun pe6 ps6 =>
                  let n6 := n5 * pe6; let s6 := s5 * ps6
                  if s6 % 27 == 0 || s6 % 13 == 0 || s6 % 23 == 0 || s6 % p5 == 0 || s6 % p6 == 0 then true
                  else
                    primes29To89.all fun p7 =>
                      if p7 ≤ p6 then true
                      else if s6 % p7 == 0 then true
                      else if s6 * p7 * (p7 + 2) * (p7 + 4) ≤
                          2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3) then true
                      else
                        allPow p7 (LIMIT / (n6 * (p7 + 2) * (p7 + 4))) (fun pe7 ps7 =>
                          let n7 := n6 * pe7; let s7 := s6 * ps7
                          if s7 % 27 == 0 || s7 % 13 == 0 || s7 % 23 == 0 ||
                             s7 % p5 == 0 || s7 % p6 == 0 || s7 % p7 == 0 then true
                          else
                            primes29To89.all fun p8 =>
                              if p8 ≤ p7 then true
                              else if s7 % p8 == 0 then true
                              else if s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1) then true
                              else
                                allPow p8 (LIMIT / (n7 * (p8 + 2))) (fun pe8 ps8 =>
                                  checkMS_CD (n7 * pe8) (s7 * ps8) p5 p6 p7 p8) 15 p8 (p8 + 1))
                          15 p7 (p7 + 1))
                  15 p6 (p6 + 1))
          15 p5 (p5 + 1)

private def checkSmallE_CD : Bool :=
  let maxN4 := LIMIT / (29 * 37 * 41 * 43 * 45)
  allPow 3 (maxN4 / (13 * 19 * 23)) (fun pe1 ps1 =>
    if ps1 % 27 == 0 || ps1 % 13 == 0 || ps1 % 23 == 0 then true
    else
    allPow 13 (maxN4 / (pe1 * 19 * 23)) (fun pe2 ps2 =>
      let s2 := ps1 * ps2
      if s2 % 27 == 0 || s2 % 13 == 0 || s2 % 23 == 0 then true
      else
      allPow 19 (maxN4 / (pe1 * pe2 * 23)) (fun pe3 ps3 =>
        let s3 := s2 * ps3
        if s3 % 27 == 0 || s3 % 13 == 0 || s3 % 23 == 0 then true
        else
        allPow 23 (maxN4 / (pe1 * pe2 * pe3)) (fun pe4 ps4 =>
          checkN4_CD (pe1 * pe2 * pe3 * pe4) (s3 * ps4))
          15 23 24)
        15 19 20)
      20 13 14)
    45 27 40

private lemma checkSmallE_CD_ok : checkSmallE_CD = true := by decide +kernel

private lemma small_E_impossible_CD {e1 e2 e3 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp5_ge : 29 ≤ p5) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (h56 : p5 < p6) (hp6_ge : 37 ≤ p6) (hne2931 : ¬ (p5 = 29 ∧ p6 = 31)) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (h67 : p6 < p7) (hp7_ge : 41 ≤ p7) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (h78 : p7 < p8) (hp8_ge : 43 ≤ p8) (hp8_le : p8 ≤ 89) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (hdefM : powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8))
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9)
    (hnd : ∀ q ∈ [27, 13, 23, p5, p6, p7, p8],
      ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8)) :
    39 ≤ powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
  set n4 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4
  set s4 := powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4
  set n5 := n4 * p5 ^ e5; set s5 := s4 * powSum p5 e5
  set n6 := n5 * p6 ^ e6; set s6 := s5 * powSum p6 e6
  set n7 := n6 * p7 ^ e7; set s7 := s6 * powSum p7 e7
  set M := n7 * p8 ^ e8; set S := s7 * powSum p8 e8
  have h56_2 : p5 + 2 ≤ p6 := odd_prime_ge_add2 hp5_odd hp6_odd h56
  have h67_2 : p6 + 2 ≤ p7 := odd_prime_ge_add2 hp6_odd hp7_odd h67
  have h78_2 : p7 + 2 ≤ p8 := odd_prime_ge_add2 hp7_odd hp8_odd h78
  have hpe2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
  have hpe3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
  have hpe4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
  have hpe5 : p5 ≤ p5 ^ e5 := le_trans (by simp) (Nat.pow_le_pow_right hp5.pos he5)
  have hpe6 : p6 ≤ p6 ^ e6 := le_trans (by simp) (Nat.pow_le_pow_right hp6.pos he6)
  have hpe7 : p7 ≤ p7 ^ e7 := le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7)
  have hpe8 : p8 ≤ p8 ^ e8 := le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8)
  have hpe9 : p8 + 2 ≤ p9 ^ e9 := le_trans h89 (le_trans (by simp) (Nat.pow_le_pow_right hp9.pos he9))
  have htail4 : 29 * 37 * 41 * 43 * 45 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans hp5_ge hpe5) (le_trans hp6_ge hpe6)) (le_trans hp7_ge hpe7))
      (le_trans hp8_ge hpe8)) (le_trans (by omega) hpe9)
  have hn4_le : n4 ≤ LIMIT / (29 * 37 * 41 * 43 * 45) :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      have := Nat.mul_le_mul_left n4 htail4
      have h1 : n4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by
        dsimp [M, n7, n6, n5]; ring
      omega)
  have hS_nd : ∀ q ∈ [27, 13, 23, p5, p6, p7, p8], ¬ q ∣ S := hnd
  have hmod_3 : ∀ (a b : ℕ), S = a * b → (a % 27 == 0 || a % 13 == 0 || a % 23 == 0) = false := by
    intro a b hab_eq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hab_eq ▸ hS_nd 23 (by simp))⟩
  have hlim1 : 3 ^ e1 ≤ LIMIT / (29 * 37 * 41 * 43 * 45) / (13 * 19 * 23) :=
    Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1) (Nat.mul_le_mul (Nat.mul_le_mul hpe2 hpe3) hpe4)
      have h1 : 3 ^ e1 * (13 ^ e2 * 19 ^ e3 * 23 ^ e4) = n4 := by dsimp [n4]; ring
      omega)
  have h0 := checkSmallE_CD_ok
  dsimp only [checkSmallE_CD] at h0
  have h1 := allPow_sound_3_27 45 e1 he1 hlim1 h0
  have h1c := hmod_3 (powSum 3 e1) (powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5, s4]; ring)
  rw [h1c] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hlim2 : 13 ^ e2 ≤ LIMIT / (29 * 37 * 41 * 43 * 45) / (3 ^ e1 * 19 * 23) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2) (Nat.mul_le_mul hpe3 hpe4)
      have h1 : 13 ^ e2 * (3 ^ e1 * 19 * 23) = 3 ^ e1 * 13 ^ e2 * (19 * 23) := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * (19 ^ e3 * 23 ^ e4) = n4 := by dsimp [n4]; ring
      omega)
  have h2 := allPow_sound_1 (by decide : 1 ≤ 13) 20 e2 he2 hlim2 h1
  have h2c := hmod_3 (powSum 3 e1 * powSum 13 e2) (powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5, s4]; ring)
  rw [h2c] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hlim3 : 19 ^ e3 ≤ LIMIT / (29 * 37 * 41 * 43 * 45) / (3 ^ e1 * 13 ^ e2 * 23) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have hm := Nat.mul_le_mul_left (3 ^ e1 * 13 ^ e2 * 19 ^ e3) hpe4
      have h1 : 19 ^ e3 * (3 ^ e1 * 13 ^ e2 * 23) = 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 := by ring
      have h2 : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 = n4 := rfl
      omega)
  have h3 := allPow_sound_1 (by decide : 1 ≤ 19) 15 e3 he3 hlim3 h2
  have h3c := hmod_3 (powSum 3 e1 * powSum 13 e2 * powSum 19 e3) (powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5, s4]; ring)
  rw [h3c] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
  have hlim4 : 23 ^ e4 ≤ LIMIT / (29 * 37 * 41 * 43 * 45) / (3 ^ e1 * 13 ^ e2 * 19 ^ e3) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      have h1 : 23 ^ e4 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3) = n4 := by dsimp [n4]; ring
      omega)
  have h4 := allPow_sound_1 (by decide : 1 ≤ 23) 15 e4 he4 hlim4 h3
  -- Unpack checkN4_CD n4 s4
  have h4c := hmod_3 s4 (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) (by dsimp [S, s7, s6, s5]; ring)
  have hab' : 2 * (M * p9 ^ e9) < 1 * (S * powSum p9 e9) := by simpa only [one_mul] using hab
  have hr4_min : 2 * n4 * 28 * 36 * 40 * 42 * 44 < s4 * 29 * 37 * 41 * 43 * 45 := by
    have t1 := peel_ratio hp9 (by decide : 2 ≤ 45) (by omega) hab'
    have t2 := peel_ratio hp8 (by decide : 2 ≤ 43) hp8_ge t1
    have t3 := peel_ratio hp7 (by decide : 2 ≤ 41) hp7_ge t2
    have t4 := peel_ratio hp6 (by decide : 2 ≤ 37) hp6_ge t3
    have t5 := peel_ratio hp5 (by decide : 2 ≤ 29) hp5_ge t4
    have hL : 2 * n4 * 28 * 36 * 40 * 42 * 44 = 2 * 44 * 42 * 40 * 36 * 28 * n4 := by ring
    have hR : s4 * 29 * 37 * 41 * 43 * 45 = 1 * 45 * 43 * 41 * 37 * 29 * s4 := by ring
    omega
  dsimp only [checkN4_CD] at h4
  change (if (s4 % 27 == 0 || s4 % 13 == 0 || s4 % 23 == 0) = true then true else _) = true at h4
  rw [h4c] at h4; simp only [Bool.false_eq_true, ↓reduceIte] at h4
  rw [if_neg (by omega)] at h4
  -- Step p5
  have hp5_mem : p5 ∈ primes29To89 := prime_mem_primes29To89 hp5 hp5_ge (by omega)
  have h5_all := List.all_eq_true.mp h4 p5 hp5_mem
  have hS4_eq : S = s4 * (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by
    dsimp [S, s7, s6, s5]; ring
  have hs4_p5 : (s4 % p5 == 0) = false := beq_eq_false_iff_ne.mpr (mod_ne_zero_of_mul_ndvd (hS4_eq ▸ hS_nd p5 (by simp)))
  rw [hs4_p5] at h5_all; simp only [Bool.false_eq_true, ↓reduceIte] at h5_all
  have hr4_p5 : ¬ (s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) ≤
      2 * n4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7)) := by
    have t1 := peel_ratio hp9 (by omega : 2 ≤ p5 + 8) (by omega) hab'
    have t2 := peel_ratio hp8 (by omega : 2 ≤ p5 + 6) (by omega) t1
    have t3 := peel_ratio hp7 (by omega : 2 ≤ p5 + 4) (by omega) t2
    have t4 := peel_ratio hp6 (by omega : 2 ≤ p5 + 2) h56_2 t3
    have t5 := peel_ratio hp5 hp5.two_le (le_refl p5) t4
    have hL : 2 * n4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) =
      2 * (p5 + 8 - 1) * (p5 + 6 - 1) * (p5 + 4 - 1) * (p5 + 2 - 1) * (p5 - 1) * n4 := by
      have a1 : p5 + 8 - 1 = p5 + 7 := by omega
      have a2 : p5 + 6 - 1 = p5 + 5 := by omega
      have a3 : p5 + 4 - 1 = p5 + 3 := by omega
      have a4 : p5 + 2 - 1 = p5 + 1 := by omega
      rw [a1, a2, a3, a4]; ring
    have hR : s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) =
      1 * (p5 + 8) * (p5 + 6) * (p5 + 4) * (p5 + 2) * p5 * s4 := by ring
    omega
  rw [if_neg hr4_p5] at h5_all
  have hn4_pos : 0 < n4 := by
    dsimp [n4]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2))
      (pow_pos (by decide) e3)) (pow_pos (by decide) e4)
  have hlim5 : p5 ^ e5 ≤ LIMIT / (n4 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) :=
    Nat.le_div_iff_mul_le (by positivity) |>.mpr (by
      have hm := Nat.mul_le_mul_left n5 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans h56_2 hpe6) (le_trans (by omega : p5 + 4 ≤ p7) hpe7))
        (le_trans (by omega : p5 + 6 ≤ p8) hpe8)) (le_trans (by omega : p5 + 8 ≤ p8 + 2) hpe9))
      have h1 : p5 ^ e5 * (n4 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) =
        n5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8)) := by dsimp [n5]; ring
      have h2 : n5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M, n7, n6]; ring
      omega)
  have h5 := allPow_sound_1 hp5.pos 15 e5 he5 hlim5 h5_all
  have hS5_eq : S = s5 * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by dsimp [S, s7, s6]; ring
  have h5c : (s5 % 27 == 0 || s5 % 13 == 0 || s5 % 23 == 0 || s5 % p5 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS5_eq ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS5_eq ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5_eq ▸ hS_nd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS5_eq ▸ hS_nd p5 (by simp))⟩
  change (if (s5 % 27 == 0 || s5 % 13 == 0 || s5 % 23 == 0 || s5 % p5 == 0) = true then true else _) = true at h5
  rw [h5c] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
  -- Step p6
  have hp6_mem : p6 ∈ primes29To89 := prime_mem_primes29To89 hp6 (by omega) (by omega)
  have h6_all := List.all_eq_true.mp h5 p6 hp6_mem
  have h6_skip : (decide (p6 ≤ p5) || (p5 == 29 && p6 == 31)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨by omega, ?_⟩
    by_cases h29 : p5 = 29
    · exact Or.inr (fun h31 => hne2931 ⟨h29, h31⟩)
    · exact Or.inl h29
  rw [h6_skip] at h6_all; simp only [Bool.false_eq_true, ↓reduceIte] at h6_all
  have hs5_p6 : (s5 % p6 == 0) = false := beq_eq_false_iff_ne.mpr (mod_ne_zero_of_mul_ndvd (hS5_eq ▸ hS_nd p6 (by simp)))
  rw [hs5_p6] at h6_all; simp only [Bool.false_eq_true, ↓reduceIte] at h6_all
  have hr5_p6 : ¬ (s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) ≤
      2 * n5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5)) := by
    have t1 := peel_ratio hp9 (by omega : 2 ≤ p6 + 6) (by omega) hab'
    have t2 := peel_ratio hp8 (by omega : 2 ≤ p6 + 4) (by omega) t1
    have t3 := peel_ratio hp7 (by omega : 2 ≤ p6 + 2) h67_2 t2
    have t4 := peel_ratio hp6 hp6.two_le (le_refl p6) t3
    have hL : 2 * n5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) =
      2 * (p6 + 6 - 1) * (p6 + 4 - 1) * (p6 + 2 - 1) * (p6 - 1) * n5 := by
      have a1 : p6 + 6 - 1 = p6 + 5 := by omega
      have a2 : p6 + 4 - 1 = p6 + 3 := by omega
      have a3 : p6 + 2 - 1 = p6 + 1 := by omega
      rw [a1, a2, a3]; ring
    have hR : s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) =
      1 * (p6 + 6) * (p6 + 4) * (p6 + 2) * p6 * s5 := by ring
    omega
  rw [if_neg hr5_p6] at h6_all
  have hn5_pos : 0 < n5 := Nat.mul_pos hn4_pos (pow_pos hp5.pos e5)
  have hlim6 : p6 ^ e6 ≤ LIMIT / (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6)) :=
    Nat.le_div_iff_mul_le (by positivity) |>.mpr (by
      have hm := Nat.mul_le_mul_left n6 (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans h67_2 hpe7) (le_trans (by omega : p6 + 4 ≤ p8) hpe8))
        (le_trans (by omega : p6 + 6 ≤ p8 + 2) hpe9))
      have h1 : p6 ^ e6 * (n5 * (p6 + 2) * (p6 + 4) * (p6 + 6)) =
        n6 * ((p6 + 2) * (p6 + 4) * (p6 + 6)) := by dsimp [n6]; ring
      have h2 : n6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M, n7]; ring
      omega)
  have h6 := allPow_sound_1 hp6.pos 15 e6 he6 hlim6 h6_all
  have hS6_eq : S = s6 * (powSum p7 e7 * powSum p8 e8) := by dsimp [S, s7]; ring
  have h6c : (s6 % 27 == 0 || s6 % 13 == 0 || s6 % 23 == 0 || s6 % p5 == 0 || s6 % p6 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd p5 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd p6 (by simp))⟩
  change (if (s6 % 27 == 0 || s6 % 13 == 0 || s6 % 23 == 0 || s6 % p5 == 0 || s6 % p6 == 0) = true then true else _) = true at h6
  rw [h6c] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
  -- Step p7
  have hp7_mem : p7 ∈ primes29To89 := prime_mem_primes29To89 hp7 (by omega) (by omega)
  have h7_all := List.all_eq_true.mp h6 p7 hp7_mem
  rw [if_neg (by omega : ¬ p7 ≤ p6)] at h7_all
  have hs6_p7 : (s6 % p7 == 0) = false := beq_eq_false_iff_ne.mpr (mod_ne_zero_of_mul_ndvd (hS6_eq ▸ hS_nd p7 (by simp)))
  rw [hs6_p7] at h7_all; simp only [Bool.false_eq_true, ↓reduceIte] at h7_all
  have hr6_p7 : ¬ (s6 * p7 * (p7 + 2) * (p7 + 4) ≤ 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3)) := by
    have t1 := peel_ratio hp9 (by omega : 2 ≤ p7 + 4) (by omega) hab'
    have t2 := peel_ratio hp8 (by omega : 2 ≤ p7 + 2) h78_2 t1
    have t3 := peel_ratio hp7 hp7.two_le (le_refl p7) t2
    have hL : 2 * n6 * (p7 - 1) * (p7 + 1) * (p7 + 3) =
      2 * (p7 + 4 - 1) * (p7 + 2 - 1) * (p7 - 1) * n6 := by
      have a1 : p7 + 4 - 1 = p7 + 3 := by omega
      have a2 : p7 + 2 - 1 = p7 + 1 := by omega
      rw [a1, a2]; ring
    have hR : s6 * p7 * (p7 + 2) * (p7 + 4) = 1 * (p7 + 4) * (p7 + 2) * p7 * s6 := by ring
    omega
  rw [if_neg hr6_p7] at h7_all
  have hn6_pos : 0 < n6 := Nat.mul_pos hn5_pos (pow_pos hp6.pos e6)
  have hlim7 : p7 ^ e7 ≤ LIMIT / (n6 * (p7 + 2) * (p7 + 4)) :=
    Nat.le_div_iff_mul_le (by positivity) |>.mpr (by
      have hm := Nat.mul_le_mul_left n7 (Nat.mul_le_mul (le_trans h78_2 hpe8)
        (le_trans (by omega : p7 + 4 ≤ p8 + 2) hpe9))
      have h1 : p7 ^ e7 * (n6 * (p7 + 2) * (p7 + 4)) = n7 * ((p7 + 2) * (p7 + 4)) := by dsimp [n7]; ring
      have h2 : n7 * (p8 ^ e8 * p9 ^ e9) = M * p9 ^ e9 := by dsimp [M]; ring
      omega)
  have h7 := allPow_sound_1 hp7.pos 15 e7 he7 hlim7 h7_all
  have hS7_eq : S = s7 * powSum p8 e8 := rfl
  have h7c : (s7 % 27 == 0 || s7 % 13 == 0 || s7 % 23 == 0 ||
      s7 % p5 == 0 || s7 % p6 == 0 || s7 % p7 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd 27 (by simp)),
      mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd 13 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd 23 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd p5 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd p6 (by simp))⟩,
      mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd p7 (by simp))⟩
  change (if (s7 % 27 == 0 || s7 % 13 == 0 || s7 % 23 == 0 ||
      s7 % p5 == 0 || s7 % p6 == 0 || s7 % p7 == 0) = true then true else _) = true at h7
  rw [h7c] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
  -- Step p8
  have hp8_mem : p8 ∈ primes29To89 := prime_mem_primes29To89 hp8 (by omega) hp8_le
  have h8_all := List.all_eq_true.mp h7 p8 hp8_mem
  rw [if_neg (by omega : ¬ p8 ≤ p7)] at h8_all
  have hs7_p8 : (s7 % p8 == 0) = false := beq_eq_false_iff_ne.mpr (mod_ne_zero_of_mul_ndvd (hS7_eq ▸ hS_nd p8 (by simp)))
  rw [hs7_p8] at h8_all; simp only [Bool.false_eq_true, ↓reduceIte] at h8_all
  have hr7_p8 : ¬ (s7 * p8 * (p8 + 2) ≤ 2 * n7 * (p8 - 1) * (p8 + 1)) := by
    have t1 := peel_ratio hp9 (by omega : 2 ≤ p8 + 2) h89 hab'
    have t2 := peel_ratio hp8 hp8.two_le (le_refl p8) t1
    have hL : 2 * n7 * (p8 - 1) * (p8 + 1) = 2 * (p8 + 2 - 1) * (p8 - 1) * n7 := by
      have : p8 + 2 - 1 = p8 + 1 := by omega
      rw [this]; ring
    have hR : s7 * p8 * (p8 + 2) = 1 * (p8 + 2) * p8 * s7 := by ring
    omega
  rw [if_neg hr7_p8] at h8_all
  have hn7_pos : 0 < n7 := Nat.mul_pos hn6_pos (pow_pos hp7.pos e7)
  have hlim8 : p8 ^ e8 ≤ LIMIT / (n7 * (p8 + 2)) :=
    Nat.le_div_iff_mul_le (Nat.mul_pos hn7_pos (by omega)) |>.mpr (by
      have hm := Nat.mul_le_mul_left M hpe9
      have h1 : p8 ^ e8 * (n7 * (p8 + 2)) = M * (p8 + 2) := by dsimp [M]; ring
      omega)
  have h8 := allPow_sound_1 hp8.pos 15 e8 he8 hlim8 h8_all
  have hMpos : 0 < M := Nat.mul_pos hn7_pos (pow_pos hp8.pos e8)
  have hnd_mod : ∀ q ∈ [27, 13, 23, p5, p6, p7, p8], S % q ≠ 0 := fun q hq h0 =>
    hS_nd q hq (Nat.dvd_of_mod_eq_zero h0)
  exact checkMS_CD_sound hMpos hdefM hp8_odd hp9 hp9_odd h89 he9 hbound hab
    (hnd_mod 27 (by simp)) (hnd_mod 13 (by simp)) (hnd_mod 23 (by simp))
    (hnd_mod p5 (by simp)) (hnd_mod p6 (by simp)) (hnd_mod p7 (by simp)) (hnd_mod p8 (by simp)) h8

private lemma covers_M_from_39 {e1 e2 e3 e4 p5 p6 p7 p8 : ℕ} (e5 e6 e7 e8 : ℕ)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_ge : 29 ≤ p5) (hp5_le : p5 ≤ 89)
    (hp6 : p6.Prime) (h56 : p5 < p6) (hp6_le : p6 ≤ 89)
    (hp7 : p7.Prime) (h67 : p6 < p7) (hp7_le : p7 ≤ 89)
    (hp8 : p8.Prime) (h78 : p7 < p8) (hp8_le : p8 ≤ 89) :
    let M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
    ∃ SA8, Covers M 39 SA8 ∧ 115374 ≤ SA8 ∧ 3 * M ≤ 4 * SA8 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  set a0 := 13 * 19 * 23
  have hcov0 : Covers (a0 * 3 ^ 3) 39 115374 := by
    have : a0 * 3 ^ 3 = 153387 := by decide
    rw [this]; exact base_covers_153387
  have hcov1 : Covers (a0 * 3 ^ e1) 39 (3 ^ (e1 - 3) * 115374) := by
    have h := mul_lift_iter (u := a0) (p := 3) (k := 3) (L := 39) (U := 115374) (R := 14)
      (by decide) hp3 (by decide) resCovers_3_CD (by decide) hcov0 (e1 - 3)
    have : 3 + (e1 - 3) = e1 := by omega
    rwa [this] at h
  set SA1 := 3 ^ (e1 - 3) * 115374
  have hSA1_ge : 115374 ≤ SA1 := Nat.le_mul_of_pos_left 115374 (pow_pos (by decide) _)
  set a1 := 3 ^ e1 * 19 * 23
  have ha1_ne : a1 ≠ 0 := by positivity
  have hcop1 : a1.Coprime 13 :=
    (((by decide : Nat.Coprime 3 13).pow_left e1).mul_left (by decide)).mul_left (by decide)
  have hrc1 : ResCovers a1 13 47 := by
    refine resCovers_mono_dvd ha1_ne ?_ resCovers_13_CD
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd3 19) 23
  have hcov1' : Covers (a1 * 13 ^ 1) 39 SA1 := by
    have : a1 * 13 ^ 1 = a0 * 3 ^ e1 := by dsimp [a1, a0]; ring
    rw [this]; exact hcov1
  have hcov2 : Covers (a1 * 13 ^ e2) 39 (13 ^ (e2 - 1) * SA1) := by
    have h := mul_lift_iter (u := a1) (p := 13) (k := 1) (L := 39) (U := SA1) (R := 47)
      ha1_ne hp13 hcop1 hrc1 (by omega) hcov1' (e2 - 1)
    have : 1 + (e2 - 1) = e2 := by omega
    rwa [this] at h
  set SA2 := 13 ^ (e2 - 1) * SA1
  have hSA2_ge : 115374 ≤ SA2 := le_trans hSA1_ge (Nat.le_mul_of_pos_left SA1 (pow_pos (by decide) _))
  set a2 := 3 ^ e1 * 13 ^ e2 * 23
  have ha2_ne : a2 ≠ 0 := by positivity
  have hcop2 : a2.Coprime 19 :=
    (((by decide : Nat.Coprime 3 19).pow_left e1).mul_left ((by decide : Nat.Coprime 13 19).pow_left e2)).mul_left (by decide)
  have hrc2 : ResCovers a2 19 53 := by
    refine resCovers_mono_dvd ha2_ne ?_ resCovers_19_CD
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul hd3 (dvd_pow_self 13 (by omega))) 23
  have hcov2' : Covers (a2 * 19 ^ 1) 39 SA2 := by
    have : a2 * 19 ^ 1 = a1 * 13 ^ e2 := by dsimp [a2, a1]; ring
    rw [this]; exact hcov2
  have hcov3 : Covers (a2 * 19 ^ e3) 39 (19 ^ (e3 - 1) * SA2) := by
    have h := mul_lift_iter (u := a2) (p := 19) (k := 1) (L := 39) (U := SA2) (R := 53)
      ha2_ne hp19 hcop2 hrc2 (by omega) hcov2' (e3 - 1)
    have : 1 + (e3 - 1) = e3 := by omega
    rwa [this] at h
  set SA3 := 19 ^ (e3 - 1) * SA2
  have hSA3_ge : 115374 ≤ SA3 := le_trans hSA2_ge (Nat.le_mul_of_pos_left SA2 (pow_pos (by decide) _))
  set a3 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3
  have ha3_ne : a3 ≠ 0 := by positivity
  have hcop3 : a3.Coprime 23 :=
    (((by decide : Nat.Coprime 3 23).pow_left e1).mul_left ((by decide : Nat.Coprime 13 23).pow_left e2)).mul_left
      ((by decide : Nat.Coprime 19 23).pow_left e3)
  have hrc3 : ResCovers a3 23 61 := by
    refine resCovers_mono_dvd ha3_ne ?_ resCovers_23_CD
    have hd3 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by ring⟩
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hd3 (dvd_pow_self 13 (by omega))) (dvd_pow_self 19 (by omega))
  have hcov3' : Covers (a3 * 23 ^ 1) 39 SA3 := by
    have : a3 * 23 ^ 1 = a2 * 19 ^ e3 := by dsimp [a3, a2]; ring
    rw [this]; exact hcov3
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4) 39 (23 ^ (e4 - 1) * SA3) := by
    have h := mul_lift_iter (u := a3) (p := 23) (k := 1) (L := 39) (U := SA3) (R := 61)
      ha3_ne hp23 hcop3 hrc3 (by omega) hcov3' (e4 - 1)
    have : 1 + (e4 - 1) = e4 := by omega
    rwa [this] at h
  set M4 := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4
  set SA4 := 23 ^ (e4 - 1) * SA3
  have hSA4_ge : 115374 ≤ SA4 := le_trans hSA3_ge (Nat.le_mul_of_pos_left SA3 (pow_pos (by decide) _))
  have hM4_ratio : 3 * M4 ≤ 4 * SA4 := by
    have hM4_eq : M4 = 153387 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) := by
      have h1 : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring
      have h2 : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
        _ = 13 * 13 ^ (e2 - 1) := by ring
      have h3 : 19 ^ e3 = 19 * 19 ^ (e3 - 1) := by calc 19 ^ e3 = 19 ^ (1 + (e3 - 1)) := by congr 1; omega
        _ = 19 * 19 ^ (e3 - 1) := by ring
      have h4 : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
        _ = 23 * 23 ^ (e4 - 1) := by ring
      dsimp [M4]; rw [h1, h2, h3, h4]; ring
    have hSA4_eq : SA4 = 115374 * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) := by
      dsimp [SA4, SA3, SA2, SA1]; ring
    rw [hM4_eq, hSA4_eq]
    have hbase : 3 * 153387 ≤ 4 * 115374 := by decide
    have := Nat.mul_le_mul_right (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 19 ^ (e3 - 1) * 23 ^ (e4 - 1)) hbase
    linarith
  have hM4_ne : M4 ≠ 0 := by positivity
  have hcop_M4 : ∀ q, q.Prime → 29 ≤ q → M4.Coprime q := fun q hq hq29 =>
    (((cop_p hp3 hq (by omega)).pow_left e1).mul_left ((cop_p hp13 hq (by omega)).pow_left e2)).mul_left
      ((cop_p hp19 hq (by omega)).pow_left e3) |>.mul_left ((cop_p hp23 hq (by omega)).pow_left e4)
  have hcov5 := lift_prime_pow hM4_ne hp5 (hcop_M4 p5 hp5 hp5_ge)
    (by decide) (by omega) (by omega) hcov4 e5
  set M5 := M4 * p5 ^ e5; set SA5 := SA4 * powSum p5 e5
  have hSA5_ge : 115374 ≤ SA5 := le_trans hSA4_ge (Nat.le_mul_of_pos_right SA4 (powSum_pos p5 e5))
  have hM5_ne : M5 ≠ 0 := Nat.mul_ne_zero hM4_ne (pow_ne_zero _ hp5.ne_zero)
  have hcov6 := lift_prime_pow hM5_ne hp6
    ((hcop_M4 p6 hp6 (by omega)).mul_left ((cop_p hp5 hp6 (by omega)).pow_left e5))
    (by decide) (by omega) (by omega) hcov5 e6
  set M6 := M5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
  have hSA6_ge : 115374 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right SA5 (powSum_pos p6 e6))
  have hM6_ne : M6 ≠ 0 := Nat.mul_ne_zero hM5_ne (pow_ne_zero _ hp6.ne_zero)
  have hcov7 := lift_prime_pow hM6_ne hp7
    (((hcop_M4 p7 hp7 (by omega)).mul_left ((cop_p hp5 hp7 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp7 (by omega)).pow_left e6))
    (by decide) (by omega) (by omega) hcov6 e7
  set M7 := M6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
  have hSA7_ge : 115374 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right SA6 (powSum_pos p7 e7))
  have hM7_ne : M7 ≠ 0 := Nat.mul_ne_zero hM6_ne (pow_ne_zero _ hp7.ne_zero)
  have hcov8 := lift_prime_pow hM7_ne hp8
    ((((hcop_M4 p8 hp8 (by omega)).mul_left ((cop_p hp5 hp8 (by omega)).pow_left e5)).mul_left
      ((cop_p hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_p hp7 hp8 (by omega)).pow_left e7))
    (by decide) (by omega) (by omega) hcov7 e8
  set M8 := M7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
  have hSA8_ge : 115374 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right SA7 (powSum_pos p8 e8))
  have hM8_ratio : 3 * M8 ≤ 4 * SA8 := by
    have h5 : 3 * M5 ≤ 4 * SA5 := by
      calc 3 * M5 = (3 * M4) * p5 ^ e5 := by dsimp [M5]; ring
        _ ≤ (4 * SA4) * powSum p5 e5 := Nat.mul_le_mul hM4_ratio (pow_le_powSum p5 e5)
        _ = 4 * SA5 := by dsimp [SA5]; ring
    have h6 : 3 * M6 ≤ 4 * SA6 := by
      calc 3 * M6 = (3 * M5) * p6 ^ e6 := by dsimp [M6]; ring
        _ ≤ (4 * SA5) * powSum p6 e6 := Nat.mul_le_mul h5 (pow_le_powSum p6 e6)
        _ = 4 * SA6 := by dsimp [SA6]; ring
    have h7 : 3 * M7 ≤ 4 * SA7 := by
      calc 3 * M7 = (3 * M6) * p7 ^ e7 := by dsimp [M7]; ring
        _ ≤ (4 * SA6) * powSum p7 e7 := Nat.mul_le_mul h6 (pow_le_powSum p7 e7)
        _ = 4 * SA7 := by dsimp [SA7]; ring
    calc 3 * M8 = (3 * M7) * p8 ^ e8 := by dsimp [M8]; ring
      _ ≤ (4 * SA7) * powSum p8 e8 := Nat.mul_le_mul h7 (pow_le_powSum p8 e8)
      _ = 4 * SA8 := by dsimp [SA8]; ring
  exact ⟨SA8, hcov8, hSA8_ge, hM8_ratio⟩

private lemma prime_ge29_not_dvd_missCD {q E : ℕ} (hq : q.Prime) (hq29 : 29 ≤ q)
    (hmiss : E = 2 ∨ E = 5 ∨ E = 6 ∨ E = 7 ∨ E = 8 ∨ E = 11 ∨ E = 15 ∨ E = 18 ∨ E = 21 ∨ E = 34 ∨ E = 38)
    (hdvd : q ∣ E) : False := by
  rcases hmiss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · rcases hq.dvd_mul.mp (show q ∣ 2 * 17 from hdvd) with h | h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega
  · rcases hq.dvd_mul.mp (show q ∣ 2 * 19 from hdvd) with h | h
    · have := Nat.le_of_dvd (by decide) h; omega
    · have := Nat.le_of_dvd (by decide) h; omega

private lemma solve_caseCD {p5 p6 p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (hp6 : p6.Prime) (hp6_odd : Odd p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (hp8 : p8.Prime) (hp8_odd : Odd p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9)
    (hp5_ge : 29 ≤ p5) (h56 : p5 < p6) (hne2931 : ¬ (p5 = 29 ∧ p6 = 31))
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIMIT)
    (ha : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Abundant)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors,
      d.Deficient) :
    (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Pseudoperfect := by
  by_contra hnot_pp
  set M := 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8
  set n := M * p9 ^ e9
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos hp3.pos e1) (pow_pos hp13.pos e2)) (pow_pos hp19.pos e3)) (pow_pos hp23.pos e4))
      (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6)) (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)
  have hsig_M : sigma 1 M =
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 :=
    sigma_prod_8 hp3 hp13 hp19 hp23 hp5 hp6 hp7 hp8
      (by decide) (by decide) (by decide) (by omega) h56 h67 h78
  have hcopM_p9 : M.Coprime p9 :=
    (((((((cop_p hp3 hp9 (by omega)).pow_left e1).mul_left ((cop_p hp13 hp9 (by omega)).pow_left e2)).mul_left
      ((cop_p hp19 hp9 (by omega)).pow_left e3)).mul_left ((cop_p hp23 hp9 (by omega)).pow_left e4)).mul_left
      ((cop_p hp5 hp9 (by omega)).pow_left e5)).mul_left ((cop_p hp6 hp9 (by omega)).pow_left e6)).mul_left
      ((cop_p hp7 hp9 (by omega)).pow_left e7) |>.mul_left ((cop_p hp8 hp9 (by omega)).pow_left e8)
  have hsig_n : sigma 1 n = sigma 1 M * powSum p9 e9 := by
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (hcopM_p9.pow_right e9), sigma_one_apply_prime_pow hp9]
  have hab_n : 2 * n < sigma 1 n := abundant_sigma ha
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
      powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    simpa only [n, M, hsig_n, hsig_M] using hab_n
  have hp6_ge : 37 ≤ p6 := by
    by_cases h29 : p5 = 29
    · have h31 : 31 ≤ p6 := prime_ge_31 hp6 (by omega)
      have hne31 : p6 ≠ 31 := fun h => hne2931 ⟨h29, h⟩
      exact prime_ge_37 hp6 (by omega)
    · have h31 : 31 ≤ p5 := prime_ge_31 hp5 (by omega)
      exact prime_ge_37 hp6 (by omega)
  have hp7_ge : 41 ≤ p7 := prime_ge_41 hp7 (by omega)
  have hp8_ge : 43 ≤ p8 := prime_ge_43 hp8 (by omega)
  have h89_2 : p8 + 2 ≤ p9 := odd_prime_ge_add2 hp8_odd hp9_odd h89
  have hp8_le : p8 ≤ 89 := by
    by_contra hgt; push Not at hgt
    have h8 : 91 ≤ p8 := by rcases hp8_odd with ⟨k, rfl⟩; omega
    have h9 : 93 ≤ p9 := by omega
    exact abundant_contra_9 hp3 hp13 hp19 hp23 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 23)
      (by decide) hp5_ge (by decide) hp6_ge (by decide) hp7_ge (by decide) h8 (by decide) h9 hab_exp (by decide)
  -- Excess E < n (10 * sigma 1 n < 21 * n)
  have h10_21 : 10 * sigma 1 n < 21 * n := by
    have hup := upper_ratio_9 e1 e2 e3 e4 e5 e6 e7 e8 e9 hp3 hp13 hp19 hp23 hp5 hp6 hp7 hp8 hp9
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 19) (by decide) (le_refl 23)
      (by decide) hp5_ge (by decide) hp6_ge (by decide) hp7_ge (by decide) hp8_ge (by decide) (by omega : 45 ≤ p9)
    have hsig_eq : sigma 1 n = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
      rw [hsig_n, hsig_M]
    rw [← hsig_eq] at hup
    have hD : (3 - 1) * (13 - 1) * (19 - 1) * (23 - 1) * (29 - 1) * (37 - 1) * (41 - 1) * (43 - 1) * (45 - 1) =
        708155965440 := by decide
    have hQ : 3 * 13 * 19 * 23 * 29 * 37 * 41 * 43 * 45 = 1450810172565 := by decide
    have hcmp : 10 * 1450810172565 < 21 * 708155965440 := by decide
    have hn_pos : 0 < n := Nat.mul_pos hMpos (pow_pos hp9.pos e9)
    rw [hD, hQ] at hup
    have h1 : 10 * sigma 1 n * 708155965440 ≤ 10 * (n * 1450810172565) := by
      have hup' : sigma 1 n * 708155965440 ≤ n * 1450810172565 := hup
      linarith
    have h2 : 10 * (n * 1450810172565) < 21 * n * 708155965440 := by
      calc 10 * (n * 1450810172565) = n * (10 * 1450810172565) := by ring
        _ < n * (21 * 708155965440) := Nat.mul_lt_mul_of_pos_left hcmp hn_pos
        _ = 21 * n * 708155965440 := by ring
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  by_cases hE39 : 39 ≤ E
  · rcases covers_M_from_39 e5 e6 e7 e8 he1 he2 he3 he4 hp5 hp5_ge (by omega) hp6 h56 (by omega)
      hp7 h67 (by omega) hp8 h78 hp8_le with ⟨SA8, hcov8, hSA8_ge, hSA8_ratio⟩
    have hM_ge : 290162034513 ≤ M := by
      have h1 : 27 ≤ 3 ^ e1 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 3) he1)
      have h2 : 13 ≤ 13 ^ e2 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 13) he2)
      have h3 : 19 ≤ 19 ^ e3 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 19) he3)
      have h4 : 23 ≤ 23 ^ e4 := le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 23) he4)
      have h5 : 29 ≤ p5 ^ e5 := le_trans hp5_ge (le_trans (by simp) (Nat.pow_le_pow_right hp5.pos he5))
      have h6 : 37 ≤ p6 ^ e6 := le_trans hp6_ge (le_trans (by simp) (Nat.pow_le_pow_right hp6.pos he6))
      have h7 : 41 ≤ p7 ^ e7 := le_trans hp7_ge (le_trans (by simp) (Nat.pow_le_pow_right hp7.pos he7))
      have h8 : 43 ≤ p8 ^ e8 := le_trans hp8_ge (le_trans (by simp) (Nat.pow_le_pow_right hp8.pos he8))
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7) h8
      exact le_trans (by decide) hm
    have hp9_le : p9 ≤ 3446350256 := by
      have hp9_pow : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
      have h1 : 290162034513 * p9 ≤ M * p9 ^ e9 := Nat.mul_le_mul hM_ge hp9_pow
      have hbound' : M * p9 ^ e9 < 10 ^ 21 := hbound
      omega
    have hcond9 : 39 * (p9 + 1) ≤ SA8 + 1 := by omega
    have hcov9 := lift_prime_pow (Nat.ne_of_gt hMpos) hp9 hcopM_p9 (by decide) (by omega) hcond9 hcov8 e9
    have hn_le : 3 * n ≤ 4 * (SA8 * powSum p9 e9) := by
      calc 3 * n = (3 * M) * p9 ^ e9 := by dsimp [n]; ring
        _ ≤ (4 * SA8) * powSum p9 e9 := Nat.mul_le_mul hSA8_ratio (pow_le_powSum p9 e9)
        _ = 4 * (SA8 * powSum p9 e9) := by ring
    have hE_le : E ≤ SA8 * powSum p9 e9 := by dsimp [E]; omega
    rcases hcov9 E hE39 hE_le with ⟨T, hTsub, hTsum⟩
    exact hnot_pp (pseudoperfect_of_divisor_sum ha hE_lt_n T hTsub hTsum)
  · have hE_lt : E < 39 := Nat.lt_of_not_ge hE39
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hMpos (pow_pos hp9.pos e9))
    have hB_dvd : 153387 ∣ n := by
      have h1 : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
        _ = 27 * 3 ^ (e1 - 3) := by ring⟩
      have hB : 27 * 13 * 19 * 23 ∣ 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h1
          (dvd_pow_self 13 (by omega))) (dvd_pow_self 19 (by omega))) (dvd_pow_self 23 (by omega))
      exact dvd_trans hB (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
    have hno : ¬ ∃ T ⊆ n.divisors, T.sum id = E := fun ⟨T, hT, hTs⟩ =>
      hnot_pp (pseudoperfect_of_divisor_sum ha hE_lt_n T hT hTs)
    have hmiss := small_E_not_rep_CD hn0 hB_dvd hE_lt hno
    have hM_pd : M ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right M _, by
      have hp9_le_pow : p9 ≤ p9 ^ e9 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hp9.pos he9)
      have hp9_gt : 1 < p9 ^ e9 := by have := hp9.two_le; omega
      exact lt_mul_of_one_lt_right hMpos hp9_gt⟩
    have hdefM : sigma 1 M < 2 * M := deficient_sigma (Nat.ne_of_gt hMpos) (hprim M hM_pd)
    rw [hsig_M] at hdefM
    have hq_dvd_n : ∀ q ∈ [27, 13, 23, p5, p6, p7, p8], q ∣ n := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact dvd_trans (by decide : 27 ∣ 153387) hB_dvd
      · exact dvd_trans (by decide : 13 ∣ 153387) hB_dvd
      · exact dvd_trans (by decide : 23 ∣ 153387) hB_dvd
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
    have hnd : ∀ q ∈ [27, 13, 23, p5, p6, p7, p8],
        ¬ q ∣ (powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
          powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8) := by
      intro q hq hqdvd
      have hq_sig : q ∣ sigma 1 n := by rw [hsig_n, hsig_M]; exact dvd_mul_of_dvd_left hqdvd _
      have hq_E : q ∣ E := Nat.dvd_sub hq_sig (dvd_mul_of_dvd_right (hq_dvd_n q hq) 2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · rcases hmiss with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hq_E <;> omega
      · exact prime_ge29_not_dvd_missCD hp5 hp5_ge hmiss hq_E
      · exact prime_ge29_not_dvd_missCD hp6 (by omega) hmiss hq_E
      · exact prime_ge29_not_dvd_missCD hp7 (by omega) hmiss hq_E
      · exact prime_ge29_not_dvd_missCD hp8 (by omega) hmiss hq_E
    have hge39 := small_E_impossible_CD he1 he2 he3 he4 hp5 hp5_odd hp5_ge he5
      hp6 hp6_odd h56 hp6_ge hne2931 he6 hp7 hp7_odd h67 hp7_ge he7
      hp8 hp8_odd h78 hp8_ge hp8_le he8 hp9 hp9_odd h89_2 he9 hbound hdefM hab_exp hnd
    have hE_eq : E = powSum 3 e1 * powSum 13 e2 * powSum 19 e3 * powSum 23 e4 *
        powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 -
      2 * (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by
      dsimp [E, n, M]; rw [hsig_n, hsig_M]
    omega

/- ### Part 9: Main theorem assembling all branches -/

private lemma e1_eq_2_impossible {p3 p4 p5 p6 p7 p8 p9 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime)
    (hp3_ge : 19 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9)
    (hab : 2 * (3 ^ 2 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 2 * powSum 13 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) : False := by
  have hp13 : Nat.Prime 13 := by decide
  have h4 : 23 ≤ p4 := prime_ge_23 hp4 (by omega)
  have h5 : 29 ≤ p5 := prime_ge_29 hp5 (by omega)
  have h6 : 31 ≤ p6 := prime_ge_31 hp6 (by omega)
  have h7 : 37 ≤ p7 := prime_ge_37 hp7 (by omega)
  have h8 : 41 ≤ p8 := prime_ge_41 hp8 (by omega)
  have h9 : 43 ≤ p9 := prime_ge_43 hp9 (by omega)
  have hab' : 2 * (3 ^ 2 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      1 * (powSum 3 2 * powSum 13 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) := by simpa only [one_mul] using hab
  have t9 := peel_ratio hp9 (by decide : 2 ≤ 43) h9 hab'
  have t8 := peel_ratio hp8 (by decide : 2 ≤ 41) h8 t9
  have t7 := peel_ratio hp7 (by decide : 2 ≤ 37) h7 t8
  have t6 := peel_ratio hp6 (by decide : 2 ≤ 31) h6 t7
  have t5 := peel_ratio hp5 (by decide : 2 ≤ 29) h5 t6
  have t4 := peel_ratio hp4 (by decide : 2 ≤ 23) h4 t5
  have t3 := peel_ratio hp3 (by decide : 2 ≤ 19) hp3_ge t4
  have t2 := peel_ratio hp13 (by decide : 2 ≤ 13) (le_refl 13) t3
  simp only [powSum] at t2
  omega

private lemma apply_hclose_29_31
    (hclose : ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 33) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False)
    {p7 p8 p9 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ}
    (hp7 : p7.Prime) (ho7 : Odd p7) (h31_7 : 31 < p7)
    (hp8 : p8.Prime) (ho8 : Odd p8) (h78 : p7 < p8)
    (hp9 : p9.Prime) (ho9 : Odd p9) (h89 : p8 < p9)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (he6 : 1 ≤ e6) (he7 : 1 ≤ e7) (he8 : 1 ≤ e8) (he9 : 1 ≤ e9)
    (hbound : 3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < 10 ^ 21)
    (ha : (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Abundant)
    (hprim : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).properDivisors,
      d.Deficient) :
    (3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Pseudoperfect := by
  by_contra hnot_pp
  have h7_ge33 : 33 ≤ p7 := le_trans (by decide : 33 ≤ 37) (prime_ge_37 hp7 h31_7)
  have h78_2 : p7 + 2 ≤ p8 := odd_prime_ge_add2 ho7 ho8 h78
  have h89_2 : p8 + 2 ≤ p9 := odd_prime_ge_add2 ho8 ho9 h89
  have hxs : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 3, false), (13, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false)]
      [(3, e1), (13, e2), (19, e3), (23, e4), (29, e5), (31, e6)] :=
    List.Forall₂.cons ⟨(by decide : Nat.Prime 3), rfl, he1, by simp⟩
      (List.Forall₂.cons ⟨(by decide : Nat.Prime 13), rfl, he2, by simp⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 19), rfl, he3, by simp⟩
          (List.Forall₂.cons ⟨(by decide : Nat.Prime 23), rfl, he4, by simp⟩
            (List.Forall₂.cons ⟨(by decide : Nat.Prime 29), rfl, he5, by simp⟩
              (List.Forall₂.cons ⟨(by decide : Nat.Prime 31), rfl, he6, by simp⟩ List.Forall₂.nil)))))
  have hys : ([(p7, e7), (p8, e8), (p9, e9)] : List (ℕ × ℕ)).foldr
      (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 33 := by
    simp only [List.foldr_cons, List.foldr_nil]
    exact ⟨h7_ge33, by omega, hp7, ho7, by omega,
      h78_2, by omega, hp8, ho8, by omega,
      h89_2, by omega, hp9, ho9, by omega, trivial⟩
  have hpw : (∀ x ∈ ([(3, e1), (13, e2), (19, e3), (23, e4), (29, e5), (31, e6)] ++
        [(p7, e7), (p8, e8), (p9, e9)]), x.1.Prime) ∧
      ([(3, e1), (13, e2), (19, e3), (23, e4), (29, e5), (31, e6)] ++
        [(p7, e7), (p8, e8), (p9, e9)]).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1) := by
    constructor
    · intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by decide : Nat.Prime 3)
      · exact (by decide : Nat.Prime 13)
      · exact (by decide : Nat.Prime 19)
      · exact (by decide : Nat.Prime 23)
      · exact (by decide : Nat.Prime 29)
      · exact (by decide : Nat.Prime 31)
      · exact hp7
      · exact hp8
      · exact hp9
    · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.Pairwise.nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro a ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hprod_eq : (([(3, e1), (13, e2), (19, e3), (23, e4), (29, e5), (31, e6)] ++
        [(p7, e7), (p8, e8), (p9, e9)]).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
      3 ^ e1 * 13 ^ e2 * 19 ^ e3 * 23 ^ e4 * 29 ^ e5 * 31 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  exact hclose [(3, e1), (13, e2), (19, e3), (23, e4), (29, e5), (31, e6)]
    [(p7, e7), (p8, e8), (p9, e9)] ⟨hxs, hys, rfl⟩ hpw
    (hprod_eq.symm ▸ hbound) (hprod_eq.symm ▸ ⟨ha, hnot_pp⟩) (hprod_eq.symm ▸ hprim)

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hclose n hbound hodd ha hprim h3 hcard he3_lo _ hn5 hn7 hn11 h13 hn17
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hsub : ({3, 13} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp13, h13, hn0⟩
  set rem := n.primeFactors \ {3, 13}
  have hrem_card : rem.card = 7 := by
    have h1 : rem.card = n.primeFactors.card - ({3, 13} : Finset ℕ).card := by
      dsimp [rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h2 : ({3, 13} : Finset ℕ).card = 2 := by decide
    omega
  set ps := rem.sort (· ≤ ·)
  have hps_len : ps.length = 7 := by simpa [ps, Finset.length_sort] using hrem_card
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort rem)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 3 ∧ p ≠ 13 := by
    intro p hp
    have hrm : p ∈ rem := (Finset.mem_sort (· ≤ ·)).mp hp
    rw [Finset.mem_sdiff] at hrm
    have hpr := Nat.prime_of_mem_primeFactors hrm.1
    have hdvd := Nat.dvd_of_mem_primeFactors hrm.1
    have hnot : p ≠ 3 ∧ p ≠ 13 := by
      have h := hrm.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact h
    exact ⟨hpr, hdvd, hnot.1, hnot.2⟩
  obtain ⟨p3, p4, p5, p6, p7, p8, p9, hps_eq⟩ :
      ∃ p3 p4 p5 p6 p7 p8 p9, ps = [p3, p4, p5, p6, p7, p8, p9] := by
    rcases ps with _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p3, p4, p5, p6, p7, p8, p9, rfl⟩
  rw [hps_eq] at hps_pw hps_mem
  have hm3 := hps_mem p3 (by simp)
  have hm4 := hps_mem p4 (by simp)
  have hm5 := hps_mem p5 (by simp)
  have hm6 := hps_mem p6 (by simp)
  have hm7 := hps_mem p7 (by simp)
  have hm8 := hps_mem p8 (by simp)
  have hm9 := hps_mem p9 (by simp)
  have hlt34 : p3 < p4 := (List.pairwise_cons.mp hps_pw).1 p4 (by simp)
  have hpw4 := (List.pairwise_cons.mp hps_pw).2
  have hlt45 : p4 < p5 := (List.pairwise_cons.mp hpw4).1 p5 (by simp)
  have hpw5 := (List.pairwise_cons.mp hpw4).2
  have hlt56 : p5 < p6 := (List.pairwise_cons.mp hpw5).1 p6 (by simp)
  have hpw6 := (List.pairwise_cons.mp hpw5).2
  have hlt67 : p6 < p7 := (List.pairwise_cons.mp hpw6).1 p7 (by simp)
  have hpw7 := (List.pairwise_cons.mp hpw6).2
  have hlt78 : p7 < p8 := (List.pairwise_cons.mp hpw7).1 p8 (by simp)
  have hpw8 := (List.pairwise_cons.mp hpw7).2
  have hlt89 : p8 < p9 := (List.pairwise_cons.mp hpw8).1 p9 (by simp)
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ n → Odd p := by
    intro p hp hdvd
    apply hp.odd_of_ne_two
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    rcases hdvd with ⟨m, hm⟩
    omega
  have ho3 := hodd_p hm3.1 hm3.2.1
  have ho4 := hodd_p hm4.1 hm4.2.1
  have ho5 := hodd_p hm5.1 hm5.2.1
  have ho6 := hodd_p hm6.1 hm6.2.1
  have ho7 := hodd_p hm7.1 hm7.2.1
  have ho8 := hodd_p hm8.1 hm8.2.1
  have ho9 := hodd_p hm9.1 hm9.2.1
  have hp3_ge19 : 19 ≤ p3 := by
    have hne2 : p3 ≠ 2 := by rintro rfl; rcases ho3 with ⟨k, hk⟩; omega
    have hne5 : p3 ≠ 5 := by rintro rfl; exact hn5 hm3.2.1
    have hne7 : p3 ≠ 7 := by rintro rfl; exact hn7 hm3.2.1
    have hne11 : p3 ≠ 11 := by rintro rfl; exact hn11 hm3.2.1
    have hne17 : p3 ≠ 17 := by rintro rfl; exact hn17 hm3.2.1
    have hne3 := hm3.2.2.1
    have hne13 := hm3.2.2.2
    have hpr := hm3.1
    by_contra hlt; push Not at hlt
    interval_cases p3 <;> norm_num at hpr <;> contradiction
  -- Express n as product of prime powers
  set e1 := n.factorization 3
  set e2 := n.factorization 13
  set e3 := n.factorization p3
  set e4 := n.factorization p4
  set e5 := n.factorization p5
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  set e9 := n.factorization p9
  have he2 : 1 ≤ e2 := hp13.factorization_pos_of_dvd hn0 h13
  have he3 : 1 ≤ e3 := hm3.1.factorization_pos_of_dvd hn0 hm3.2.1
  have he4 : 1 ≤ e4 := hm4.1.factorization_pos_of_dvd hn0 hm4.2.1
  have he5 : 1 ≤ e5 := hm5.1.factorization_pos_of_dvd hn0 hm5.2.1
  have he6 : 1 ≤ e6 := hm6.1.factorization_pos_of_dvd hn0 hm6.2.1
  have he7 : 1 ≤ e7 := hm7.1.factorization_pos_of_dvd hn0 hm7.2.1
  have he8 : 1 ≤ e8 := hm8.1.factorization_pos_of_dvd hn0 hm8.2.1
  have he9 : 1 ≤ e9 := hm9.1.factorization_pos_of_dvd hn0 hm9.2.1
  have hpf_eq : n.primeFactors = {3, 13, p3, p4, p5, p6, p7, p8, p9} := by
    ext q
    have hrem_mem : q ∈ rem ↔ q ∈ ps := (Finset.mem_sort (· ≤ ·)).symm
    rw [hps_eq] at hrem_mem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      by_cases hq3 : q = 3
      · exact Or.inl hq3
      · by_cases hq13 : q = 13
        · exact Or.inr (Or.inl hq13)
        · have hqr : q ∈ rem := Finset.mem_sdiff.mpr ⟨hq, by simp [hq3, hq13]⟩
          have hqp := hrem_mem.mp hqr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
          rcases hqp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    · intro hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact Nat.mem_primeFactors.mpr ⟨hm3.1, hm3.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm4.1, hm4.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm5.1, hm5.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm6.1, hm6.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm7.1, hm7.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm8.1, hm8.2.1, hn0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hm9.1, hm9.2.1, hn0⟩
  have hn_eq : n = 3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hprod
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton] at hprod
    calc n = 3 ^ e1 * (13 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * p9 ^ e9))))))) :=
          hprod.symm
      _ = 3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by ring
  -- Compute sigma 1 n
  have hsig_n : sigma 1 n =
      powSum 3 e1 * powSum 13 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rw [hn_eq]
    have hcop9 : (3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
      ((((((((cop_p hp3 hm9.1 (by omega)).pow_left e1).mul_left ((cop_p hp13 hm9.1 (by omega)).pow_left e2)).mul_left
        ((cop_p hm3.1 hm9.1 (by omega)).pow_left e3)).mul_left ((cop_p hm4.1 hm9.1 (by omega)).pow_left e4)).mul_left
        ((cop_p hm5.1 hm9.1 (by omega)).pow_left e5)).mul_left ((cop_p hm6.1 hm9.1 (by omega)).pow_left e6)).mul_left
        ((cop_p hm7.1 hm9.1 (by omega)).pow_left e7) |>.mul_left ((cop_p hm8.1 hm9.1 (by omega)).pow_left e8)).pow_right e9
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime hcop9,
      sigma_prod_8 hp3 hp13 hm3.1 hm4.1 hm5.1 hm6.1 hm7.1 hm8.1
        (by decide) (by omega) hlt34 hlt45 hlt56 hlt67 hlt78,
      sigma_one_apply_prime_pow hm9.1]
  have hab_exp : 2 * (3 ^ e1 * 13 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) <
      powSum 3 e1 * powSum 13 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    have h := abundant_sigma ha
    rwa [hsig_n, hn_eq] at h
  -- Eliminate e1 = 2
  have he1 : 3 ≤ e1 := by
    by_contra hlt
    have he1_eq : e1 = 2 := by omega
    rw [he1_eq] at hab_exp
    exact e1_eq_2_impossible hm3.1 hm4.1 hm5.1 hm6.1 hm7.1 hm8.1 hm9.1
      hp3_ge19 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89 hab_exp
  -- Rewrite goals in terms of factorization product
  rw [hn_eq] at hbound ha hprim ⊢
  clear hsig_n hn_eq hpf_eq hodd_p hps_pw hps_mem hps_eq hps_len hrem_card hsub h3 hcard he3_lo hn5 hn7 hn11 h13 hn17 hodd hn0
  -- Split on p3 = 19 vs 23 <= p3
  by_cases hp3_19 : p3 = 19
  · subst hp3_19
    have hp4_ge23 : 23 ≤ p4 := prime_ge_23 hm4.1 hlt34
    by_cases hp4_23 : p4 = 23
    · subst hp4_23
      have hp5_ge29 : 29 ≤ p5 := prime_ge_29 hm5.1 hlt45
      by_cases h2931 : p5 = 29 ∧ p6 = 31
      · rcases h2931 with ⟨rfl, rfl⟩
        exact apply_hclose_29_31 hclose hm7.1 ho7 hlt67 hm8.1 ho8 hlt78 hm9.1 ho9 hlt89
          he1 he2 he3 he4 he5 he6 he7 he8 he9 hbound ha hprim
      · exact solve_caseCD hm5.1 ho5 hm6.1 ho6 hm7.1 ho7 hm8.1 ho8 hm9.1 ho9
          hp5_ge29 hlt56 h2931 hlt67 hlt78 hlt89
          he1 he2 he3 he4 he5 he6 he7 he8 he9 hbound ha hprim
    · have hp4_ge29 : 29 ≤ p4 := prime_ge_29 hm4.1 (by omega)
      exact solve_caseB hm4.1 hm5.1 hm6.1 hm7.1 hm8.1 ho8 hm9.1 ho9
        hp4_ge29 hlt45 hlt56 hlt67 hlt78 hlt89
        he1 he2 he3 he4 he5 he6 he7 he8 he9 hbound ha hprim
  · exfalso
    have hp3_ge23 : 23 ≤ p3 := prime_ge_23 hm3.1 (by omega)
    exact caseA_impossible hm3.1 hm4.1 hm5.1 hm6.1 hm7.1 hm8.1 hm9.1
      hp3_ge23 hlt34 hlt45 hlt56 hlt67 hlt78 hlt89
      he1 he2 he3 he4 he5 he6 he7 he8 he9 hbound hab_exp

end Erdos470Branch3x13

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H2_R1.H1 :=
  Erdos470Branch3x13.main_solution
