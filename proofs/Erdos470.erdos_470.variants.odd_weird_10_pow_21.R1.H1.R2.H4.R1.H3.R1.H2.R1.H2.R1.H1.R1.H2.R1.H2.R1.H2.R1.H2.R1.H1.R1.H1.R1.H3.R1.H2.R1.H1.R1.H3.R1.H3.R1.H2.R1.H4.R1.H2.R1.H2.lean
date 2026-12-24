import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-!
# Proof of `H2` under `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1`

Closed box `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(41,1,true)], 109, 6`.
1. Since `15 ∣ n` with `n` odd and `60 ∣ σ(n)`, `σ(n) - 2n ≡ 30 (mod 60)`.
   Proper divisors of `85215 = 3·5·13·19·23` cover `[50, 76015]` via kernel-`rfl`
   `checkSubTbl` (`l0TblA/B/C`) + `covers_greedy`; iterating
   `covers_mul_prime_pow` forces `σ(n) = 2n + 30`.
2. Pure `ℕ` 6-variable AM-GM (`contra_6_gen`) rules out all `e ≥ 2` (if unfixed) and all
   `e = 1` with any exponent `a_i ≥ 2`.
3. Kernel-`rfl` short-circuiting `checkP2_body`/`checkP3_body`/`checkP4_body`/`ok5_tail`
   checks (`contra_4`/`contra_3`/`contra_2`/`d ∣ (A - 1)`) over `119` primes
   `[109, 853]` eliminate every remaining tuple (`p5_cut = 857`,
   `113` `(p1,p2)` + `486` `(p1,p2,p3)` lemmas, `221662` active `ok5` checks).
-/

namespace OMA.P_E470_Full_k6_41

open Finset ArithmeticFunction

private lemma amgm2 (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma amgm3 (u v w : ℕ) : 27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
  zify
  have hid :
      2 * ((u + v + w : ℤ) ^ 3 - 27 * u * v * w) =
        (u + v + w : ℤ) * (((u : ℤ) - v) ^ 2 + ((v : ℤ) - w) ^ 2 + ((w : ℤ) - u) ^ 2) +
          6 * ((u : ℤ) * ((v : ℤ) - w) ^ 2 + (v : ℤ) * ((w : ℤ) - u) ^ 2 +
            (w : ℤ) * ((u : ℤ) - v) ^ 2) := by
    ring
  have hnn : 0 ≤ (u + v + w : ℤ) *
        (((u : ℤ) - v) ^ 2 + ((v : ℤ) - w) ^ 2 + ((w : ℤ) - u) ^ 2) +
      6 * ((u : ℤ) * ((v : ℤ) - w) ^ 2 + (v : ℤ) * ((w : ℤ) - u) ^ 2 +
        (w : ℤ) * ((u : ℤ) - v) ^ 2) := by
    positivity
  linarith

private lemma amgm4 (a1 a2 a3 a4 : ℕ) :
    256 * (a1 * a2 * a3 * a4) ≤ (a1 + a2 + a3 + a4) ^ 4 := by
  let u := a1 + a2
  let v := a3 + a4
  have hu : 4 * (a1 * a2) ≤ u ^ 2 := amgm2 a1 a2
  have hv : 4 * (a3 * a4) ≤ v ^ 2 := amgm2 a3 a4
  have huv : 4 * (u * v) ≤ (u + v) ^ 2 := amgm2 u v
  have huvsq : (4 * (u * v)) ^ 2 ≤ ((u + v) ^ 2) ^ 2 := Nat.pow_le_pow_left huv 2
  have hprod : (4 * (a1 * a2)) * (4 * (a3 * a4)) ≤ u ^ 2 * v ^ 2 := Nat.mul_le_mul hu hv
  have hmul : 16 * ((4 * (a1 * a2)) * (4 * (a3 * a4))) ≤ 16 * (u ^ 2 * v ^ 2) :=
    Nat.mul_le_mul_left 16 hprod
  have hlhs : 16 * ((4 * (a1 * a2)) * (4 * (a3 * a4))) = 256 * (a1 * a2 * a3 * a4) := by ring
  have hmid : 16 * (u ^ 2 * v ^ 2) = (4 * (u * v)) ^ 2 := by ring
  have hrhs : ((u + v) ^ 2) ^ 2 = (a1 + a2 + a3 + a4) ^ 4 := by dsimp only [u, v]; ring
  rw [hlhs, hmid] at hmul
  rw [hrhs] at huvsq
  exact hmul.trans huvsq

private lemma amgm6 (a1 a2 a3 a4 a5 a6 : ℕ) :
    46656 * (a1 * a2 * a3 * a4 * a5 * a6) ≤ (a1 + a2 + a3 + a4 + a5 + a6) ^ 6 := by
  let u := a1 + a2
  let v := a3 + a4
  let w := a5 + a6
  have hu : 4 * (a1 * a2) ≤ u ^ 2 := amgm2 a1 a2
  have hv : 4 * (a3 * a4) ≤ v ^ 2 := amgm2 a3 a4
  have hw : 4 * (a5 * a6) ≤ w ^ 2 := amgm2 a5 a6
  have hprod : 64 * (a1 * a2 * a3 * a4 * a5 * a6) ≤ u ^ 2 * v ^ 2 * w ^ 2 := by
    have h1 : (4 * (a1 * a2)) * (4 * (a3 * a4)) ≤ u ^ 2 * v ^ 2 := Nat.mul_le_mul hu hv
    have h2 : (4 * (a1 * a2)) * (4 * (a3 * a4)) * (4 * (a5 * a6)) ≤ u ^ 2 * v ^ 2 * w ^ 2 :=
      Nat.mul_le_mul h1 hw
    have heq : (4 * (a1 * a2)) * (4 * (a3 * a4)) * (4 * (a5 * a6)) =
        64 * (a1 * a2 * a3 * a4 * a5 * a6) := by ring
    rwa [heq] at h2
  have h3 : 27 * (u * v * w) ≤ (u + v + w) ^ 3 := amgm3 u v w
  have h3sq : (27 * (u * v * w)) ^ 2 ≤ ((u + v + w) ^ 3) ^ 2 := Nat.pow_le_pow_left h3 2
  have hsum : u + v + w = a1 + a2 + a3 + a4 + a5 + a6 := by dsimp only [u, v, w]; ring
  rw [hsum] at h3sq
  have hmul : 729 * (64 * (a1 * a2 * a3 * a4 * a5 * a6)) ≤ 729 * (u ^ 2 * v ^ 2 * w ^ 2) :=
    Nat.mul_le_mul_left 729 hprod
  have hlhs : 729 * (64 * (a1 * a2 * a3 * a4 * a5 * a6)) =
      46656 * (a1 * a2 * a3 * a4 * a5 * a6) := by ring
  have hmid : 729 * (u ^ 2 * v ^ 2 * w ^ 2) = (27 * (u * v * w)) ^ 2 := by ring
  have hrhs : ((a1 + a2 + a3 + a4 + a5 + a6) ^ 3) ^ 2 = (a1 + a2 + a3 + a4 + a5 + a6) ^ 6 := by
    ring
  rw [hlhs, hmid] at hmul
  rw [hrhs] at h3sq
  exact hmul.trans h3sq

private lemma amgm5 (a1 a2 a3 a4 a5 : ℕ) :
    3125 * (a1 * a2 * a3 * a4 * a5) ≤ (a1 + a2 + a3 + a4 + a5) ^ 5 := by
  let S := a1 + a2 + a3 + a4 + a5
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · have ha1 : a1 = 0 := by omega
    simp [ha1]
  · have h6 := amgm6 (5 * a1) (5 * a2) (5 * a3) (5 * a4) (5 * a5) S
    have hsum : 5 * a1 + 5 * a2 + 5 * a3 + 5 * a4 + 5 * a5 + S = 6 * S := by
      dsimp only [S]; ring
    rw [hsum] at h6
    have hlhs : 46656 * (5 * a1 * (5 * a2) * (5 * a3) * (5 * a4) * (5 * a5) * S) =
        (46656 * S) * (3125 * (a1 * a2 * a3 * a4 * a5)) := by ring
    have hrhs : (6 * S) ^ 6 = (46656 * S) * S ^ 5 := by ring
    rw [hlhs, hrhs] at h6
    exact Nat.le_of_mul_le_mul_left h6 (by positivity)

private lemma step_succ (x p e : ℕ) : x * p + (x * e + p) ≤ (x + 1) * (p + e) := by
  calc x * p + (x * e + p) ≤ x * p + (x * e + p) + e := Nat.le_add_right _ _
    _ = (x + 1) * (p + e) := by ring

private lemma prod_succ_ge_2 (q1 q2 : ℕ) :
    q1 * q2 + (q2 + q1) ≤ (q1 + 1) * (q2 + 1) := by
  calc q1 * q2 + (q2 + q1) ≤ q1 * q2 + (q2 + q1) + 1 := Nat.le_add_right _ _
    _ = (q1 + 1) * (q2 + 1) := by ring

private lemma prod_succ_ge_3 (q1 q2 q3 : ℕ) :
    q1 * q2 * q3 + (q2 * q3 + q1 * q3 + q1 * q2) ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) := by
  have h2 := step_succ q2 q3 1
  have h3 := (step_succ q1 (q2 * q3) (q2 * 1 + q3)).trans (Nat.mul_le_mul_left _ h2)
  have hl : q1 * (q2 * q3) + (q1 * (q2 * 1 + q3) + q2 * q3) =
      q1 * q2 * q3 + (q2 * q3 + q1 * q3 + q1 * q2) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1)) = (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
  rwa [hl, hr] at h3

private lemma prod_succ_ge_4 (q1 q2 q3 q4 : ℕ) :
    q1 * q2 * q3 * q4 +
      (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
  have h3 := prod_succ_ge_3 q2 q3 q4
  have h4 := (step_succ q1 (q2 * q3 * q4) (q3 * q4 + q2 * q4 + q2 * q3)).trans
    (Nat.mul_le_mul_left _ h3)
  have hl : q1 * (q2 * q3 * q4) + (q1 * (q3 * q4 + q2 * q4 + q2 * q3) + q2 * q3 * q4) =
      q1 * q2 * q3 * q4 + (q2 * q3 * q4 + q1 * q3 * q4 + q1 * q2 * q4 + q1 * q2 * q3) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1)) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by ring
  rwa [hl, hr] at h4

private lemma prod_succ_ge_5 (q1 q2 q3 q4 q5 : ℕ) :
    q1 * q2 * q3 * q4 * q5 +
      (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
        q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by
  have h4 := prod_succ_ge_4 q2 q3 q4 q5
  have h5 := (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h4)
  have hl : q1 * (q2 * q3 * q4 * q5) +
      (q1 * (q3 * q4 * q5 + q2 * q4 * q5 + q2 * q3 * q5 + q2 * q3 * q4) + q2 * q3 * q4 * q5) =
      q1 * q2 * q3 * q4 * q5 +
        (q2 * q3 * q4 * q5 + q1 * q3 * q4 * q5 + q1 * q2 * q4 * q5 +
          q1 * q2 * q3 * q5 + q1 * q2 * q3 * q4) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) := by ring
  rwa [hl, hr] at h5

private lemma contra_2 {M S_M B q1 q2 : ℕ}
    (hB : 0 < B) (hMB : 10 ^ 21 ≤ M * B ^ 2)
    (hSM : (2 * M + 1) * B ≤ (B + 2) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2)
    (hbound : M * (q1 * q2) < 10 ^ 21)
    (hle : S_M * ((q1 + 1) * (q2 + 1)) ≤ (2 * M + 1) * (q1 * q2)) : False := by
  let P := q1 * q2
  have hPpos : 0 < P := Nat.mul_pos hq1 (by omega)
  have hP_lt : P < B ^ 2 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  have ham := amgm2 q2 q1
  have h2P : (2 * P) ^ 2 < (B * (q2 + q1)) ^ 2 := by
    calc (2 * P) ^ 2 = 4 * P * P := by ring
      _ < 4 * P * B ^ 2 := Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
      _ = (4 * (q2 * q1)) * B ^ 2 := by dsimp only [P]; ring
      _ ≤ (q2 + q1) ^ 2 * B ^ 2 := Nat.mul_le_mul_right _ ham
      _ = (B * (q2 + q1)) ^ 2 := by ring
  have hBE : 2 * P < B * (q2 + q1) := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2P
  have hBP : (B + 2) * P < B * ((q1 + 1) * (q2 + 1)) := by
    calc (B + 2) * P = B * P + 2 * P := by ring
      _ < B * P + B * (q2 + q1) := Nat.add_lt_add_left hBE _
      _ = B * (P + (q2 + q1)) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1)) := Nat.mul_le_mul_left B (prod_succ_ge_2 q1 q2)
  have hSMpos : 0 < S_M := by
    by_contra h0; have : S_M = 0 := by omega
    rw [this, mul_zero] at hSM
    have : 0 < (2 * M + 1) * B := by positivity
    omega
  have hfin : B * ((2 * M + 1) * P) < B * (S_M * ((q1 + 1) * (q2 + 1))) := by
    calc B * ((2 * M + 1) * P) = ((2 * M + 1) * B) * P := by ring
      _ ≤ (B + 2) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 2) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1))) := Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma contra_3 {M S_M B q1 q2 q3 : ℕ}
    (hB : 0 < B) (hMB : 10 ^ 21 ≤ M * B ^ 3)
    (hSM : (2 * M + 1) * B ≤ (B + 3) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3)
    (hbound : M * (q1 * q2 * q3) < 10 ^ 21)
    (hle : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1)) ≤ (2 * M + 1) * (q1 * q2 * q3)) : False := by
  let P := q1 * q2 * q3
  have hPpos : 0 < P := Nat.mul_pos (Nat.mul_pos hq1 (by omega)) (by omega)
  have hP_lt : P < B ^ 3 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  let t1 := q2 * q3; let t2 := q1 * q3; let t3 := q1 * q2; let E := t1 + t2 + t3
  have htprod : t1 * t2 * t3 = P ^ 2 := by dsimp only [t1, t2, t3, P]; ring
  have ham := amgm3 t1 t2 t3; rw [htprod] at ham
  have h3P : (3 * P) ^ 3 < (B * E) ^ 3 := by
    calc (3 * P) ^ 3 = 27 * P ^ 2 * P := by ring
      _ < 27 * P ^ 2 * B ^ 3 := Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
      _ ≤ E ^ 3 * B ^ 3 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 3 := by ring
  have hBE : 3 * P < B * E := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) h3P
  have hBP : (B + 3) * P < B * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    calc (B + 3) * P = B * P + 3 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := Nat.mul_le_mul_left B (prod_succ_ge_3 q1 q2 q3)
  have hSMpos : 0 < S_M := by
    by_contra h0; have : S_M = 0 := by omega
    rw [this, mul_zero] at hSM
    have : 0 < (2 * M + 1) * B := by positivity
    omega
  have hfin : B * ((2 * M + 1) * P) < B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1))) := by
    calc B * ((2 * M + 1) * P) = ((2 * M + 1) * B) * P := by ring
      _ ≤ (B + 3) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 3) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1))) := Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma contra_4_gen {M_vol M_sig S_M B q1 q2 q3 q4 : ℕ}
    (hB : 0 < B) (hMB : 10 ^ 21 ≤ M_vol * B ^ 4)
    (hSM : (2 * M_sig + 1) * B ≤ (B + 4) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4)
    (hbound : M_vol * (q1 * q2 * q3 * q4) < 10 ^ 21)
    (hle : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) ≤
      (2 * M_sig + 1) * (q1 * q2 * q3 * q4)) : False := by
  let P := q1 * q2 * q3 * q4
  have hPpos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 (by omega)) (by omega)) (by omega)
  have hP_lt : P < B ^ 4 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  let t1 := q2 * q3 * q4; let t2 := q1 * q3 * q4; let t3 := q1 * q2 * q4; let t4 := q1 * q2 * q3
  let E := t1 + t2 + t3 + t4
  have htprod : t1 * t2 * t3 * t4 = P ^ 3 := by dsimp only [t1, t2, t3, t4, P]; ring
  have ham := amgm4 t1 t2 t3 t4; rw [htprod] at ham
  have h4P : (4 * P) ^ 4 < (B * E) ^ 4 := by
    calc (4 * P) ^ 4 = 256 * P ^ 3 * P := by ring
      _ < 256 * P ^ 3 * B ^ 4 := Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
      _ ≤ E ^ 4 * B ^ 4 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 4 := by ring
  have hBE : 4 * P < B * E := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4P
  have hBP : (B + 4) * P < B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := by
    calc (B + 4) * P = B * P + 4 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) := Nat.mul_le_mul_left B (prod_succ_ge_4 q1 q2 q3 q4)
  have hSMpos : 0 < S_M := by
    by_contra h0; have : S_M = 0 := by omega
    rw [this, mul_zero] at hSM
    have : 0 < (2 * M_sig + 1) * B := by positivity
    omega
  have hfin : B * ((2 * M_sig + 1) * P) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by
    calc B * ((2 * M_sig + 1) * P) = ((2 * M_sig + 1) * B) * P := by ring
      _ ≤ (B + 4) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 4) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma contra_5_gen {M_vol M_sig S_M B q1 q2 q3 q4 q5 : ℕ}
    (hB : 0 < B) (hMB : 10 ^ 21 ≤ M_vol * B ^ 5)
    (hSM : (2 * M_sig + 1) * B ≤ (B + 5) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4) (h45 : q4 ≤ q5)
    (hbound : M_vol * (q1 * q2 * q3 * q4 * q5) < 10 ^ 21)
    (hle : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) ≤
      (2 * M_sig + 1) * (q1 * q2 * q3 * q4 * q5)) : False := by
  let P := q1 * q2 * q3 * q4 * q5
  have hPpos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 (by omega)) (by omega)) (by omega)) (by omega)
  have hP_lt : P < B ^ 5 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  let t1 := q2 * q3 * q4 * q5; let t2 := q1 * q3 * q4 * q5; let t3 := q1 * q2 * q4 * q5
  let t4 := q1 * q2 * q3 * q5; let t5 := q1 * q2 * q3 * q4
  let E := t1 + t2 + t3 + t4 + t5
  have htprod : t1 * t2 * t3 * t4 * t5 = P ^ 4 := by dsimp only [t1, t2, t3, t4, t5, P]; ring
  have ham := amgm5 t1 t2 t3 t4 t5; rw [htprod] at ham
  have h5P : (5 * P) ^ 5 < (B * E) ^ 5 := by
    calc (5 * P) ^ 5 = 3125 * P ^ 4 * P := by ring
      _ < 3125 * P ^ 4 * B ^ 5 := Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
      _ ≤ E ^ 5 * B ^ 5 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 5 := by ring
  have hBE : 5 * P < B * E := lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) h5P
  have hBP : (B + 5) * P < B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) := by
    calc (B + 5) * P = B * P + 5 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1)) :=
          Nat.mul_le_mul_left B (prod_succ_ge_5 q1 q2 q3 q4 q5)
  have hSMpos : 0 < S_M := by
    by_contra h0; have : S_M = 0 := by omega
    rw [this, mul_zero] at hSM
    have : 0 < (2 * M_sig + 1) * B := by positivity
    omega
  have hfin : B * ((2 * M_sig + 1) * P) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) := by
    calc B * ((2 * M_sig + 1) * P) = ((2 * M_sig + 1) * B) * P := by ring
      _ ≤ (B + 5) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 5) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma sigma_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  simpa using sigma_one_apply_prime_pow (i := e) hp

private lemma geom_sum_mul (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ j ∈ Finset.range (e + 1), p ^ j = p ^ (e + 1) - 1 := by
  induction e with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hpm : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp
    have hmul : (p - 1) * p ^ (m + 1) + p ^ (m + 1) = p * p ^ (m + 1) := by
      calc (p - 1) * p ^ (m + 1) + p ^ (m + 1) = ((p - 1) + 1) * p ^ (m + 1) := by ring
        _ = p * p ^ (m + 1) := by rw [Nat.sub_add_cancel hp]
    rw [pow_succ' p (m + 1)]
    omega

private lemma sigma_prime_pow_lt_ratio (p e : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ e) < p * p ^ e := by
  rw [sigma_prime_pow_eq p e hp, geom_sum_mul p e hp.pos, pow_succ' p e]
  have hpos : 1 ≤ p * p ^ e := Nat.mul_pos hp.pos (pow_pos hp.pos e)
  omega

private lemma sigma_prime_pow_lt_q (p q e : ℕ) (hp : p.Prime) (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigma 1 (p ^ e) < q * p ^ e := by
  have h1 := sigma_prime_pow_lt_ratio p e hp
  have h2 : p * (q - 1) ≤ q * (p - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    have : (q : ℤ) ≤ p := by exact_mod_cast hqp
    linarith
  have h4 : (p - 1) * ((q - 1) * sigma 1 (p ^ e)) < (p - 1) * (q * p ^ e) := by
    calc (p - 1) * ((q - 1) * sigma 1 (p ^ e))
        = (q - 1) * ((p - 1) * sigma 1 (p ^ e)) := by ring
      _ < (q - 1) * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p * (q - 1)) * p ^ e := by ring
      _ ≤ (q * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

private lemma sigma_prime_pow_ge_mul_add_one (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    p ^ (a - 1) * (p + 1) ≤ sigma 1 (p ^ a) := by
  rw [sigma_prime_pow_eq p a hp]
  have hsub : ({a - 1, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hle
  have heq : p ^ a = p ^ (a - 1) * p := by
    have := Nat.sub_add_cancel ha
    conv_lhs => rw [← this, pow_succ]
  rw [heq] at hle
  calc p ^ (a - 1) * (p + 1) = p ^ (a - 1) + p ^ (a - 1) * p := by ring
    _ ≤ ∑ j ∈ Finset.range (a + 1), p ^ j := hle

private lemma sigma_prime_pow_ge_mul_sq (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) :
    p ^ (e - 2) * (1 + p + p * p) ≤ sigma 1 (p ^ e) := by
  rw [sigma_prime_pow_eq p e hp]
  have hsub : ({e - 2, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton] at hle
  have h1 : p ^ (e - 1) = p ^ (e - 2) * p := by
    have : e - 1 = (e - 2) + 1 := by omega
    rw [this, pow_succ]
  have h2 : p ^ e = p ^ (e - 2) * (p * p) := by
    have : e = (e - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [h1, h2] at hle
  calc p ^ (e - 2) * (1 + p + p * p) = p ^ (e - 2) + (p ^ (e - 2) * p + p ^ (e - 2) * (p * p)) := by ring
    _ ≤ ∑ j ∈ Finset.range (e + 1), p ^ j := hle

private lemma sigma_prime_pow_ge_self (p e : ℕ) (hp : p.Prime) :
    p ^ e ≤ sigma 1 (p ^ e) := by
  rw [sigma_prime_pow_eq p e hp]
  have hmem : e ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem

private lemma sigma_one_eq_sum_proper_add (n : ℕ) (hn : 0 < n) :
    sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn.ne',
    Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]

private lemma coprime_lt_prime (a p : ℕ) (ha : 0 < a) (hap : a < p) (hp : p.Prime) :
    Nat.Coprime a p :=
  Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap))

private lemma coprime_pref5 (p : ℕ) (hp : p.Prime) (hgt : 23 < p) : Nat.Coprime 85215 p := by
  have hM : (85215 : ℕ) = 3 * 5 * 13 * 19 * 23 := by norm_num
  rw [hM]
  exact ((((coprime_lt_prime 3 p (by omega) (by omega) hp).mul_left
    (coprime_lt_prime 5 p (by omega) (by omega) hp)).mul_left
    (coprime_lt_prime 13 p (by omega) (by omega) hp)).mul_left
    (coprime_lt_prime 19 p (by omega) (by omega) hp)).mul_left
    (coprime_lt_prime 23 p (by omega) (by omega) hp)

private lemma coprime_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    Nat.Coprime p q :=
  coprime_lt_prime p q hp.pos h hq

private lemma sigma_mul_cop {a b : ℕ} (h : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_pref5 : sigma 1 85215 = 161280 := by
  have hM : (85215 : ℕ) = 3 * 5 * 13 * 19 * 23 := by norm_num
  rw [hM, sigma_mul_cop (by norm_num), sigma_mul_cop (by norm_num),
      sigma_mul_cop (by norm_num), sigma_mul_cop (by norm_num)]
  have sp : ∀ p : ℕ, p.Prime → sigma 1 p = p + 1 := fun p hp => by
    have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
  rw [sp 3 (by norm_num), sp 5 (by norm_num), sp 13 (by norm_num),
      sp 19 (by norm_num), sp 23 (by norm_num)]

private lemma covers_greedy {D : Finset ℕ} {h : ℕ}
    (hbase : ∀ k, 50 ≤ k → k ≤ h → ∃ T ⊆ D, ∑ x ∈ T, x = k) (hh : 50 ≤ h)
    {ds : List ℕ} (hnd : ds.Nodup) (hdisj : ∀ d ∈ ds, d ∉ D)
    (hok : (ds.foldr (fun d rest cur => d ≤ cur - 50 + 1 ∧ rest (cur + d)) (fun _ => True)) h) :
    ∀ k, 50 ≤ k → k ≤ h + ds.sum → ∃ T ⊆ D ∪ ds.toFinset, ∑ x ∈ T, x = k := by
  induction ds generalizing D h with
  | nil =>
    intro k hk1 hk2
    obtain ⟨T, hT, hs⟩ := hbase k hk1 (by simpa using hk2)
    exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
  | cons d ds ih =>
    obtain ⟨hd_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hok_cons : d ≤ h - 50 + 1 ∧
        (ds.foldr (fun d rest cur => d ≤ cur - 50 + 1 ∧ rest (cur + d)) (fun _ => True)) (h + d) :=
      hok
    have hbase' : ∀ k, 50 ≤ k → k ≤ h + d → ∃ T ⊆ D ∪ {d}, ∑ x ∈ T, x = k := by
      intro k hk1 hk2
      by_cases hle : k ≤ h
      · obtain ⟨T, hT, hs⟩ := hbase k hk1 hle
        exact ⟨T, hT.trans Finset.subset_union_left, hs⟩
      · obtain ⟨T, hT, hs⟩ := hbase (k - d) (by omega) (by omega)
        have hdT : d ∉ T := fun hm => hdisj d (List.mem_cons_self ..) (hT hm)
        refine ⟨insert d T, ?_, by rw [Finset.sum_insert hdT, hs]; omega⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl (hT hx)
    have hdisj' : ∀ x ∈ ds, x ∉ D ∪ {d} := by
      intro x hx hmem
      simp only [Finset.mem_union, Finset.mem_singleton] at hmem
      rcases hmem with hD | rfl
      · exact hdisj x (List.mem_cons_of_mem d hx) hD
      · exact hd_not hx
    intro k hk1 hk2
    have hsum : (d :: ds).sum = d + ds.sum := List.sum_cons
    obtain ⟨T, hT, hs⟩ := ih hbase' (by omega) hnd' hdisj' hok_cons.2 k hk1 (by omega)
    refine ⟨T, hT.trans ?_, hs⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, List.toFinset_cons, Finset.mem_insert] at hx ⊢
    tauto

private def nodupB : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

private lemma nodupB_sound : ∀ {l : List ℕ}, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupB_sound h.2⟩

private lemma sum_toFinset_of_nodup : ∀ {l : List ℕ}, l.Nodup → ∑ x ∈ l.toFinset, x = l.sum
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hx), sum_toFinset_of_nodup hxs, List.sum_cons]

private def checkSubTbl (base : List ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | w :: rest, cur =>
      nodupB w && w.all (fun x => base.contains x) && Nat.beq w.sum cur && checkSubTbl base rest (cur + 1)

private lemma checkSubTbl_sound {base : List ℕ} {ws : List (List ℕ)} {lo k : ℕ}
    (hok : checkSubTbl base ws lo = true) (h1 : lo ≤ k) (h2 : k < lo + ws.length) :
    ∃ T ⊆ base.toFinset, ∑ x ∈ T, x = k := by
  induction ws generalizing lo with
  | nil => simp at h2; omega
  | cons w rest ih =>
    simp only [checkSubTbl, Bool.and_eq_true, Nat.beq_eq] at hok
    by_cases hk : k = lo
    · subst hk
      refine ⟨w.toFinset, ?_, ?_⟩
      · intro x hx
        have hc := List.all_eq_true.mp hok.1.1.2 x (List.mem_toFinset.mp hx)
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hc
        exact List.mem_toFinset.mpr hc
      · rw [sum_toFinset_of_nodup (nodupB_sound hok.1.1.1), hok.1.2]
    · simp only [List.length_cons] at h2
      exact ih hok.2 (by omega) (by omega)

private def l0Base : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]
private def l0TblA : List (List ℕ) := [[3, 13, 15, 19], [1, 3, 13, 15, 19], [5, 13, 15, 19], [1, 5, 13, 15, 19], [3, 13, 15, 23], [3, 5, 13, 15, 19], [1, 3, 5, 13, 15, 19], [1, 5, 13, 15, 23], [3, 13, 19, 23], [3, 5, 13, 15, 23], [1, 3, 5, 13, 15, 23], [1, 5, 13, 19, 23], [5, 15, 19, 23], [3, 5, 13, 19, 23], [1, 3, 5, 13, 19, 23], [3, 5, 15, 19, 23], [1, 3, 5, 15, 19, 23], [13, 15, 39], [1, 13, 15, 39], [1, 3, 65], [13, 15, 19, 23], [1, 13, 15, 19, 23], [5, 13, 15, 39], [3, 13, 15, 19, 23], [1, 3, 13, 15, 19, 23], [5, 13, 15, 19, 23], [1, 5, 13, 15, 19, 23], [1, 5, 13, 19, 39], [3, 5, 13, 15, 19, 23], [1, 3, 5, 13, 15, 19, 23], [1, 3, 5, 13, 19, 39], [3, 5, 15, 19, 39], [1, 3, 5, 15, 19, 39], [3, 5, 13, 23, 39], [1, 3, 5, 13, 23, 39], [3, 5, 15, 23, 39], [13, 15, 19, 39], [1, 13, 15, 19, 39], [3, 13, 15, 57], [3, 13, 15, 19, 39], [1, 3, 13, 15, 19, 39], [5, 13, 15, 19, 39], [1, 5, 13, 15, 19, 39], [3, 13, 15, 23, 39], [3, 5, 13, 15, 19, 39], [1, 3, 5, 13, 15, 19, 39], [1, 5, 13, 15, 23, 39]]
private def l0TblB : List (List ℕ) := [[3, 13, 19, 23, 39], [3, 5, 13, 15, 23, 39], [1, 3, 5, 13, 15, 23, 39], [1, 5, 13, 19, 23, 39], [5, 15, 19, 23, 39], [3, 5, 13, 19, 23, 39], [1, 3, 5, 13, 19, 23, 39], [3, 5, 15, 19, 23, 39], [1, 3, 5, 15, 19, 23, 39], [1, 3, 5, 13, 19, 65], [3, 13, 15, 19, 57], [1, 3, 13, 15, 19, 57], [13, 15, 19, 23, 39], [1, 13, 15, 19, 23, 39], [3, 13, 15, 23, 57], [3, 13, 15, 19, 23, 39], [1, 3, 13, 15, 19, 23, 39], [5, 13, 15, 19, 23, 39], [1, 5, 13, 15, 19, 23, 39], [3, 5, 13, 15, 23, 57], [3, 5, 13, 15, 19, 23, 39], [1, 3, 5, 13, 15, 19, 23, 39], [5, 15, 19, 23, 57], [3, 5, 13, 19, 23, 57], [1, 3, 5, 13, 19, 23, 57], [3, 5, 15, 19, 23, 57], [1, 3, 5, 15, 19, 23, 57], [13, 15, 39, 57], [1, 13, 15, 39, 57], [1, 5, 13, 19, 23, 65], [13, 15, 19, 23, 57], [1, 13, 15, 19, 23, 57], [5, 13, 15, 39, 57], [3, 13, 15, 19, 23, 57], [1, 3, 13, 15, 19, 23, 57], [5, 13, 15, 19, 23, 57], [1, 5, 13, 15, 19, 23, 57], [1, 5, 13, 19, 39, 57], [3, 5, 13, 15, 19, 23, 57], [1, 3, 5, 13, 15, 19, 23, 57], [1, 3, 5, 13, 19, 39, 57], [3, 5, 15, 19, 39, 57], [1, 3, 5, 15, 19, 39, 57], [3, 5, 13, 23, 39, 57], [1, 3, 5, 13, 23, 39, 57], [3, 5, 15, 23, 39, 57], [13, 15, 19, 39, 57]]
private def l0TblC : List (List ℕ) := [[1, 13, 15, 19, 39, 57], [1, 3, 5, 13, 19, 39, 65], [3, 13, 15, 19, 39, 57], [1, 3, 13, 15, 19, 39, 57], [5, 13, 15, 19, 39, 57], [1, 5, 13, 15, 19, 39, 57], [3, 13, 15, 23, 39, 57], [3, 5, 13, 15, 19, 39, 57], [1, 3, 5, 13, 15, 19, 39, 57], [1, 5, 13, 15, 23, 39, 57], [3, 13, 19, 23, 39, 57], [3, 5, 13, 15, 23, 39, 57], [1, 3, 5, 13, 15, 23, 39, 57], [1, 5, 13, 19, 23, 39, 57], [5, 15, 19, 23, 39, 57], [3, 5, 13, 19, 23, 39, 57], [1, 3, 5, 13, 19, 23, 39, 57], [3, 5, 15, 19, 23, 39, 57], [1, 3, 5, 15, 19, 23, 39, 57], [3, 5, 13, 15, 23, 39, 65], [1, 3, 5, 13, 15, 23, 39, 65], [1, 5, 13, 19, 23, 39, 65], [13, 15, 19, 23, 39, 57], [1, 13, 15, 19, 23, 39, 57], [1, 3, 5, 13, 19, 23, 39, 65], [3, 13, 15, 19, 23, 39, 57], [1, 3, 13, 15, 19, 23, 39, 57], [5, 13, 15, 19, 23, 39, 57], [1, 5, 13, 15, 19, 23, 39, 57], [1, 3, 13, 15, 19, 57, 65], [3, 5, 13, 15, 19, 23, 39, 57], [1, 3, 5, 13, 15, 19, 23, 39, 57], [3, 13, 15, 23, 57, 65], [3, 13, 15, 19, 23, 39, 65], [1, 3, 13, 15, 19, 23, 39, 65], [5, 13, 15, 19, 23, 39, 65], [1, 5, 13, 15, 19, 23, 39, 65], [3, 5, 13, 15, 23, 57, 65], [3, 5, 13, 15, 19, 23, 39, 65], [1, 3, 5, 13, 15, 19, 23, 39, 65], [5, 15, 19, 23, 57, 65], [3, 5, 13, 19, 23, 57, 65], [1, 3, 5, 13, 19, 23, 57, 65], [3, 5, 15, 19, 23, 57, 65], [1, 3, 5, 15, 19, 23, 57, 65], [13, 15, 39, 57, 65], [1, 13, 15, 39, 57, 65]]

private lemma l0TblA_ok : checkSubTbl l0Base l0TblA 50 = true := by rfl
private lemma l0TblB_ok : checkSubTbl l0Base l0TblB 97 = true := by rfl
private lemma l0TblC_ok : checkSubTbl l0Base l0TblC 144 = true := by rfl

private lemma L0_covers :
    ∀ k, 50 ≤ k → k ≤ 190 →
      ∃ T ⊆ ([1, 3, 5, 13, 15, 19, 23, 39, 57, 65] : List ℕ).toFinset, ∑ x ∈ T, x = k := by
  intro k hk1 hk2
  by_cases h1 : k ≤ 96
  · exact checkSubTbl_sound l0TblA_ok hk1 (by simp only [l0TblA, List.length_cons, List.length_nil]; omega)
  · by_cases h2 : k ≤ 143
    · exact checkSubTbl_sound l0TblB_ok (by omega) (by simp only [l0TblB, List.length_cons, List.length_nil]; omega)
    · exact checkSubTbl_sound l0TblC_ok (by omega) (by simp only [l0TblC, List.length_cons, List.length_nil]; omega)

private lemma base_pref5_covers :
    ∃ D0 ⊆ (85215 : ℕ).properDivisors,
      ∀ k, 50 ≤ k → k ≤ 76015 → ∃ T ⊆ D0, ∑ x ∈ T, x = k := by
  let l0 : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]
  let rest : List ℕ := [69, 95, 115, 195, 247, 285, 299, 345, 437, 741, 897, 1235, 1311, 1495, 2185, 3705, 4485, 5681, 6555, 17043, 28405]
  have hchain : (l0 ++ rest).IsChain (· < ·) := by
    simp only [l0, rest, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    norm_num
  have hnd_all : (l0 ++ rest).Nodup := (List.isChain_iff_pairwise.mp hchain).imp ne_of_lt
  have hnd : rest.Nodup := (List.nodup_append.mp hnd_all).2.1
  have hdisj : ∀ d ∈ rest, d ∉ l0.toFinset := fun d hd hm =>
    (List.nodup_append.mp hnd_all).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hok : (rest.foldr (fun d rest cur => d ≤ cur - 50 + 1 ∧ rest (cur + d)) (fun _ => True)) 190 := by
    dsimp only [rest, List.foldr]; norm_num
  have hsum : 190 + rest.sum = 76015 := by dsimp only [rest]; norm_num
  have hcov := covers_greedy L0_covers (by omega) hnd hdisj hok
  rw [hsum] at hcov
  refine ⟨l0.toFinset ∪ rest.toFinset, ?_, hcov⟩
  intro d hd
  have hok_all : (l0 ++ rest).all (fun x => Nat.beq (85215 % x) 0 && Nat.blt x 85215) = true := by rfl
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append] at hd
  have hb := List.all_eq_true.mp hok_all d hd
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hb
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hb.1, hb.2⟩

private lemma covers_mul_prime_pow (e : ℕ) {A U p : ℕ} {D : Finset ℕ}
    (hD_sub : D ⊆ A.properDivisors)
    (hcov : ∀ k, 50 ≤ k → k ≤ U → ∃ T ⊆ D, ∑ x ∈ T, x = k) (hU : 50 ≤ U)
    (hp : p.Prime) (hcop : Nat.Coprime A p)
    (hgap : 50 * p + 50 ≤ U) :
    ∃ D' ⊆ (A * p ^ e).properDivisors,
      ∀ k, 50 ≤ k → k ≤ U * sigma 1 (p ^ e) → ∃ T ⊆ D', ∑ x ∈ T, x = k := by
  rw [sigma_prime_pow_eq p e hp]
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (m + 1)).biUnion (fun j => D.image (fun d => d * p ^ j))
  have hS_sub : ∀ m, S m ⊆ (A * p ^ m).properDivisors := by
    intro m x hx
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
    obtain ⟨j, hj, d, hd, rfl⟩ := hx
    have hd' := Nat.mem_properDivisors.mp (hD_sub hd)
    rw [Nat.mem_properDivisors]
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    exact ⟨Nat.mul_dvd_mul hd'.1 (Nat.pow_dvd_pow p hjm),
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd'.2 (pow_pos hp.pos j))
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos hjm))⟩
  have hS_cov : ∀ m k, 50 ≤ k → k ≤ U * (∑ j ∈ Finset.range (m + 1), p ^ j) →
      ∃ T ⊆ S m, ∑ x ∈ T, x = k := by
    intro m
    induction m with
    | zero =>
      have hS0 : S 0 = D := by ext x; simp [S]
      rw [hS0]
      simpa using hcov
    | succ m ih =>
      set Tm : ℕ := ∑ j ∈ Finset.range (m + 1), p ^ j
      set P : ℕ := p ^ (m + 1)
      have hP_pos : 0 < P := pow_pos hp.pos (m + 1)
      have hSm1 : S (m + 1) = S m ∪ D.image (fun d => d * P) := by
        ext x
        simp only [S, P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨j, hj, d, hd, rfl⟩
          by_cases hjm : j < m + 1
          · exact Or.inl ⟨j, hjm, d, hd, rfl⟩
          · have hjeq : j = m + 1 := by omega
            subst hjeq; exact Or.inr ⟨d, hd, rfl⟩
        · rintro (⟨j, hj, d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
          · exact ⟨j, by omega, d, hd, rfl⟩
          · exact ⟨m + 1, by omega, d, hd, rfl⟩
      have hdisj : Disjoint (S m) (D.image (fun d => d * P)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S, P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
        obtain ⟨j, hj, d1, hd1, rfl⟩ := hx1
        obtain ⟨d2, _, heq⟩ := hx2
        have hpow : p ^ (m + 1) = p ^ j * p ^ (m + 1 - j) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.mul_assoc] at heq
        have hcancel : d1 = d2 * p ^ (m + 1 - j) := by
          have : d2 * p ^ j * p ^ (m + 1 - j) = (d2 * p ^ (m + 1 - j)) * p ^ j := by ring
          rw [this] at heq
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) heq.symm
        have hp_dvd_d1 : p ∣ d1 := by
          rw [hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d2
        have hp_dvd_A : p ∣ A := hp_dvd_d1.trans (Nat.mem_properDivisors.mp (hD_sub hd1)).1
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_A dvd_rfl)
      have hTm_bound : 50 + 50 * P ≤ U * Tm := by
        cases m with
        | zero =>
          have hT0 : Tm = 1 := by simp [Tm]
          have hP0 : P = p := by simp [P]
          rw [hT0, hP0]; omega
        | succ m' =>
          have hpm_le : p ^ (m' + 1) + 1 ≤ Tm := by
            have hsub : ({0, m' + 1} : Finset ℕ) ⊆ Finset.range (m' + 1 + 1) := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hsum_le := Finset.sum_le_sum_of_subset (f := fun j => p ^ j) hsub
            rw [Finset.sum_insert (by simp), Finset.sum_singleton] at hsum_le
            simp only [pow_zero] at hsum_le
            change 1 + p ^ (m' + 1) ≤ Tm at hsum_le; omega
          have hPeq : P = p * p ^ (m' + 1) := by dsimp [P]; rw [pow_succ']
          have h1 : 50 * P ≤ U * p ^ (m' + 1) := by
            rw [hPeq, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
          have h2 : U * (p ^ (m' + 1) + 1) ≤ U * Tm := Nat.mul_le_mul_left U hpm_le
          rw [Nat.mul_add, Nat.mul_one] at h2; omega
      have hsum_range : ∑ j ∈ Finset.range (m + 2), p ^ j = Tm + P := by
        dsimp [Tm, P]; rw [Finset.sum_range_succ]
      rw [hsum_range, Nat.mul_add, hSm1]
      intro k hk1 hk2
      by_cases hk_le : k ≤ U * Tm
      · obtain ⟨T, hTsub, hTsum⟩ := ih k hk1 hk_le
        exact ⟨T, hTsub.trans Finset.subset_union_left, hTsum⟩
      · have hsplit : ∃ q r, 50 ≤ q ∧ q ≤ U ∧ 50 ≤ r ∧ r ≤ U * Tm ∧ r + q * P = k := by
          by_cases hbig : k - 50 ≤ U * P
          · refine ⟨(k - 50) / P, 50 + (k - 50) % P, ?_, ?_, by omega, ?_, ?_⟩
            · exact (Nat.le_div_iff_mul_le hP_pos).mpr (by omega)
            · exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
            · have hmod := Nat.mod_lt (k - 50) hP_pos
              have hP_le : P ≤ 50 * P := Nat.le_mul_of_pos_left P (by omega); omega
            · have hdm := Nat.div_add_mod (k - 50) P; rw [Nat.mul_comm] at hdm; omega
          · refine ⟨U, k - U * P, hU, le_rfl, by omega, by omega, by omega⟩
        obtain ⟨q, r, hq1, hq2, hr1, hr2, hrq⟩ := hsplit
        obtain ⟨T1, hT1sub, hT1sum⟩ := ih r hr1 hr2
        obtain ⟨T2, hT2sub, hT2sum⟩ := hcov q hq1 hq2
        let T2' := T2.image (fun d => d * P)
        have hT2'_sub : T2' ⊆ D.image (fun d => d * P) := Finset.image_subset_image hT2sub
        have hdisjT : Disjoint T1 T2' := hdisj.mono hT1sub hT2'_sub
        have hinj : Function.Injective (fun d : ℕ => d * P) := fun a b hab =>
          Nat.eq_of_mul_eq_mul_right hP_pos hab
        have hT2'_sum : ∑ x ∈ T2', x = q * P := by
          dsimp [T2']; rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.sum_mul, hT2sum]
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1sub hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hT1sum, hT2'_sum, hrq]
  exact ⟨S e, hS_sub e, hS_cov e⟩

private lemma succ_mul_le {x y : ℕ} (h : x ≤ y) : (y + 1) * x ≤ (x + 1) * y := by
  calc (y + 1) * x = y * x + x := by ring
    _ ≤ y * x + y := Nat.add_le_add_left h _
    _ = (x + 1) * y := by ring

private lemma abund_mono_2 {A B x y u v : ℕ} (hxpos : 0 < x) (hupos : 0 < u)
    (hxy : x ≤ y) (huv : u ≤ v)
    (h : A * ((x + 1) * (u + 1)) ≤ B * (x * u)) :
    A * ((y + 1) * (v + 1)) ≤ B * (y * v) := by
  have h1 : (y + 1) * (v + 1) * (x * u) ≤ (x + 1) * (u + 1) * (y * v) := by
    calc _ = ((y + 1) * x) * ((v + 1) * u) := by ring
      _ ≤ ((x + 1) * y) * ((u + 1) * v) := Nat.mul_le_mul (succ_mul_le hxy) (succ_mul_le huv)
      _ = _ := by ring
  have h2 : (x * u) * (A * ((y + 1) * (v + 1))) ≤ (x * u) * (B * (y * v)) := by
    calc _ = A * ((y + 1) * (v + 1) * (x * u)) := by ring
      _ ≤ A * ((x + 1) * (u + 1) * (y * v)) := Nat.mul_le_mul_left A h1
      _ = (A * ((x + 1) * (u + 1))) * (y * v) := by ring
      _ ≤ (B * (x * u)) * (y * v) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos hxpos hupos)

private lemma abund_mono_3 {A B x1 x2 x3 y1 y2 y3 : ℕ}
    (hp1 : 0 < x1) (hp2 : 0 < x2) (hp3 : 0 < x3)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (h : A * ((x1 + 1) * (x2 + 1) * (x3 + 1)) ≤ B * (x1 * x2 * x3)) :
    A * ((y1 + 1) * (y2 + 1) * (y3 + 1)) ≤ B * (y1 * y2 * y3) := by
  have hm : (y1 + 1) * (y2 + 1) * (y3 + 1) * (x1 * x2 * x3) ≤
      (x1 + 1) * (x2 + 1) * (x3 + 1) * (y1 * y2 * y3) := by
    calc _ = ((y1 + 1) * x1) * ((y2 + 1) * x2) * ((y3 + 1) * x3) := by ring
      _ ≤ ((x1 + 1) * y1) * ((x2 + 1) * y2) * ((x3 + 1) * y3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (succ_mul_le h1) (succ_mul_le h2)) (succ_mul_le h3)
      _ = _ := by ring
  have hf : (x1 * x2 * x3) * (A * ((y1 + 1) * (y2 + 1) * (y3 + 1))) ≤
      (x1 * x2 * x3) * (B * (y1 * y2 * y3)) := by
    calc _ = A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (x1 * x2 * x3)) := by ring
      _ ≤ A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (y1 * y2 * y3)) := Nat.mul_le_mul_left A hm
      _ = (A * ((x1 + 1) * (x2 + 1) * (x3 + 1))) * (y1 * y2 * y3) := by ring
      _ ≤ (B * (x1 * x2 * x3)) * (y1 * y2 * y3) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hf (by positivity)

private lemma abund_mono_5 {A B x1 x2 x3 x4 x5 y1 y2 y3 y4 y5 : ℕ}
    (hp1 : 0 < x1) (hp2 : 0 < x2) (hp3 : 0 < x3) (hp4 : 0 < x4) (hp5 : 0 < x5)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) (h5 : x5 ≤ y5)
    (h : A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1)) ≤
      B * (x1 * x2 * x3 * x4 * x5)) :
    A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1)) ≤
      B * (y1 * y2 * y3 * y4 * y5) := by
  have hm : (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) * (x1 * x2 * x3 * x4 * x5) ≤
      (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) * (y1 * y2 * y3 * y4 * y5) := by
    calc _ = ((y1 + 1) * x1) * ((y2 + 1) * x2) * ((y3 + 1) * x3) *
             ((y4 + 1) * x4) * ((y5 + 1) * x5) := by ring
      _ ≤ ((x1 + 1) * y1) * ((x2 + 1) * y2) * ((x3 + 1) * y3) *
          ((x4 + 1) * y4) * ((x5 + 1) * y5) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (succ_mul_le h1) (succ_mul_le h2)) (succ_mul_le h3))
            (succ_mul_le h4)) (succ_mul_le h5)
      _ = _ := by ring
  have hf : (x1 * x2 * x3 * x4 * x5) *
        (A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1))) ≤
      (x1 * x2 * x3 * x4 * x5) * (B * (y1 * y2 * y3 * y4 * y5)) := by
    calc _ = A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) *
               (x1 * x2 * x3 * x4 * x5)) := by ring
      _ ≤ A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) *
               (y1 * y2 * y3 * y4 * y5)) := Nat.mul_le_mul_left A hm
      _ = (A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1))) *
            (y1 * y2 * y3 * y4 * y5) := by ring
      _ ≤ (B * (x1 * x2 * x3 * x4 * x5)) * (y1 * y2 * y3 * y4 * y5) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hf (by positivity)

private def isSortedBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isSortedBool (b :: rest)

private lemma isSortedBool_sound {l : List ℕ} (h : isSortedBool l = true) : l.Pairwise (· < ·) := by
  apply List.isChain_iff_pairwise.mp
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rs =>
      simp only [isSortedBool, Bool.and_eq_true, Nat.blt_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩


private lemma prod_succ_ge_6 (q1 q2 q3 q4 q5 q6 : ℕ) :
    q1 * q2 * q3 * q4 * q5 * q6 +
      (q2 * q3 * q4 * q5 * q6 + q1 * q3 * q4 * q5 * q6 + q1 * q2 * q4 * q5 * q6 +
        q1 * q2 * q3 * q5 * q6 + q1 * q2 * q3 * q4 * q6 + q1 * q2 * q3 * q4 * q5) ≤
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1) := by
  have h5 := prod_succ_ge_5 q2 q3 q4 q5 q6
  have h6 := (step_succ q1 _ _).trans (Nat.mul_le_mul_left _ h5)
  have hl : q1 * (q2 * q3 * q4 * q5 * q6) +
      (q1 * (q3 * q4 * q5 * q6 + q2 * q4 * q5 * q6 + q2 * q3 * q5 * q6 +
        q2 * q3 * q4 * q6 + q2 * q3 * q4 * q5) + q2 * q3 * q4 * q5 * q6) =
      q1 * q2 * q3 * q4 * q5 * q6 +
        (q2 * q3 * q4 * q5 * q6 + q1 * q3 * q4 * q5 * q6 + q1 * q2 * q4 * q5 * q6 +
          q1 * q2 * q3 * q5 * q6 + q1 * q2 * q3 * q4 * q6 + q1 * q2 * q3 * q4 * q5) := by ring
  have hr : (q1 + 1) * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) =
      (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1) := by ring
  rwa [hl, hr] at h6

private lemma contra_6_gen {M_vol M_sig S_M B q1 q2 q3 q4 q5 q6 : ℕ}
    (hB : 0 < B) (hMB : 10 ^ 21 ≤ M_vol * B ^ 6)
    (hSM : (2 * M_sig + 1) * B ≤ (B + 6) * S_M)
    (hq1 : 0 < q1) (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h34 : q3 ≤ q4) (h45 : q4 ≤ q5) (h56 : q5 ≤ q6)
    (hbound : M_vol * (q1 * q2 * q3 * q4 * q5 * q6) < 10 ^ 21)
    (hle : S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) ≤
      (2 * M_sig + 1) * (q1 * q2 * q3 * q4 * q5 * q6)) : False := by
  let P := q1 * q2 * q3 * q4 * q5 * q6
  have hPpos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hP_lt : P < B ^ 6 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hbound hMB)
  let t1 := q2 * q3 * q4 * q5 * q6; let t2 := q1 * q3 * q4 * q5 * q6
  let t3 := q1 * q2 * q4 * q5 * q6; let t4 := q1 * q2 * q3 * q5 * q6
  let t5 := q1 * q2 * q3 * q4 * q6; let t6 := q1 * q2 * q3 * q4 * q5
  let E := t1 + t2 + t3 + t4 + t5 + t6
  have htprod : t1 * t2 * t3 * t4 * t5 * t6 = P ^ 5 := by dsimp only [t1, t2, t3, t4, t5, t6, P]; ring
  have ham := amgm6 t1 t2 t3 t4 t5 t6; rw [htprod] at ham
  have h6P : (6 * P) ^ 6 < (B * E) ^ 6 := by
    calc (6 * P) ^ 6 = 46656 * P ^ 5 * P := by ring
      _ < 46656 * P ^ 5 * B ^ 6 := Nat.mul_lt_mul_of_pos_left hP_lt (by positivity)
      _ ≤ E ^ 6 * B ^ 6 := Nat.mul_le_mul_right _ ham
      _ = (B * E) ^ 6 := by ring
  have hBE : 6 * P < B * E := lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) h6P
  have hBP : (B + 6) * P < B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) := by
    calc (B + 6) * P = B * P + 6 * P := by ring
      _ < B * P + B * E := Nat.add_lt_add_left hBE _
      _ = B * (P + E) := by ring
      _ ≤ B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1)) :=
          Nat.mul_le_mul_left B (prod_succ_ge_6 q1 q2 q3 q4 q5 q6)
  have hSMpos : 0 < S_M := by
    by_contra h0; have : S_M = 0 := by omega
    rw [this, mul_zero] at hSM
    have : 0 < (2 * M_sig + 1) * B := by positivity
    omega
  have hfin : B * ((2 * M_sig + 1) * P) <
      B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) := by
    calc B * ((2 * M_sig + 1) * P) = ((2 * M_sig + 1) * B) * P := by ring
      _ ≤ (B + 6) * S_M * P := Nat.mul_le_mul_right P hSM
      _ = S_M * ((B + 6) * P) := by ring
      _ < S_M * (B * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) :=
          Nat.mul_lt_mul_of_pos_left hBP hSMpos
      _ = B * (S_M * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) * (q5 + 1) * (q6 + 1))) := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hfin
  dsimp only [P] at hlt
  omega

private lemma abund_mono_4 {A B x1 x2 x3 x4 y1 y2 y3 y4 : ℕ}
    (hp1 : 0 < x1) (hp2 : 0 < x2) (hp3 : 0 < x3) (hp4 : 0 < x4)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4)
    (h : A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1)) ≤ B * (x1 * x2 * x3 * x4)) :
    A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1)) ≤ B * (y1 * y2 * y3 * y4) := by
  have hm : (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (x1 * x2 * x3 * x4) ≤
      (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (y1 * y2 * y3 * y4) := by
    calc _ = ((y1 + 1) * x1) * ((y2 + 1) * x2) * ((y3 + 1) * x3) * ((y4 + 1) * x4) := by ring
      _ ≤ ((x1 + 1) * y1) * ((x2 + 1) * y2) * ((x3 + 1) * y3) * ((x4 + 1) * y4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (succ_mul_le h1) (succ_mul_le h2))
            (succ_mul_le h3)) (succ_mul_le h4)
      _ = _ := by ring
  have hf : (x1 * x2 * x3 * x4) * (A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1))) ≤
      (x1 * x2 * x3 * x4) * (B * (y1 * y2 * y3 * y4)) := by
    calc _ = A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (x1 * x2 * x3 * x4)) := by ring
      _ ≤ A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (y1 * y2 * y3 * y4)) := Nat.mul_le_mul_left A hm
      _ = (A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1))) * (y1 * y2 * y3 * y4) := by ring
      _ ≤ (B * (x1 * x2 * x3 * x4)) * (y1 * y2 * y3 * y4) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hf (by positivity)

private lemma abund_mono_6 {A B x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℕ}
    (hp1 : 0 < x1) (hp2 : 0 < x2) (hp3 : 0 < x3) (hp4 : 0 < x4) (hp5 : 0 < x5) (hp6 : 0 < x6)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) (h5 : x5 ≤ y5) (h6 : x6 ≤ y6)
    (h : A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) * (x6 + 1)) ≤
      B * (x1 * x2 * x3 * x4 * x5 * x6)) :
    A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) * (y6 + 1)) ≤
      B * (y1 * y2 * y3 * y4 * y5 * y6) := by
  have hm : (y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) * (y6 + 1) *
        (x1 * x2 * x3 * x4 * x5 * x6) ≤
      (x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) * (x6 + 1) *
        (y1 * y2 * y3 * y4 * y5 * y6) := by
    calc _ = ((y1 + 1) * x1) * ((y2 + 1) * x2) * ((y3 + 1) * x3) *
             ((y4 + 1) * x4) * ((y5 + 1) * x5) * ((y6 + 1) * x6) := by ring
      _ ≤ ((x1 + 1) * y1) * ((x2 + 1) * y2) * ((x3 + 1) * y3) *
          ((x4 + 1) * y4) * ((x5 + 1) * y5) * ((x6 + 1) * y6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (succ_mul_le h1) (succ_mul_le h2)) (succ_mul_le h3))
            (succ_mul_le h4)) (succ_mul_le h5)) (succ_mul_le h6)
      _ = _ := by ring
  have hf : (x1 * x2 * x3 * x4 * x5 * x6) *
        (A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) * (y6 + 1))) ≤
      (x1 * x2 * x3 * x4 * x5 * x6) * (B * (y1 * y2 * y3 * y4 * y5 * y6)) := by
    calc _ = A * ((y1 + 1) * (y2 + 1) * (y3 + 1) * (y4 + 1) * (y5 + 1) * (y6 + 1) *
               (x1 * x2 * x3 * x4 * x5 * x6)) := by ring
      _ ≤ A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) * (x6 + 1) *
               (y1 * y2 * y3 * y4 * y5 * y6)) := Nat.mul_le_mul_left A hm
      _ = (A * ((x1 + 1) * (x2 + 1) * (x3 + 1) * (x4 + 1) * (x5 + 1) * (x6 + 1))) *
            (y1 * y2 * y3 * y4 * y5 * y6) := by ring
      _ ≤ (B * (x1 * x2 * x3 * x4 * x5 * x6)) * (y1 * y2 * y3 * y4 * y5 * y6) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hf (by positivity)

private def primesAll : List ℕ := [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853]

private lemma primesAll_cb_0 :
    (List.range 60).all (fun i =>
      let x := 109 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_1 :
    (List.range 60).all (fun i =>
      let x := 169 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_2 :
    (List.range 60).all (fun i =>
      let x := 229 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_3 :
    (List.range 60).all (fun i =>
      let x := 289 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_4 :
    (List.range 60).all (fun i =>
      let x := 349 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_5 :
    (List.range 60).all (fun i =>
      let x := 409 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_6 :
    (List.range 60).all (fun i =>
      let x := 469 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_7 :
    (List.range 60).all (fun i =>
      let x := 529 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_8 :
    (List.range 60).all (fun i =>
      let x := 589 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_9 :
    (List.range 60).all (fun i =>
      let x := 649 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_10 :
    (List.range 60).all (fun i =>
      let x := 709 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_11 :
    (List.range 60).all (fun i =>
      let x := 769 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_12 :
    (List.range 25).all (fun i =>
      let x := 829 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by rfl

private lemma mem_primesAll {x : ℕ} (hx : x.Prime) (hlo : 109 ≤ x) (hhi : x ≤ 853) :
    x ∈ primesAll := by
  have hb : (Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || primesAll.contains x) = true := by
    by_cases hc0 : x ≤ 168
    · have hb := List.all_eq_true.mp primesAll_cb_0 (x - 109) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 109 + (x - 109) = x by omega] at hb
    by_cases hc1 : x ≤ 228
    · have hb := List.all_eq_true.mp primesAll_cb_1 (x - 169) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 169 + (x - 169) = x by omega] at hb
    by_cases hc2 : x ≤ 288
    · have hb := List.all_eq_true.mp primesAll_cb_2 (x - 229) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 229 + (x - 229) = x by omega] at hb
    by_cases hc3 : x ≤ 348
    · have hb := List.all_eq_true.mp primesAll_cb_3 (x - 289) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 289 + (x - 289) = x by omega] at hb
    by_cases hc4 : x ≤ 408
    · have hb := List.all_eq_true.mp primesAll_cb_4 (x - 349) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 349 + (x - 349) = x by omega] at hb
    by_cases hc5 : x ≤ 468
    · have hb := List.all_eq_true.mp primesAll_cb_5 (x - 409) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 409 + (x - 409) = x by omega] at hb
    by_cases hc6 : x ≤ 528
    · have hb := List.all_eq_true.mp primesAll_cb_6 (x - 469) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 469 + (x - 469) = x by omega] at hb
    by_cases hc7 : x ≤ 588
    · have hb := List.all_eq_true.mp primesAll_cb_7 (x - 529) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 529 + (x - 529) = x by omega] at hb
    by_cases hc8 : x ≤ 648
    · have hb := List.all_eq_true.mp primesAll_cb_8 (x - 589) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 589 + (x - 589) = x by omega] at hb
    by_cases hc9 : x ≤ 708
    · have hb := List.all_eq_true.mp primesAll_cb_9 (x - 649) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 649 + (x - 649) = x by omega] at hb
    by_cases hc10 : x ≤ 768
    · have hb := List.all_eq_true.mp primesAll_cb_10 (x - 709) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 709 + (x - 709) = x by omega] at hb
    by_cases hc11 : x ≤ 828
    · have hb := List.all_eq_true.mp primesAll_cb_11 (x - 769) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 769 + (x - 769) = x by omega] at hb
    have hb := List.all_eq_true.mp primesAll_cb_12 (x - 829) (List.mem_range.mpr (by omega))
    dsimp only at hb; rwa [show 829 + (x - 829) = x by omega] at hb
  simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
  have hnotd : ∀ q : ℕ, q.Prime → q ≤ 29 → x % q ≠ 0 := fun q hq hqle hmod => by
    rcases hx.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hxeq
    · exact hq.ne_one h1
    · omega
  have hrem_elim : (x % 2 = 0 ∨ x % 3 = 0 ∨ x % 5 = 0 ∨ x % 7 = 0 ∨ x % 11 = 0 ∨ x % 13 = 0 ∨ x % 17 = 0 ∨ x % 19 = 0 ∨ x % 23 = 0 ∨ x % 29 = 0) → False := by
    intro hr
    rcases hr with h | h | h | h | h | h | h | h | h | h
    · exact hnotd 2 (by norm_num) (by omega) h
    · exact hnotd 3 (by norm_num) (by omega) h
    · exact hnotd 5 (by norm_num) (by omega) h
    · exact hnotd 7 (by norm_num) (by omega) h
    · exact hnotd 11 (by norm_num) (by omega) h
    · exact hnotd 13 (by norm_num) (by omega) h
    · exact hnotd 17 (by norm_num) (by omega) h
    · exact hnotd 19 (by norm_num) (by omega) h
    · exact hnotd 23 (by norm_num) (by omega) h
    · exact hnotd 29 (by norm_num) (by omega) h
  rcases hb with hrem | hmem
  · exact (hrem_elim (by simpa only [or_assoc] using hrem)).elim
  · exact hmem

private def ok5_tail (lim pp5 A B p5 : ℕ) : Bool :=
  Nat.ble B A ||
  Nat.blt (A - 1) ((B - A) * (p5 + 2)) ||
  Nat.blt ((B - A) * (lim / pp5)) (A - 1) ||
  !(Nat.beq ((A - 1) % (B - A)) 0)

private lemma ok5_core {lim_succ lim pp5 A B p5 p6 : ℕ}
    (hlim : lim_succ = lim + 1)
    (hpp5_pos : 0 < pp5)
    (hA2 : 2 ≤ A)
    (h56 : p5 + 2 ≤ p6)
    (hvol : pp5 * p6 < lim_succ)
    (hdio : A * (p6 + 1) = B * p6 + 1)
    (hok : ok5_tail lim pp5 A B p5 = true) : False := by
  unfold ok5_tail at hok
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true'] at hok
  rcases hok with ((h | h) | h) | h
  · have hle_m : B * p6 ≤ A * p6 := Nat.mul_le_mul_right p6 h
    have h_eq : A * p6 + A = B * p6 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
    omega
  · have hdp : (B - A) * p6 = A - 1 := by
      have h1 : A * p6 + A = B * p6 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p6 = B * p6 - A * p6 := Nat.sub_mul B A p6
      omega
    have hle_m : (B - A) * (p5 + 2) ≤ (B - A) * p6 := Nat.mul_le_mul_left (B - A) h56
    rw [hdp] at hle_m
    exact absurd (lt_of_le_of_lt hle_m h) (Nat.lt_irrefl _)
  · have hdp : (B - A) * p6 = A - 1 := by
      have h1 : A * p6 + A = B * p6 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p6 = B * p6 - A * p6 := Nat.sub_mul B A p6
      omega
    have hp6_le : p6 ≤ lim / pp5 :=
      (Nat.le_div_iff_mul_le hpp5_pos).mpr (by rw [Nat.mul_comm]; omega)
    have hle_m : (B - A) * p6 ≤ (B - A) * (lim / pp5) := Nat.mul_le_mul_left (B - A) hp6_le
    rw [hdp] at hle_m
    exact absurd (lt_of_le_of_lt hle_m h) (Nat.lt_irrefl _)
  · have hdp : (B - A) * p6 = A - 1 := by
      have h1 : A * p6 + A = B * p6 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p6 = B * p6 - A * p6 := Nat.sub_mul B A p6
      omega
    have hmod : (A - 1) % (B - A) = 0 := by rw [← hdp]; exact Nat.mul_mod_right (B - A) p6
    simp [hmod] at h

private def checkP4_go (pp4 A4 B4 : ℕ) : List ℕ → Bool
  | [] => true
  | p5 :: rest =>
      let pp5 := pp4 * p5
      let A := A4 * (p5 + 1)
      let B := B4 * p5
      Nat.ble 286220077479775 (pp5 * (p5 + 2)) ||
      Nat.ble (A * (p5 + 3)) (B * (p5 + 2)) ||
      (ok5_tail 286220077479774 pp5 A B p5 && checkP4_go pp4 A4 B4 rest)

private def checkP4_body (pp4 A4 B4 : ℕ) (ps : List ℕ) : Bool :=
  let Mp4 := 15 * B4
  let Sp4 := 30 * A4
  let c2 :=
    if Nat.blt Sp4 (2 * Mp4 + 1) then
      let B2 := (2 * Sp4) / (2 * Mp4 + 1 - Sp4)
      Nat.ble 1000000000000000000000 (Mp4 * B2 * B2)
    else true
  c2 ||
  ((Nat.ble 286220077479775 (pp4 * 857 * (857 + 2)) ||
    Nat.ble (A4 * (857 + 1) * (857 + 3)) (B4 * 857 * (857 + 2))) &&
   checkP4_go pp4 A4 B4 ps)

private def checkP3_go (pp3 A3 B3 : ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
      let pp4 := pp3 * p4
      let A4 := A3 * (p4 + 1)
      let B4 := B3 * p4
      Nat.ble 286220077479775 (pp4 * (p4 + 2) * (p4 + 4)) ||
      Nat.ble (A4 * (p4 + 3) * (p4 + 5)) (B4 * (p4 + 2) * (p4 + 4)) ||
      (checkP4_body pp4 A4 B4 rest && checkP3_go pp3 A3 B3 rest)

private def checkP3_body (pp3 A3 B3 : ℕ) (ps : List ℕ) : Bool :=
  let Mp3 := 15 * B3
  let Sp3 := 30 * A3
  let c3 :=
    if Nat.blt Sp3 (2 * Mp3 + 1) then
      let B3' := (3 * Sp3) / (2 * Mp3 + 1 - Sp3)
      Nat.ble 1000000000000000000000 (Mp3 * B3' * B3' * B3')
    else true
  c3 || checkP3_go pp3 A3 B3 ps

private def checkP2_go (pp2 A2 B2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
      let pp3 := pp2 * p3
      let A3 := A2 * (p3 + 1)
      let B3 := B2 * p3
      Nat.ble 286220077479775 (pp3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) ||
      Nat.ble (A3 * (p3 + 3) * (p3 + 5) * (p3 + 7)) (B3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) ||
      (checkP3_body pp3 A3 B3 rest && checkP2_go pp2 A2 B2 rest)

private def checkP2_body (pp2 A2 B2 : ℕ) (ps : List ℕ) : Bool :=
  let Mp2 := 15 * B2
  let Sp2 := 30 * A2
  let c4 :=
    if Nat.blt Sp2 (2 * Mp2 + 1) then
      let B4 := (4 * Sp2) / (2 * Mp2 + 1 - Sp2)
      Nat.ble 1000000000000000000000 (Mp2 * B4 * B4 * B4 * B4)
    else true
  c4 || checkP2_go pp2 A2 B2 ps

private lemma checkP4_go_sound {pp4 A4 B4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP4_go pp4 A4 B4 ps = true)
    (hp5_in : p5 ∈ ps)
    (hsort : ps.Pairwise (· < ·))
    (hpp4_pos : 0 < pp4)
    (hA4 : 2 ≤ A4)
    (h56 : p5 + 2 ≤ p6)
    (hvol : pp4 * p5 * p6 < 286220077479775)
    (hdio : A4 * (p5 + 1) * (p6 + 1) = B4 * p5 * p6 + 1) : False := by
  induction ps with
  | nil => simp at hp5_in
  | cons a rest ih =>
    dsimp only [checkP4_go] at hok
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
    have ⟨hhead, hpw⟩ := List.pairwise_cons.mp hsort
    have ha_le : a ≤ p5 := by
      rcases List.mem_cons.mp hp5_in with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hhead p5 hmem)
    rcases hok with (hv | ha) | ⟨hok5, hrest⟩
    · have hle_v : pp4 * a * (a + 2) ≤ pp4 * p5 * p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha_le) (le_trans (Nat.add_le_add_right ha_le 2) h56)
      exact absurd (lt_of_le_of_lt (le_trans hv hle_v) hvol) (Nat.lt_irrefl _)
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · simp at ha; omega
      · have hm := abund_mono_2 (A := A4) (B := B4) (x := a) (u := a + 2) (y := p5) (v := p6)
          ha_pos (by omega) ha_le (le_trans (Nat.add_le_add_right ha_le 2) h56)
          (by
            calc A4 * ((a + 1) * (a + 2 + 1)) = A4 * (a + 1) * (a + 3) := by ring
              _ ≤ B4 * a * (a + 2) := ha
              _ = B4 * (a * (a + 2)) := by ring)
        have hle_d : A4 * (p5 + 1) * (p6 + 1) ≤ B4 * p5 * p6 := by
          calc A4 * (p5 + 1) * (p6 + 1) = A4 * ((p5 + 1) * (p6 + 1)) := by ring
            _ ≤ B4 * (p5 * p6) := hm
            _ = B4 * p5 * p6 := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    · rcases List.mem_cons.mp hp5_in with rfl | hmem
      · have hp5_pos : 0 < p5 := by
          rcases Nat.eq_zero_or_pos p5 with rfl | hp
          · simp at hdio; omega
          · exact hp
        have hA5 : 2 ≤ A4 * (p5 + 1) := le_trans hA4 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact ok5_core (lim := 286220077479774) (by norm_num) (Nat.mul_pos hpp4_pos hp5_pos) hA5 h56 hvol hdio hok5
      · exact ih hrest hmem hpw

private lemma checkP4_body_sound {pp4 A4 B4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP4_body pp4 A4 B4 ps = true)
    (hpp4_pos : 0 < pp4)
    (hA4 : 2 ≤ A4)
    (hsort : ps.Pairwise (· < ·))
    (hp5_in : p5 ≤ 853 → p5 ∈ ps)
    (hp5_p : p5.Prime)
    (hp5_lo : 109 ≤ p5)
    (h56 : p5 + 2 ≤ p6)
    (hvol : pp4 * p5 * p6 < 286220077479775)
    (hnvol : 15 * (B4 * p5 * p6) < 10 ^ 21)
    (hdio : A4 * (p5 + 1) * (p6 + 1) = B4 * p5 * p6 + 1) : False := by
  dsimp only [checkP4_body] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with hc2 | ⟨hcut, hall⟩
  · set Mp4 := 15 * B4
    set Sp4 := 30 * A4
    have hmul := congrArg (30 * ·) hdio
    have hS : 30 * (A4 * (p5 + 1) * (p6 + 1)) = Sp4 * ((p5 + 1) * (p6 + 1)) := by dsimp only [Sp4]; ring
    have hM : 30 * (B4 * p5 * p6 + 1) = 2 * Mp4 * (p5 * p6) + 30 := by dsimp only [Mp4]; ring
    rw [hS, hM] at hmul
    have h5_p5 : 5 ≤ p5 := le_trans (by norm_num) hp5_lo
    have h6_p6 : 6 ≤ p6 := le_trans (by norm_num) (le_trans (Nat.add_le_add_right h5_p5 2) h56)
    have hp56 : 30 ≤ p5 * p6 := Nat.mul_le_mul h5_p5 h6_p6
    have hle2 : Sp4 * ((p5 + 1) * (p6 + 1)) ≤ (2 * Mp4 + 1) * (p5 * p6) := by
      calc Sp4 * ((p5 + 1) * (p6 + 1)) = 2 * Mp4 * (p5 * p6) + 30 := hmul
        _ ≤ 2 * Mp4 * (p5 * p6) + p5 * p6 := Nat.add_le_add_left hp56 _
        _ = (2 * Mp4 + 1) * (p5 * p6) := by ring
    by_cases hlt : Sp4 < 2 * Mp4 + 1
    · have hblt : Nat.blt Sp4 (2 * Mp4 + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hc2
      simp only [Nat.ble_eq] at hc2
      set gap := 2 * Mp4 + 1 - Sp4
      set B2 := (2 * Sp4) / gap
      have hc2' : 10 ^ 21 ≤ Mp4 * B2 ^ 2 := by
        have : Mp4 * B2 ^ 2 = Mp4 * B2 * B2 := by ring
        rw [this]; exact le_trans (by norm_num) hc2
      have hB2_sm : (2 * Mp4 + 1) * B2 ≤ (B2 + 2) * Sp4 := by
        have hdm : gap * B2 ≤ 2 * Sp4 := Nat.mul_div_le (2 * Sp4) gap
        have : gap * B2 + Sp4 * B2 = (2 * Mp4 + 1) * B2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hB2_pos : 0 < B2 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc2')
      exact contra_2 hB2_pos hc2' hB2_sm hp5_p.pos (Nat.le_trans (Nat.le_add_right p5 2) h56)
        (by calc Mp4 * (p5 * p6) = 15 * (B4 * p5 * p6) := by dsimp only [Mp4]; ring
              _ < 10 ^ 21 := hnvol) hle2
    · have hge : 2 * Mp4 + 1 ≤ Sp4 := Nat.le_of_not_lt hlt
      have hlt_s : p5 * p6 < (p5 + 1) * (p6 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p5) (Nat.lt_succ_self p6)
      have hgt2 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle2 hgt2) (Nat.lt_irrefl _)
  · have hp5_le : p5 ≤ 853 := by
      by_contra hgt
      have hp5_cut : 857 ≤ p5 := by
        have hnot : ∀ x, 854 ≤ x → x ≤ 856 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p5 (by omega) (by omega) hp5_p
      rcases hcut with hv5 | ha5
      · have hle_v : pp4 * 857 * (857 + 2) ≤ pp4 * p5 * p6 := by
          have := Nat.mul_le_mul hp5_cut (show 857 + 2 ≤ p6 by omega)
          calc _ = pp4 * (857 * (857 + 2)) := by ring
            _ ≤ pp4 * (p5 * p6) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        exact absurd (lt_of_le_of_lt (le_trans hv5 hle_v) hvol) (Nat.lt_irrefl _)
      · have hm := abund_mono_2 (A := A4) (B := B4) (x := 857) (u := 857 + 2) (y := p5) (v := p6)
          (by norm_num) (by norm_num) hp5_cut (le_trans (Nat.add_le_add_right hp5_cut 2) h56)
          (by
            calc _ = A4 * (857 + 1) * (857 + 3) := by ring
              _ ≤ B4 * 857 * (857 + 2) := ha5
              _ = _ := by ring)
        have hle_d : A4 * (p5 + 1) * (p6 + 1) ≤ B4 * p5 * p6 := by
          calc _ = A4 * ((p5 + 1) * (p6 + 1)) := by ring
            _ ≤ B4 * (p5 * p6) := hm
            _ = _ := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    exact checkP4_go_sound hall (hp5_in hp5_le) hsort hpp4_pos hA4 h56 hvol hdio

private lemma checkP3_go_sound {pp3 A3 B3 p4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP3_go pp3 A3 B3 ps = true)
    (hp4_in : p4 ∈ ps)
    (hpp3_pos : 0 < pp3)
    (hA3 : 2 ≤ A3)
    (hsort : ps.Pairwise (· < ·))
    (hp5_all : ∀ x, x ∈ primesAll → p5 ≤ x → x ∈ ps)
    (hp5_p : p5.Prime) (hp5_lo : 109 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 15 * (B3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : A3 * (p4 + 1) * (p5 + 1) * (p6 + 1) = B3 * p4 * p5 * p6 + 1) : False := by
  induction ps with
  | nil => simp at hp4_in
  | cons a rest ih =>
    dsimp only [checkP3_go] at hok
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
    have ⟨hhead, hpw⟩ := List.pairwise_cons.mp hsort
    have ha_le : a ≤ p4 := by
      rcases List.mem_cons.mp hp4_in with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hhead p4 hmem)
    rcases hok with (hv | ha) | ⟨hb4, hrest⟩
    · have hle_v : pp3 * a * (a + 2) * (a + 4) ≤ pp3 * p4 * p5 * p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha_le)
          (le_trans (Nat.add_le_add_right ha_le 2) h45))
          (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right ha_le 2) h45) 2) h56)
      exact absurd (lt_of_le_of_lt (le_trans hv hle_v) hvol) (Nat.lt_irrefl _)
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · simp at ha; omega
      · have hm := abund_mono_3 (A := A3) (B := B3) (x1 := a) (x2 := a + 2) (x3 := a + 4)
          (y1 := p4) (y2 := p5) (y3 := p6) ha_pos (by omega) (by omega) ha_le
          (le_trans (Nat.add_le_add_right ha_le 2) h45)
          (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right ha_le 2) h45) 2) h56)
          (by
            calc _ = A3 * (a + 1) * (a + 3) * (a + 5) := by ring
              _ ≤ B3 * a * (a + 2) * (a + 4) := ha
              _ = _ := by ring)
        have hle_d : A3 * (p4 + 1) * (p5 + 1) * (p6 + 1) ≤ B3 * p4 * p5 * p6 := by
          calc _ = A3 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ ≤ B3 * (p4 * p5 * p6) := hm
            _ = _ := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    · rcases List.mem_cons.mp hp4_in with rfl | hmem
      · have hp4_pos : 0 < p4 := by
          rcases Nat.eq_zero_or_pos p4 with rfl | hp
          · simp at hdio; omega
          · exact hp
        have hA4 : 2 ≤ A3 * (p4 + 1) := le_trans hA3 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        refine checkP4_body_sound hb4 (Nat.mul_pos hpp3_pos hp4_pos) hA4 hpw (fun hp5_le => ?_)
          hp5_p hp5_lo h56 hvol (by convert hnvol using 1) (by convert hdio using 1)
        have hm := hp5_all p5 (mem_primesAll hp5_p hp5_lo hp5_le) le_rfl
        rcases List.mem_cons.mp hm with rfl | hr
        · omega
        · exact hr
      · exact ih hrest hmem hpw (fun x hx hle => by
          have hm := hp5_all x hx hle
          rcases List.mem_cons.mp hm with rfl | hr
          · have : x < p4 := hhead p4 hmem; omega
          · exact hr)

private lemma checkP3_body_sound {pp3 A3 B3 p4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP3_body pp3 A3 B3 ps = true)
    (hpp3_pos : 0 < pp3)
    (hA3 : 2 ≤ A3)
    (hsort : ps.Pairwise (· < ·))
    (hsub : ∀ x ∈ primesAll, p4 ≤ x → x ∈ ps)
    (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853)
    (hp5_lo : 109 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 15 * (B3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : A3 * (p4 + 1) * (p5 + 1) * (p6 + 1) = B3 * p4 * p5 * p6 + 1) : False := by
  dsimp only [checkP3_body] at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hc3 | hgo
  · set Mp3 := 15 * B3
    set Sp3 := 30 * A3
    have hmul := congrArg (30 * ·) hdio
    have hS : 30 * (A3 * (p4 + 1) * (p5 + 1) * (p6 + 1)) = Sp3 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) := by
      dsimp only [Sp3]; ring
    have hM : 30 * (B3 * p4 * p5 * p6 + 1) = 2 * Mp3 * (p4 * p5 * p6) + 30 := by dsimp only [Mp3]; ring
    rw [hS, hM] at hmul
    have hp456 : 30 ≤ p4 * p5 * p6 :=
      calc 30 ≤ 5 * 6 * 1 := by norm_num
        _ ≤ p4 * p5 * p6 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have hle3 : Sp3 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) ≤ (2 * Mp3 + 1) * (p4 * p5 * p6) := by
      calc Sp3 * ((p4 + 1) * (p5 + 1) * (p6 + 1)) = 2 * Mp3 * (p4 * p5 * p6) + 30 := hmul
        _ ≤ 2 * Mp3 * (p4 * p5 * p6) + p4 * p5 * p6 := Nat.add_le_add_left hp456 _
        _ = (2 * Mp3 + 1) * (p4 * p5 * p6) := by ring
    by_cases hlt : Sp3 < 2 * Mp3 + 1
    · have hblt : Nat.blt Sp3 (2 * Mp3 + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hc3
      simp only [Nat.ble_eq] at hc3
      set gap := 2 * Mp3 + 1 - Sp3
      set B3' := (3 * Sp3) / gap
      have hc3' : 10 ^ 21 ≤ Mp3 * B3' ^ 3 := by
        have : Mp3 * B3' ^ 3 = Mp3 * B3' * B3' * B3' := by ring
        rw [this]; exact le_trans (by norm_num) hc3
      have hB3_sm : (2 * Mp3 + 1) * B3' ≤ (B3' + 3) * Sp3 := by
        have hdm : gap * B3' ≤ 3 * Sp3 := Nat.mul_div_le (3 * Sp3) gap
        have : gap * B3' + Sp3 * B3' = (2 * Mp3 + 1) * B3' := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hB3_pos : 0 < B3' := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc3')
      exact contra_3 hB3_pos hc3' hB3_sm hp4_p.pos
        (Nat.le_trans (Nat.le_add_right p4 2) h45) (Nat.le_trans (Nat.le_add_right p5 2) h56)
        (by calc Mp3 * (p4 * p5 * p6) = 15 * (B3 * p4 * p5 * p6) := by dsimp only [Mp3]; ring
              _ < 10 ^ 21 := hnvol) hle3
    · have hge : 2 * Mp3 + 1 ≤ Sp3 := Nat.le_of_not_lt hlt
      have hlt_s : p4 * p5 * p6 < (p4 + 1) * (p5 + 1) * (p6 + 1) := by
        have h45' : p4 * p5 < (p4 + 1) * (p5 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p4) (Nat.lt_succ_self p5)
        exact Nat.mul_lt_mul'' h45' (Nat.lt_succ_self p6)
      have hgt3 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle3 hgt3) (Nat.lt_irrefl _)
  · exact checkP3_go_sound hgo (hsub p4 (mem_primesAll hp4_p hp4_lo hp4_hi) le_rfl) hpp3_pos hA3 hsort
      (fun x hx hle => hsub x hx (by omega)) hp5_p hp5_lo h45 h56 hvol hnvol hdio

private lemma checkP2_go_sound {pp2 A2 B2 p3 p4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP2_go pp2 A2 B2 ps = true)
    (hp3_in : p3 ∈ ps)
    (hpp2_pos : 0 < pp2)
    (hA2 : 2 ≤ A2)
    (hsort : ps.Pairwise (· < ·))
    (hp4_all : ∀ x, x ∈ primesAll → p3 < x → x ∈ ps)
    (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853)
    (hp5_lo : 109 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 15 * (B2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : A2 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) = B2 * p3 * p4 * p5 * p6 + 1) : False := by
  induction ps with
  | nil => simp at hp3_in
  | cons a rest ih =>
    dsimp only [checkP2_go] at hok
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
    have ⟨hhead, hpw⟩ := List.pairwise_cons.mp hsort
    have ha_le : a ≤ p3 := by
      rcases List.mem_cons.mp hp3_in with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hhead p3 hmem)
    rcases hok with (hv | ha) | ⟨hb3, hrest⟩
    · have h4' : a + 2 ≤ p4 := le_trans (Nat.add_le_add_right ha_le 2) h34
      have h5' : a + 4 ≤ p5 := le_trans (Nat.add_le_add_right h4' 2) h45
      have h6' : a + 6 ≤ p6 := le_trans (Nat.add_le_add_right h5' 2) h56
      have hle_v : pp2 * a * (a + 2) * (a + 4) * (a + 6) ≤ pp2 * p3 * p4 * p5 * p6 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha_le) h4') h5') h6'
      exact absurd (lt_of_le_of_lt (le_trans hv hle_v) hvol) (Nat.lt_irrefl _)
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · simp at ha; omega
      · have h4' : a + 2 ≤ p4 := le_trans (Nat.add_le_add_right ha_le 2) h34
        have h5' : a + 4 ≤ p5 := le_trans (Nat.add_le_add_right h4' 2) h45
        have h6' : a + 6 ≤ p6 := le_trans (Nat.add_le_add_right h5' 2) h56
        have hm := abund_mono_4 (A := A2) (B := B2)
          (x1 := a) (x2 := a + 2) (x3 := a + 4) (x4 := a + 6)
          (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
          ha_pos (by omega) (by omega) (by omega) ha_le h4' h5' h6'
          (by
            calc _ = A2 * (a + 1) * (a + 3) * (a + 5) * (a + 7) := by ring
              _ ≤ B2 * a * (a + 2) * (a + 4) * (a + 6) := ha
              _ = _ := by ring)
        have hle_d : A2 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) ≤ B2 * p3 * p4 * p5 * p6 := by
          calc _ = A2 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ ≤ B2 * (p3 * p4 * p5 * p6) := hm
            _ = _ := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    · rcases List.mem_cons.mp hp3_in with rfl | hmem
      · have hp3_pos : 0 < p3 := by
          rcases Nat.eq_zero_or_pos p3 with rfl | hp
          · simp at hdio; omega
          · exact hp
        have hA3 : 2 ≤ A2 * (p3 + 1) := le_trans hA2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        refine checkP3_body_sound hb3 (Nat.mul_pos hpp2_pos hp3_pos) hA3 hpw (fun x hx hle => ?_)
          hp4_p hp5_p hp4_lo hp4_hi hp5_lo h45 h56 hvol
          (by convert hnvol using 1) (by convert hdio using 1)
        have hm := hp4_all x hx (by omega)
        rcases List.mem_cons.mp hm with rfl | hr
        · omega
        · exact hr
      · exact ih hrest hmem hpw (fun x hx hlt => by
          have hm := hp4_all x hx hlt
          rcases List.mem_cons.mp hm with rfl | hr
          · have : x < p3 := hhead p3 hmem; omega
          · exact hr)

private lemma checkP2_body_sound {pp2 A2 B2 p3 p4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP2_body pp2 A2 B2 ps = true)
    (hpp2_pos : 0 < pp2)
    (hA2 : 2 ≤ A2)
    (hsort : ps.Pairwise (· < ·))
    (hsub : ∀ x ∈ primesAll, p3 ≤ x → x ∈ ps)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853)
    (hp5_lo : 109 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 15 * (B2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : A2 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) = B2 * p3 * p4 * p5 * p6 + 1) : False := by
  dsimp only [checkP2_body] at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hc4 | hgo
  · set Mp2 := 15 * B2
    set Sp2 := 30 * A2
    have hmul := congrArg (30 * ·) hdio
    have hS : 30 * (A2 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
        Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by dsimp only [Sp2]; ring
    have hM : 30 * (B2 * p3 * p4 * p5 * p6 + 1) =
        2 * Mp2 * (p3 * p4 * p5 * p6) + 30 := by dsimp only [Mp2]; ring
    rw [hS, hM] at hmul
    have hp3456 : 30 ≤ p3 * p4 * p5 * p6 :=
      calc 30 ≤ 5 * 6 * 1 * 1 := by norm_num
        _ ≤ p3 * p4 * p5 * p6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    have hle4 : Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤ (2 * Mp2 + 1) * (p3 * p4 * p5 * p6) := by
      calc Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) = 2 * Mp2 * (p3 * p4 * p5 * p6) + 30 := hmul
        _ ≤ 2 * Mp2 * (p3 * p4 * p5 * p6) + p3 * p4 * p5 * p6 := Nat.add_le_add_left hp3456 _
        _ = (2 * Mp2 + 1) * (p3 * p4 * p5 * p6) := by ring
    by_cases hlt : Sp2 < 2 * Mp2 + 1
    · have hblt : Nat.blt Sp2 (2 * Mp2 + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hc4
      simp only [Nat.ble_eq] at hc4
      set gap := 2 * Mp2 + 1 - Sp2
      set B4 := (4 * Sp2) / gap
      have hc4' : 10 ^ 21 ≤ Mp2 * B4 ^ 4 := by
        have : Mp2 * B4 ^ 4 = Mp2 * B4 * B4 * B4 * B4 := by ring
        rw [this]; exact le_trans (by norm_num) hc4
      have hB4_sm : (2 * Mp2 + 1) * B4 ≤ (B4 + 4) * Sp2 := by
        have hdm : gap * B4 ≤ 4 * Sp2 := Nat.mul_div_le (4 * Sp2) gap
        have : gap * B4 + Sp2 * B4 = (2 * Mp2 + 1) * B4 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hB4_pos : 0 < B4 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc4')
      exact contra_4_gen (M_vol := Mp2) (M_sig := Mp2) (S_M := Sp2) (B := B4)
        hB4_pos hc4' hB4_sm hp3_p.pos
        (Nat.le_trans (Nat.le_add_right p3 2) h34)
        (Nat.le_trans (Nat.le_add_right p4 2) h45)
        (Nat.le_trans (Nat.le_add_right p5 2) h56)
        (by calc Mp2 * (p3 * p4 * p5 * p6) = 15 * (B2 * p3 * p4 * p5 * p6) := by dsimp only [Mp2]; ring
              _ < 10 ^ 21 := hnvol) hle4
    · have hge : 2 * Mp2 + 1 ≤ Sp2 := Nat.le_of_not_lt hlt
      have hlt_s : p3 * p4 * p5 * p6 < (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) := by
        have h34' : p3 * p4 < (p3 + 1) * (p4 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p3) (Nat.lt_succ_self p4)
        have h56' : p5 * p6 < (p5 + 1) * (p6 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p5) (Nat.lt_succ_self p6)
        calc p3 * p4 * p5 * p6 = (p3 * p4) * (p5 * p6) := by ring
          _ < ((p3 + 1) * (p4 + 1)) * ((p5 + 1) * (p6 + 1)) := Nat.mul_lt_mul'' h34' h56'
          _ = _ := by ring
      have hgt4 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle4 hgt4) (Nat.lt_irrefl _)
  · exact checkP2_go_sound hgo (hsub p3 (mem_primesAll hp3_p hp3_lo hp3_hi) le_rfl) hpp2_pos hA2 hsort
      (fun x hx hlt => hsub x hx (by omega)) hp4_p hp5_p hp4_lo hp4_hi hp5_lo h34 h45 h56 hvol hnvol hdio

private lemma primesAll_sorted : primesAll.Pairwise (· < ·) :=
  isSortedBool_sound (by rfl)

private lemma ck3_109_113_127 : checkP3_body 1564259 362423255040 364348770539 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
private lemma ck3_109_113_131 : checkP3_body 1613527 373748981760 375824322367 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
private lemma ck3_109_113_137 : checkP3_body 1687429 390737571840 393037650109 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_109_113_139 : checkP3_body 1712063 396400435200 398775426023 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_109_113_149 : checkP3_body 1835233 424714752000 427464305593 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_109_113_151 : checkP3_body 1859867 430377615360 433202081507 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_113_157 : checkP3_body 1933769 447366205440 450415409249 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_113_163 : checkP3_body 2007671 464354795520 467628736991 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_113_167 : checkP3_body 2056939 475680522240 479104288819 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_113_173 : checkP3_body 2130841 492669112320 496317616561 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_113_179 : checkP3_body 2204743 509657702400 513530944303 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_113_181 : checkP3_body 2229377 515320565760 519268720217 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_113_191 : checkP3_body 2352547 543634882560 547957599787 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_113_193 : checkP3_body 2377181 549297745920 553695375701 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_113_197 : checkP3_body 2426449 560623472640 565170927529 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_113_199 : checkP3_body 2451083 566286336000 570908703443 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_113_211 : checkP3_body 2598887 600263516160 605335358927 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_113_223 : checkP3_body 2746691 634240696320 639762014411 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_113_227 : checkP3_body 2795959 645566423040 651237566239 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_113_229 : checkP3_body 2820593 651229286400 656975342153 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_113_233 : checkP3_body 2869861 662555013120 668450893981 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_113_239 : checkP3_body 2943763 679543603200 685664221723 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_113_241 : checkP3_body 2968397 685206466560 691401997637 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_113_251 : checkP3_body 3091567 713520783360 720090877207 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_113_257 : checkP3_body 3165469 730509373440 737304204949 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_113_263 : checkP3_body 3239371 747497963520 754517532691 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_109_113_269 : checkP3_body 3313273 764486553600 771730860433 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_109_113_271 : checkP3_body 3337907 770149416960 777468636347 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
private lemma ck3_109_113_277 : checkP3_body 3411809 787138007040 794681964089 (primesAll.filter (fun y => Nat.blt 277 y)) = true := by rfl
private lemma ck3_109_113_281 : checkP3_body 3461077 798463733760 806157515917 (primesAll.filter (fun y => Nat.blt 281 y)) = true := by rfl
private lemma ck3_109_113_283 : checkP3_body 3485711 804126597120 811895291831 (primesAll.filter (fun y => Nat.blt 283 y)) = true := by rfl
private lemma ck3_109_113_293 : checkP3_body 3608881 832440913920 840584171401 (primesAll.filter (fun y => Nat.blt 293 y)) = true := by rfl
private lemma ck3_109_127_131 : checkP3_body 1813433 419647979520 422386627793 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
private lemma ck3_109_127_137 : checkP3_body 1896491 438722887680 441732580211 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_109_127_139 : checkP3_body 1924177 445081190400 448181231017 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_109_127_149 : checkP3_body 2062607 476872704000 480424485047 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_109_127_151 : checkP3_body 2090293 483231006720 486873135853 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_127_157 : checkP3_body 2173351 502305914880 506219088271 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_127_163 : checkP3_body 2256409 521380823040 525565040689 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_127_167 : checkP3_body 2311781 534097428480 538462342301 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_127_173 : checkP3_body 2394839 553172336640 557808294719 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_127_179 : checkP3_body 2477897 572247244800 577154247137 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_127_181 : checkP3_body 2505583 578605547520 583602897943 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_127_191 : checkP3_body 2644013 610397061120 615846151973 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_127_193 : checkP3_body 2671699 616755363840 622294802779 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_127_197 : checkP3_body 2727071 629471969280 635192104391 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_127_199 : checkP3_body 2754757 635830272000 641640755197 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_127_211 : checkP3_body 2920873 673980088320 680332660033 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_127_223 : checkP3_body 3086989 712129904640 719024564869 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_127_227 : checkP3_body 3142361 724846510080 731921866481 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_127_229 : checkP3_body 3170047 731204812800 738370517287 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_127_233 : checkP3_body 3225419 743921418240 751267818899 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_127_239 : checkP3_body 3308477 762996326400 770613771317 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_127_241 : checkP3_body 3336163 769354629120 777062422123 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_127_251 : checkP3_body 3474593 801146142720 809305676153 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_127_257 : checkP3_body 3557651 820221050880 828651628571 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_127_263 : checkP3_body 3640709 839295959040 847997580989 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_109_127_269 : checkP3_body 3723767 858370867200 867343533407 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_109_127_271 : checkP3_body 3751453 864729169920 873792184213 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
private lemma ck3_109_127_277 : checkP3_body 3834511 883804078080 893138136631 (primesAll.filter (fun y => Nat.blt 277 y)) = true := by rfl
private lemma ck3_109_131_137 : checkP3_body 1956223 452432977920 455645417383 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_109_131_139 : checkP3_body 1984781 458989977600 462297175301 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_109_131_149 : checkP3_body 2127571 491774976000 495555964891 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_109_131_151 : checkP3_body 2156129 498331975680 502207722809 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_131_157 : checkP3_body 2241803 518002974720 522162996563 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_131_163 : checkP3_body 2327477 537673973760 542118270317 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_131_167 : checkP3_body 2384593 550787973120 555421786153 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_131_173 : checkP3_body 2470267 570458972160 575377059907 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_131_179 : checkP3_body 2555941 590129971200 595332333661 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_131_181 : checkP3_body 2584499 596686970880 601984091579 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_131_191 : checkP3_body 2727289 629471969280 635242881169 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_131_193 : checkP3_body 2755847 636028968960 641894639087 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_131_197 : checkP3_body 2812963 649142968320 655198154923 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_131_199 : checkP3_body 2841521 655699968000 661849912841 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_131_211 : checkP3_body 3012869 695041966080 701760460349 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_131_223 : checkP3_body 3184217 734383964160 741671007857 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_131_227 : checkP3_body 3241333 747497963520 754974523693 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_131_229 : checkP3_body 3269891 754054963200 761626281611 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_131_233 : checkP3_body 3327007 767168962560 774929797447 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_131_239 : checkP3_body 3412681 786839961600 794885071201 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_131_241 : checkP3_body 3441239 793396961280 801536829119 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_131_251 : checkP3_body 3584029 826181959680 834795618709 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_131_257 : checkP3_body 3669703 845852958720 854750892463 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_131_263 : checkP3_body 3755377 865523957760 874706166217 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_109_131_269 : checkP3_body 3841051 885194956800 894661439971 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_109_131_271 : checkP3_body 3869609 891751956480 901313197889 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
private lemma ck3_109_137_139 : checkP3_body 2075687 479853158400 483471091727 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_109_137_149 : checkP3_body 2225017 514128384000 518253184657 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_109_137_151 : checkP3_body 2254883 520983429120 525209603243 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_137_157 : checkP3_body 2344481 541548564480 546078859001 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_137_163 : checkP3_body 2434079 562113699840 566948114759 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_137_167 : checkP3_body 2493811 575823790080 580860951931 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_137_173 : checkP3_body 2583409 596388925440 601730207689 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_137_179 : checkP3_body 2673007 616954060800 622599463447 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_137_181 : checkP3_body 2702873 623809105920 629555882033 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_137_191 : checkP3_body 2852203 658084331520 664337974963 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_137_193 : checkP3_body 2882069 664939376640 671294393549 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_137_197 : checkP3_body 2941801 678649466880 685207230721 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_137_199 : checkP3_body 2971667 685504512000 692163649307 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_137_211 : checkP3_body 3150863 726634782720 733902160823 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_137_223 : checkP3_body 3330059 767765053440 775640672339 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_137_227 : checkP3_body 3389791 781475143680 789553509511 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_137_229 : checkP3_body 3419657 788330188800 796509928097 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_137_233 : checkP3_body 3479389 802040279040 810422765269 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_137_239 : checkP3_body 3568987 822605414400 831292021027 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_137_241 : checkP3_body 3598853 829460459520 838248439613 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_137_251 : checkP3_body 3748183 863735685120 873030532543 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_137_257 : checkP3_body 3837781 884300820480 893899788301 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_137_263 : checkP3_body 3927379 904865955840 914769044059 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_109_137_269 : checkP3_body 4016977 925431091200 935638299817 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_109_139_149 : checkP3_body 2257499 521579520000 525818924579 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_109_139_151 : checkP3_body 2287801 528533913600 532876896721 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_139_157 : checkP3_body 2378707 549397094400 554050813147 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_139_163 : checkP3_body 2469613 570260275200 575224729573 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_139_167 : checkP3_body 2530217 584169062400 589340673857 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_139_173 : checkP3_body 2621123 605032243200 610514590283 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_139_179 : checkP3_body 2712029 625895424000 631688506709 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_139_181 : checkP3_body 2742331 632849817600 638746478851 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_139_191 : checkP3_body 2893841 667621785600 674036339561 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_139_193 : checkP3_body 2924143 674576179200 681094311703 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_139_197 : checkP3_body 2984747 688484966400 695210255987 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_139_199 : checkP3_body 3015049 695439360000 702268228129 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_139_211 : checkP3_body 3196861 737165721600 744616060981 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_139_223 : checkP3_body 3378673 778892083200 786963893833 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_139_227 : checkP3_body 3439277 792800870400 801079838117 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_139_229 : checkP3_body 3469579 799755264000 808137810259 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_139_233 : checkP3_body 3530183 813664051200 822253754543 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_139_239 : checkP3_body 3621089 834527232000 843427670969 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_139_241 : checkP3_body 3651391 841481625600 850485643111 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_139_251 : checkP3_body 3802901 876253593600 885775503821 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_139_257 : checkP3_body 3893807 897116774400 906949420247 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_139_263 : checkP3_body 3984713 917979955200 928123336673 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_109_149_151 : checkP3_body 2452391 566286336000 571213364111 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_109_149_157 : checkP3_body 2549837 588639744000 593910583877 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_149_163 : checkP3_body 2647283 610993152000 616607803643 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_149_167 : checkP3_body 2712247 625895424000 631739283487 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_149_173 : checkP3_body 2809693 648248832000 654436503253 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_149_179 : checkP3_body 2907139 670602240000 677133723019 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_149_181 : checkP3_body 2939621 678053376000 684699462941 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_149_191 : checkP3_body 3102031 715309056000 722528162551 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_149_193 : checkP3_body 3134513 722760192000 730093902473 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_149_197 : checkP3_body 3199477 737662464000 745225382317 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_149_199 : checkP3_body 3231959 745113600000 752791122239 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_149_211 : checkP3_body 3426851 789820416000 798185561771 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_149_223 : checkP3_body 3621743 834527232000 843580001303 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_149_227 : checkP3_body 3686707 849429504000 858711481147 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_149_229 : checkP3_body 3719189 856880640000 866277221069 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_149_233 : checkP3_body 3784153 871782912000 881408700913 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_149_239 : checkP3_body 3881599 894136320000 904105920679 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_149_241 : checkP3_body 3914081 901587456000 911671660601 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_149_251 : checkP3_body 4076491 938843136000 949500360211 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_149_257 : checkP3_body 4173937 961196544000 972197579977 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_151_157 : checkP3_body 2584063 596488273920 601882538023 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_109_151_163 : checkP3_body 2682817 619139727360 624884418457 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_151_167 : checkP3_body 2748653 634240696320 640219005413 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_151_173 : checkP3_body 2847407 656892149760 663220885847 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_151_179 : checkP3_body 2946161 679543603200 686222766281 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_151_181 : checkP3_body 2979079 687094087680 693890059759 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_151_191 : checkP3_body 3143669 724846510080 732226527149 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_151_193 : checkP3_body 3176587 732396994560 739893820627 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_151_197 : checkP3_body 3242423 747497963520 755228407583 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_151_199 : checkP3_body 3275341 755048448000 762895701061 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_151_211 : checkP3_body 3472849 800351354880 808899461929 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_151_223 : checkP3_body 3670357 845654261760 854903222797 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_151_227 : checkP3_body 3736193 860755230720 870237809753 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_151_229 : checkP3_body 3769111 868305715200 877905103231 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_151_233 : checkP3_body 3834947 883406684160 893239690187 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_151_239 : checkP3_body 3933701 906058137600 916241570621 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_151_241 : checkP3_body 3966619 913608622080 923908864099 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_151_251 : checkP3_body 4131209 951361044480 962245331489 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_109_151_257 : checkP3_body 4229963 974012497920 985247211923 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_109_157_163 : checkP3_body 2789419 643579453440 649714262899 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_109_157_167 : checkP3_body 2857871 659276513280 665658171191 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_109_157_173 : checkP3_body 2960549 682822103040 689574033629 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_109_157_179 : checkP3_body 3063227 706367692800 713489896067 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_109_157_181 : checkP3_body 3097453 714216222720 721461850213 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_109_157_191 : checkP3_body 3268583 753458872320 761321620943 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_109_157_193 : checkP3_body 3302809 761307402240 769293575089 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_109_157_197 : checkP3_body 3371261 777004462080 785237483381 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_109_157_199 : checkP3_body 3405487 784852992000 793209437527 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_109_157_211 : checkP3_body 3610843 831944171520 841041162403 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_109_157_223 : checkP3_body 3816199 879035351040 888872887279 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_109_157_227 : checkP3_body 3884651 894732410880 904816795571 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_109_157_229 : checkP3_body 3918877 902580940800 912788749717 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_109_157_233 : checkP3_body 3987329 918278000640 928732658009 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_109_157_239 : checkP3_body 4090007 941823590400 952648520447 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_109_157_241 : checkP3_body 4124233 949672120320 960620474593 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_109_157_251 : checkP3_body 4295363 988914769920 1000480245323 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck_109_163 : checkP2_body 17767 4073287680 4138307407 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_109_167 : checkP2_body 18203 4172636160 4239860963 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_109_173 : checkP2_body 18857 4321658880 4392191297 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_109_179 : checkP2_body 19511 4470681600 4544521631 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_109_181 : checkP2_body 19729 4520355840 4595298409 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_109_191 : checkP2_body 20819 4768727040 4849182299 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_109_193 : checkP2_body 21037 4818401280 4899959077 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_109_197 : checkP2_body 21473 4917749760 5001512633 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_109_199 : checkP2_body 21691 4967424000 5052289411 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_109_211 : checkP2_body 22999 5265469440 5356950079 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck_109_223 : checkP2_body 24307 5563514880 5661610747 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_127_131 : checkP3_body 1879981 434907906048 437887054501 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
private lemma ck3_113_127_137 : checkP3_body 1966087 454676447232 457942950127 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_113_127_139 : checkP3_body 1994789 461265960960 464628248669 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_113_127_149 : checkP3_body 2138299 494213529600 498054741379 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_113_127_151 : checkP3_body 2167001 500803043328 504740039921 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_113_127_157 : checkP3_body 2253107 520571584512 524795935547 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_127_163 : checkP3_body 2339213 540340125696 544851831173 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_127_167 : checkP3_body 2396617 553519153152 558222428257 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_127_173 : checkP3_body 2482723 573287694336 578278323883 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_127_179 : checkP3_body 2568829 593056235520 598334219509 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_127_181 : checkP3_body 2597531 599645749248 605019518051 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_127_191 : checkP3_body 2741041 632593317888 638446010761 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_127_193 : checkP3_body 2769743 639182831616 645131309303 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_127_197 : checkP3_body 2827147 652361859072 658501906387 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_127_199 : checkP3_body 2855849 658951372800 665187204929 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_127_211 : checkP3_body 3028061 698488455168 705298996181 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_127_223 : checkP3_body 3200273 738025537536 745410787433 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_127_227 : checkP3_body 3257677 751204564992 758781384517 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_127_229 : checkP3_body 3286379 757794078720 765466683059 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_127_233 : checkP3_body 3343783 770973106176 778837280143 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_127_239 : checkP3_body 3429889 790741647360 798893175769 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_127_241 : checkP3_body 3458591 797331161088 805578474311 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_127_251 : checkP3_body 3602101 830278729728 839004967021 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_127_257 : checkP3_body 3688207 850047270912 859060862647 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_113_127_263 : checkP3_body 3774313 869815812096 879116758273 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_113_127_269 : checkP3_body 3860419 889584353280 899172653899 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_113_127_271 : checkP3_body 3889121 896173867008 905857952441 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
private lemma ck3_113_131_137 : checkP3_body 2028011 468885086208 472366350131 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_113_131_139 : checkP3_body 2057617 475680522240 479262209257 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_113_131_149 : checkP3_body 2205647 509657702400 513741504887 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_113_131_151 : checkP3_body 2235253 516453138432 520637364013 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_113_131_157 : checkP3_body 2324071 536839446528 541324941391 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_131_163 : checkP3_body 2412889 557225754624 562012518769 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_131_167 : checkP3_body 2472101 570816626688 575804237021 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_131_173 : checkP3_body 2560919 591202934784 596491814399 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_131_179 : checkP3_body 2649737 611589242880 617179391777 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_131_181 : checkP3_body 2679343 618384678912 624075250903 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_131_191 : checkP3_body 2827373 652361859072 658554546533 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_131_193 : checkP3_body 2856979 659157295104 665450405659 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_131_197 : checkP3_body 2916191 672748167168 679242123911 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_131_199 : checkP3_body 2945797 679543603200 686137983037 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_131_211 : checkP3_body 3123433 720316219392 727513137793 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_131_223 : checkP3_body 3301069 761088835584 768888292549 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_131_227 : checkP3_body 3360281 774679707648 782680010801 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_131_229 : checkP3_body 3389887 781475143680 789575869927 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_131_233 : checkP3_body 3449099 795066015744 803367588179 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_131_239 : checkP3_body 3537917 815452323840 824055165557 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_131_241 : checkP3_body 3567523 822247759872 830951024683 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_131_251 : checkP3_body 3715553 856224940032 865430320313 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_131_257 : checkP3_body 3804371 876611248128 886117897691 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_113_131_263 : checkP3_body 3893189 896997556224 906805475069 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_113_131_269 : checkP3_body 3982007 917383864320 927493052447 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
private lemma ck3_113_137_139 : checkP3_body 2151859 497302364160 501213150139 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_113_137_149 : checkP3_body 2306669 532823961600 537271650149 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_113_137_151 : checkP3_body 2337631 539928281088 544483350151 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_113_137_157 : checkP3_body 2430517 561241239552 566118450157 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_137_163 : checkP3_body 2523403 582554198016 587753550163 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_137_167 : checkP3_body 2585327 596762836992 602176950167 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_137_173 : checkP3_body 2678213 618075795456 623812050173 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_137_179 : checkP3_body 2771099 639388753920 645447150179 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_137_181 : checkP3_body 2802061 646493073408 652658850181 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_137_191 : checkP3_body 2956871 682014670848 688717350191 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_137_193 : checkP3_body 2987833 689118990336 695929050193 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_137_197 : checkP3_body 3049757 703327629312 710352450197 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_137_199 : checkP3_body 3080719 710431948800 717564150199 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_137_211 : checkP3_body 3266491 753057865728 760834350211 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_137_223 : checkP3_body 3452263 795683782656 804104550223 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_137_227 : checkP3_body 3514187 809892421632 818527950227 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_137_229 : checkP3_body 3545149 816996741120 825739650229 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_137_233 : checkP3_body 3607073 831205380096 840163050233 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_137_239 : checkP3_body 3699959 852518338560 861798150239 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_137_241 : checkP3_body 3730921 859622658048 869009850241 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_137_251 : checkP3_body 3885731 895144255488 905068350251 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_137_257 : checkP3_body 3978617 916457213952 926703450257 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_113_137_263 : checkP3_body 4071503 937770172416 948338550263 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
private lemma ck3_113_139_149 : checkP3_body 2340343 540546048000 545115031903 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_113_139_151 : checkP3_body 2371757 547753328640 552432012197 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_113_139_157 : checkP3_body 2465999 569375170560 574382953079 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_139_163 : checkP3_body 2560241 590997012480 596333893961 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_139_167 : checkP3_body 2623069 605411573760 610967854549 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_139_173 : checkP3_body 2717311 627033415680 632918795431 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_139_179 : checkP3_body 2811553 648655257600 654869736313 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_139_181 : checkP3_body 2842967 655862538240 662186716607 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_139_191 : checkP3_body 3000037 691898941440 698771618077 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_139_193 : checkP3_body 3031451 699106222080 706088598371 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_139_197 : checkP3_body 3094279 713520783360 720722558959 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_139_199 : checkP3_body 3125693 720728064000 728039539253 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_139_211 : checkP3_body 3314177 763971747840 771941421017 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_139_223 : checkP3_body 3502661 807215431680 815843302781 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_139_227 : checkP3_body 3565489 821629992960 830477263369 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_139_229 : checkP3_body 3596903 828837273600 837794243663 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_139_233 : checkP3_body 3659731 843251834880 852428204251 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_139_239 : checkP3_body 3753973 864873676800 874379145133 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_139_241 : checkP3_body 3785387 872080957440 881696125427 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_139_251 : checkP3_body 3942457 908117360640 918281026897 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_139_257 : checkP3_body 4036699 929739202560 940231967779 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
private lemma ck3_113_149_151 : checkP3_body 2542387 586878566400 592175322427 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_113_149_157 : checkP3_body 2643409 610044825600 615705467689 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_149_163 : checkP3_body 2744431 633211084800 639235612951 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_149_167 : checkP3_body 2811779 648655257600 654922376459 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_149_173 : checkP3_body 2912801 671821516800 678452521721 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_149_179 : checkP3_body 3013823 694987776000 701982666983 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_149_181 : checkP3_body 3047497 702709862400 709826048737 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_149_191 : checkP3_body 3215867 741320294400 749042957507 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_149_193 : checkP3_body 3249541 749042380800 756886339261 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_149_197 : checkP3_body 3316889 764486553600 772573102769 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_149_199 : checkP3_body 3350563 772208640000 780416484523 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_149_211 : checkP3_body 3552607 818541158400 827476775047 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_149_223 : checkP3_body 3754651 864873676800 874537065571 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_149_227 : checkP3_body 3821999 880317849600 890223829079 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_149_229 : checkP3_body 3855673 888039936000 898067210833 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_149_233 : checkP3_body 3923021 903484108800 913753974341 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_149_239 : checkP3_body 4024043 926650368000 937284119603 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_149_241 : checkP3_body 4057717 934372454400 945127501357 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_149_251 : checkP3_body 4226087 972982886400 984344410127 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_151_157 : checkP3_body 2678891 618178756608 623969970611 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_113_151_163 : checkP3_body 2781269 641653899264 647815956749 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_151_167 : checkP3_body 2849521 657303994368 663713280841 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_151_173 : checkP3_body 2951899 680779137024 687559266979 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_151_179 : checkP3_body 3054277 704254279680 711405253117 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_151_181 : checkP3_body 3088403 712079327232 719353915163 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_151_191 : checkP3_body 3259033 751204564992 759097225393 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_151_193 : checkP3_body 3293159 759029612544 767045887439 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_151_197 : checkP3_body 3361411 774679707648 782943211531 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_151_199 : checkP3_body 3395537 782504755200 790891873577 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_151_211 : checkP3_body 3600293 829455040512 838583845853 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_151_223 : checkP3_body 3805049 876405325824 886275818129 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_151_227 : checkP3_body 3873301 892055420928 902173142221 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_151_229 : checkP3_body 3907427 899880468480 910121804267 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_151_233 : checkP3_body 3975679 915530563584 926019128359 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_151_239 : checkP3_body 4078057 939005706240 949865114497 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_151_241 : checkP3_body 4112183 946830753792 957813776543 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_113_151_251 : checkP3_body 4282813 985955991552 997557086773 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_113_157_163 : checkP3_body 2891783 666982342656 673556988143 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_113_157_167 : checkP3_body 2962747 683250204672 690085993987 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_113_157_173 : checkP3_body 3069193 707651997696 714879502753 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_113_157_179 : checkP3_body 3175639 732053790720 739673011519 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_113_157_181 : checkP3_body 3211121 740187721728 747937514441 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_113_157_191 : checkP3_body 3388531 780857376768 789260029051 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_113_157_193 : checkP3_body 3424013 788991307776 797524531973 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_113_157_197 : checkP3_body 3494977 805259169792 814053537817 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_113_157_199 : checkP3_body 3530459 813393100800 822318040739 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_113_157_211 : checkP3_body 3743351 862196686848 871905058271 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_113_157_223 : checkP3_body 3956243 911000272896 921492075803 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_113_157_227 : checkP3_body 4027207 927268134912 938021081647 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_113_157_229 : checkP3_body 4062689 935402065920 946285584569 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_113_157_233 : checkP3_body 4133653 951669927936 962814590413 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_113_157_239 : checkP3_body 4240099 976071720960 987608099179 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_113_157_241 : checkP3_body 4275581 984205651968 995872602101 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck_113_163 : checkP2_body 18419 4221407232 4290171899 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_113_167 : checkP2_body 18871 4324368384 4395452191 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_113_173 : checkP2_body 19549 4478810112 4553372629 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_113_179 : checkP2_body 20227 4633251840 4711293067 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_113_181 : checkP2_body 20453 4684732416 4763933213 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_113_191 : checkP2_body 21583 4942135296 5027133943 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_113_193 : checkP2_body 21809 4993615872 5079774089 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_113_197 : checkP2_body 22261 5096577024 5185054381 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_113_199 : checkP2_body 22487 5148057600 5237694527 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_113_211 : checkP2_body 23843 5456941056 5553535403 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_127_131_137 : checkP3_body 2279269 526467465216 530889614749 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
private lemma ck3_127_131_139 : checkP3_body 2312543 534097428480 538639828103 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_127_131_149 : checkP3_body 2478913 572247244800 577390894873 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_127_131_151 : checkP3_body 2512187 579877208064 585141108227 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_127_131_157 : checkP3_body 2612009 602767097856 608391748289 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_127_131_163 : checkP3_body 2711831 625656987648 631642388351 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_127_131_167 : checkP3_body 2778379 640916914176 647142815059 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_127_131_173 : checkP3_body 2878201 663806803968 670393455121 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_127_131_179 : checkP3_body 2978023 686696693760 693644095183 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_127_131_181 : checkP3_body 3011297 694326657024 701394308537 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_127_131_191 : checkP3_body 3177667 732476473344 740145375307 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_127_131_193 : checkP3_body 3210941 740106436608 747895588661 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_127_131_197 : checkP3_body 3277489 755366363136 763396015369 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_127_131_199 : checkP3_body 3310763 762996326400 771146228723 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_127_131_211 : checkP3_body 3510407 808776105984 817647508847 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_127_131_223 : checkP3_body 3710051 854555885568 864148788971 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_127_131_227 : checkP3_body 3776599 869815812096 879649215679 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_127_131_229 : checkP3_body 3809873 877445775360 887399429033 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_127_131_233 : checkP3_body 3876421 892705701888 902899855741 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_127_131_239 : checkP3_body 3976243 915595591680 926150495803 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_127_131_241 : checkP3_body 4009517 923225554944 933900709157 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_127_131_251 : checkP3_body 4175887 961375371264 972651775927 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
private lemma ck3_127_137_139 : checkP3_body 2418461 558374584320 563310354581 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_127_137_149 : checkP3_body 2592451 598258483200 603836279371 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_127_137_151 : checkP3_body 2627249 606235262976 611941464329 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_127_137_157 : checkP3_body 2731643 630165602304 636257019203 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_127_137_163 : checkP3_body 2836037 654095941632 660572574077 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_127_137_167 : checkP3_body 2905633 670049501184 676782943993 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_127_137_173 : checkP3_body 3010027 693979840512 701098498867 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_127_137_179 : checkP3_body 3114421 717910179840 725414053741 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_127_137_181 : checkP3_body 3149219 725886959616 733519238699 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_127_137_191 : checkP3_body 3323209 765770858496 774045163489 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_127_137_193 : checkP3_body 3358007 773747638272 782150348447 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_127_137_197 : checkP3_body 3427603 789701197824 798360718363 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_127_137_199 : checkP3_body 3462401 797677977600 806465903321 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_127_137_211 : checkP3_body 3671189 845538656256 855097013069 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_127_137_223 : checkP3_body 3879977 893399334912 903728122817 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_127_137_227 : checkP3_body 3949573 909352894464 919938492733 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_127_137_229 : checkP3_body 3984371 917329674240 928043677691 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_127_137_233 : checkP3_body 4053967 933283233792 944254047607 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_127_137_239 : checkP3_body 4158361 957213573120 968569602481 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_127_137_241 : checkP3_body 4193159 965190352896 976674787439 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_127_139_149 : checkP3_body 2630297 606928896000 612651407537 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_127_139_151 : checkP3_body 2665603 615021281280 620874916363 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_127_139_157 : checkP3_body 2771521 639298437120 645545442841 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_127_139_163 : checkP3_body 2877439 663575592960 670215969319 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_127_139_167 : checkP3_body 2948051 679760363520 686662986971 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_127_139_173 : checkP3_body 3053969 704037519360 711333513449 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_127_139_179 : checkP3_body 3159887 728314675200 736004039927 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_127_139_181 : checkP3_body 3195193 736407060480 744227548753 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_127_139_191 : checkP3_body 3371723 776868986880 785345092883 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_127_139_193 : checkP3_body 3407029 784961372160 793568601709 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_127_139_197 : checkP3_body 3477641 801146142720 810015619361 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_127_139_199 : checkP3_body 3512947 809238528000 818239128187 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_127_139_211 : checkP3_body 3724783 857792839680 867580181143 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_127_139_223 : checkP3_body 3936619 906347151360 916921234099 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_127_139_227 : checkP3_body 4007231 922531921920 933368251751 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_127_139_229 : checkP3_body 4042537 930624307200 941591760577 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_127_139_233 : checkP3_body 4113149 946809077760 958038778229 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_127_139_239 : checkP3_body 4219067 971086233600 982709304707 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_127_139_241 : checkP3_body 4254373 979178618880 990932813533 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_127_149_151 : checkP3_body 2857373 658951372800 665542176533 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_127_149_157 : checkP3_body 2970911 684962611200 691987561031 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_127_149_163 : checkP3_body 3084449 710973849600 718432945529 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_127_149_167 : checkP3_body 3160141 728314675200 736063201861 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_127_149_173 : checkP3_body 3273679 754325913600 762508586359 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_127_149_179 : checkP3_body 3387217 780337152000 788953970857 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_127_149_181 : checkP3_body 3425063 789007564800 797769099023 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_127_149_191 : checkP3_body 3614293 832359628800 841844739853 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_127_149_193 : checkP3_body 3652139 841030041600 850659868019 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_127_149_197 : checkP3_body 3727831 858370867200 868290124351 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_127_149_199 : checkP3_body 3765677 867041280000 877105252517 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_127_149_211 : checkP3_body 3992753 919063756800 929996021513 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_127_149_223 : checkP3_body 4219829 971086233600 982886790509 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_127_149_227 : checkP3_body 4295521 988427059200 1000517046841 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_127_149_229 : checkP3_body 4333367 997097472000 1009332175007 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_127_149_233 : checkP3_body 4409059 1014438297600 1026962431339 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck_127_151 : checkP2_body 19177 4393009152 4466726017 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck_127_157 : checkP2_body 19939 4566417408 4644211819 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_127_163 : checkP2_body 20701 4739825664 4821697621 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_127_167 : checkP2_body 21209 4855431168 4940021489 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_127_173 : checkP2_body 21971 5028839424 5117507291 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_127_179 : checkP2_body 22733 5202247680 5294993093 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_127_181 : checkP2_body 22987 5260050432 5354155027 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_127_191 : checkP2_body 24257 5549064192 5649964697 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_127_193 : checkP2_body 24511 5606866944 5709126631 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_127_197 : checkP2_body 25019 5722472448 5827450499 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_127_199 : checkP2_body 25273 5780275200 5886612433 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_131_137_139 : checkP3_body 2494633 575823790080 581052412993 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
private lemma ck3_131_137_149 : checkP3_body 2674103 616954060800 622854744863 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_131_137_151 : checkP3_body 2709997 625180114944 631215211237 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_131_137_157 : checkP3_body 2817679 649858277376 656296610359 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_131_137_163 : checkP3_body 2925361 674536439808 681378009481 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_131_137_167 : checkP3_body 2997149 690988548096 698098942229 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_131_137_173 : checkP3_body 3104831 715666710528 723180341351 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_131_137_179 : checkP3_body 3212513 740344872960 748261740473 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_131_137_181 : checkP3_body 3248407 748570927104 756622206847 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_131_137_191 : checkP3_body 3427877 789701197824 798424538717 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_131_137_193 : checkP3_body 3463771 797927251968 806785005091 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_131_137_197 : checkP3_body 3535559 814379360256 823505937839 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_131_137_199 : checkP3_body 3571453 822605414400 831866404213 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_131_137_211 : checkP3_body 3786817 871961739264 882029202457 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_131_137_223 : checkP3_body 4002181 921318064128 932192000701 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_131_137_227 : checkP3_body 4073969 937770172416 948912933449 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_131_137_229 : checkP3_body 4109863 945996226560 957273399823 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_131_137_233 : checkP3_body 4181651 962448334848 973994332571 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_131_137_239 : checkP3_body 4289333 987126497280 999075731693 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_131_137_241 : checkP3_body 4325227 995352551424 1007436198067 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_131_139_149 : checkP3_body 2713141 625895424000 631947514861 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_131_139_151 : checkP3_body 2749559 634240696320 640430031839 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_131_139_157 : checkP3_body 2858813 659276513280 665877582773 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_131_139_163 : checkP3_body 2968067 684312330240 691325133707 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_131_139_167 : checkP3_body 3040903 701002874880 708290167663 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_131_139_173 : checkP3_body 3150157 726038691840 733737718597 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_131_139_179 : checkP3_body 3259411 751074508800 759185269531 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_131_139_181 : checkP3_body 3295829 759419781120 767667786509 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_131_139_191 : checkP3_body 3477919 801146142720 810080371399 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_131_139_193 : checkP3_body 3514337 809491415040 818562888377 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_131_139_197 : checkP3_body 3587173 826181959680 835527922333 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_131_139_199 : checkP3_body 3623591 834527232000 844010439311 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_131_139_211 : checkP3_body 3842099 884598865920 894905541179 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_131_139_223 : checkP3_body 4060607 934670499840 945800643047 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_131_139_227 : checkP3_body 4133443 951361044480 962765677003 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_131_139_229 : checkP3_body 4169861 959706316800 971248193981 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_131_139_233 : checkP3_body 4242697 976396861440 988213227937 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck3_131_139_239 : checkP3_body 4351951 1001432678400 1013660778871 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
private lemma ck3_131_139_241 : checkP3_body 4388369 1009777950720 1022143295849 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
private lemma ck3_131_149_151 : checkP3_body 2947369 679543603200 686504134849 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_131_149_157 : checkP3_body 3064483 706367692800 713782444843 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_131_149_163 : checkP3_body 3181597 733191782400 741060754837 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_131_149_167 : checkP3_body 3259673 751074508800 759246294833 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_131_149_173 : checkP3_body 3376787 777898598400 786524604827 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_131_149_179 : checkP3_body 3493901 804722688000 813802914821 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_131_149_181 : checkP3_body 3532939 813664051200 822895684819 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_131_149_191 : checkP3_body 3728129 858370867200 868359534809 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_131_149_193 : checkP3_body 3767167 867312230400 877452304807 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_131_149_197 : checkP3_body 3845243 885194956800 895637844803 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_131_149_199 : checkP3_body 3884281 894136320000 904730614801 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_131_149_211 : checkP3_body 4118509 947784499200 959287234789 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_131_149_223 : checkP3_body 4352737 1001432678400 1013843854777 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_131_149_227 : checkP3_body 4430813 1019315404800 1032029394773 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_131_149_229 : checkP3_body 4469851 1028256768000 1041122164771 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_131_149_233 : checkP3_body 4547927 1046139494400 1059307704767 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck_131_151 : checkP2_body 19781 4530290688 4607410301 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck_131_157 : checkP2_body 20567 4709117952 4790486207 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_131_163 : checkP2_body 21353 4887945216 4973562113 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_131_167 : checkP2_body 21877 5007163392 5095612717 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_131_173 : checkP2_body 22663 5185990656 5278688623 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_131_179 : checkP2_body 23449 5364817920 5461764529 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_131_181 : checkP2_body 23711 5424427008 5522789831 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_131_191 : checkP2_body 25021 5722472448 5827916341 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_131_193 : checkP2_body 25283 5782081536 5888941643 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_131_197 : checkP2_body 25807 5901299712 6010992247 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_131_199 : checkP2_body 26069 5960908800 6072017549 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_137_139_149 : checkP3_body 2837407 654345216000 660891675847 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck3_137_139_151 : checkP3_body 2875493 663069818880 669762705053 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck3_137_139_157 : checkP3_body 2989751 689243627520 696375792671 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck3_137_139_163 : checkP3_body 3104009 715417436160 722988880289 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck3_137_139_167 : checkP3_body 3180181 732866641920 740730938701 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck3_137_139_173 : checkP3_body 3294439 759040450560 767344026319 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck3_137_139_179 : checkP3_body 3408697 785214259200 793957113937 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck3_137_139_181 : checkP3_body 3446783 793938862080 802828143143 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck3_137_139_191 : checkP3_body 3637213 837561876480 847183289173 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck3_137_139_193 : checkP3_body 3675299 846286479360 856054318379 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck3_137_139_197 : checkP3_body 3751471 863735685120 873796376791 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck3_137_139_199 : checkP3_body 3789557 872460288000 882667405997 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck3_137_139_211 : checkP3_body 4018073 924807905280 935893581233 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
private lemma ck3_137_139_223 : checkP3_body 4246589 977155522560 989119756469 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
private lemma ck3_137_139_227 : checkP3_body 4322761 994604728320 1006861814881 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
private lemma ck3_137_139_229 : checkP3_body 4360847 1003329331200 1015732844087 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
private lemma ck3_137_139_233 : checkP3_body 4437019 1020778536960 1033474902499 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
private lemma ck_137_149 : checkP2_body 20413 4673894400 4754616373 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck_137_151 : checkP2_body 20687 4736212992 4818436727 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck_137_157 : checkP2_body 21509 4923168768 5009897789 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_137_163 : checkP2_body 22331 5110124544 5201358851 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_137_167 : checkP2_body 22879 5234761728 5328999559 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_137_173 : checkP2_body 23701 5421717504 5520460621 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_137_179 : checkP2_body 24523 5608673280 5711921683 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_137_181 : checkP2_body 24797 5670991872 5775742037 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_137_191 : checkP2_body 26167 5982584832 6094843807 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_137_193 : checkP2_body 26441 6044903424 6158664161 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_137_197 : checkP2_body 26989 6169540608 6286304869 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_137_199 : checkP2_body 27263 6231859200 6350125223 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_139_149 : checkP2_body 20711 4741632000 4824026831 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
private lemma ck_139_151 : checkP2_body 20989 4804853760 4888778869 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck_139_157 : checkP2_body 21823 4994519040 5083034983 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_139_163 : checkP2_body 22657 5184184320 5277291097 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_139_167 : checkP2_body 23213 5310627840 5406795173 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_139_173 : checkP2_body 24047 5500293120 5601051287 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_139_179 : checkP2_body 24881 5689958400 5795307401 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_139_181 : checkP2_body 25159 5753180160 5860059439 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_139_191 : checkP2_body 26549 6069288960 6183819629 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_139_193 : checkP2_body 26827 6132510720 6248571667 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_139_197 : checkP2_body 27383 6258954240 6378075743 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_139_199 : checkP2_body 27661 6322176000 6442827781 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_149_151 : checkP2_body 22499 5148057600 5240489579 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
private lemma ck_149_157 : checkP2_body 23393 5351270400 5448720953 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_149_163 : checkP2_body 24287 5554483200 5656952327 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_149_167 : checkP2_body 24883 5689958400 5795773243 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_149_173 : checkP2_body 25777 5893171200 6004004617 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_149_179 : checkP2_body 26671 6096384000 6212235991 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_149_181 : checkP2_body 26969 6164121600 6281646449 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_149_191 : checkP2_body 28459 6502809600 6628698739 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_149_193 : checkP2_body 28757 6570547200 6698109197 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_149_197 : checkP2_body 29353 6706022400 6836930113 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_149_199 : checkP2_body 29651 6773760000 6906340571 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_151_157 : checkP2_body 23707 5422620672 5521858147 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
private lemma ck_151_163 : checkP2_body 24613 5628542976 5732884573 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_151_167 : checkP2_body 25217 5765824512 5873568857 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_151_173 : checkP2_body 26123 5971746816 6084595283 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_151_179 : checkP2_body 27029 6177669120 6295621709 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_151_181 : checkP2_body 27331 6246309888 6365963851 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_151_191 : checkP2_body 28841 6589513728 6717674561 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_151_193 : checkP2_body 29143 6658154496 6788016703 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_151_197 : checkP2_body 29747 6795436032 6928700987 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_151_199 : checkP2_body 30049 6864076800 6999043129 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
private lemma ck_157_163 : checkP2_body 25591 5850722304 5960681311 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
private lemma ck_157_167 : checkP2_body 26219 5993422848 6106955699 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_157_173 : checkP2_body 27161 6207473664 6326367281 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_157_179 : checkP2_body 28103 6421524480 6545778863 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_157_181 : checkP2_body 28417 6492874752 6618916057 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_157_191 : checkP2_body 29987 6849626112 6984602027 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_157_193 : checkP2_body 30301 6920976384 7057739221 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_157_197 : checkP2_body 30929 7063676928 7204013609 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
private lemma ck_163_167 : checkP2_body 27221 6221021184 6340342541 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
private lemma ck_163_173 : checkP2_body 28199 6443200512 6568139279 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_163_179 : checkP2_body 29177 6665379840 6795936017 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_163_181 : checkP2_body 29503 6739439616 6871868263 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_163_191 : checkP2_body 31133 7109738496 7251529493 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_163_193 : checkP2_body 31459 7183798272 7327461739 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_167_173 : checkP2_body 28891 6600351744 6729320611 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
private lemma ck_167_179 : checkP2_body 29893 6827950080 6962707453 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_167_181 : checkP2_body 30227 6903816192 7040503067 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_167_191 : checkP2_body 31897 7283146752 7429481137 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_167_193 : checkP2_body 32231 7359012864 7507276751 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_173_179 : checkP2_body 30967 7071805440 7212864607 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
private lemma ck_173_181 : checkP2_body 31313 7150381056 7293455273 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_173_191 : checkP2_body 33043 7543259136 7696408603 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
private lemma ck_173_193 : checkP2_body 33389 7621834752 7776999269 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
private lemma ck_179_181 : checkP2_body 32399 7396945920 7546407479 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
private lemma ck_179_191 : checkP2_body 34189 7803371520 7963336069 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl

private lemma p1_le_max {p1 p2 p3 p4 p5 p6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hdio : 225792 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) :
    p1 ≤ 179 := by
  by_contra hgt
  have hb1 : 181 ≤ p1 := by
    have : p1 ≠ 180 := fun h => by subst h; norm_num at hp1
    omega
  have hb2 : 191 ≤ p2 := by
    have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2
  have hb3 : 193 ≤ p3 := by
    have : p3 ≠ 192 := fun h => by subst h; norm_num at hp3
    omega
  have hb4 : 197 ≤ p4 := by
    have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4
  have hb5 : 199 ≤ p5 := by
    have : p5 ≠ 198 := fun h => by subst h; norm_num at hp5
    omega
  have hb6 : 211 ≤ p6 := by
    have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p6 (by omega) (by omega) hp6
  have hcoef : 225792 * (56912202547200) ≤ 232921 * (55191348958099) := by norm_num
  have hm := abund_mono_6 (A := 225792) (B := 232921)
    (x1 := 181) (x2 := 191) (x3 := 193) (x4 := 197) (x5 := 199) (x6 := 211)
    (y1 := p1) (y2 := p2) (y3 := p3) (y4 := p4) (y5 := p5) (y6 := p6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb1 hb2 hb3 hb4 hb5 hb6 (by convert hcoef using 1)
  rw [hdio] at hm
  exact Nat.not_succ_le_self _ hm

private lemma kill_p1_109 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 109 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 109 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (109 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (109 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 109 * p2 → A2 = 225792 * ((109 + 1) * (p2 + 1)) → B2 = 232921 * (109 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((109 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (109 * p2) * p3 * p4 * p5 * p6) = 3493815 * (109 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((109 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (109 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (109 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 109 * p2 * p3 → A3 = 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 232921 * (109 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (109 * p2 * p3) * p4 * p5 * p6) = 3493815 * (109 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (109 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (109 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 223 := by
    by_contra hgt
    have hb2 : 227 ≤ p2 := by
      have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (110 * (227 + 1) * (227 + 3) * (227 + 5) * (227 + 7) * (227 + 9)) ≤
        232921 * (109 * 227 * (227 + 2) * (227 + 4) * (227 + 6) * (227 + 8)) := by norm_num
    have hb3 : 227 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 227 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 227 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 227 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 24837120) (B := 25388389)
      (x1 := 227) (x2 := 227 + 2) (x3 := 227 + 4) (x4 := 227 + 6) (x5 := 227 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (110 * (227 + 1) * (227 + 3) * (227 + 5) * (227 + 7) * (227 + 9)) := by ring
            _ ≤ 232921 * (109 * 227 * (227 + 2) * (227 + 4) * (227 + 6) * (227 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (109 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 24837120 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 25388389 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 223 ≤ 853))
    have hlt12 : 109 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 223) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 223) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 293 := by
      by_contra hgt
      have hb3 : 307 ≤ p3 := by
        have hnot : ∀ x, 294 ≤ x → x ≤ 306 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2831431680 * ((307 + 1) * (307 + 3) * (307 + 5) * (307 + 7)) ≤
          2868887957 * (307 * (307 + 2) * (307 + 4) * (307 + 6)) := by norm_num
      have hb4 : 307 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 307 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 307 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2831431680) (B := 2868887957)
        (x1 := 307) (x2 := 307 + 2) (x3 := 307 + 4) (x4 := 307 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 2831431680 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2868887957 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 293 ≤ 853))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 293) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 293) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 ∨ p3 = 277 ∨ p3 = 281 ∨ p3 = 283 ∨ p3 = 293 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_113_127 rfl rfl rfl
    · exact hkill3 ck3_109_113_131 rfl rfl rfl
    · exact hkill3 ck3_109_113_137 rfl rfl rfl
    · exact hkill3 ck3_109_113_139 rfl rfl rfl
    · exact hkill3 ck3_109_113_149 rfl rfl rfl
    · exact hkill3 ck3_109_113_151 rfl rfl rfl
    · exact hkill3 ck3_109_113_157 rfl rfl rfl
    · exact hkill3 ck3_109_113_163 rfl rfl rfl
    · exact hkill3 ck3_109_113_167 rfl rfl rfl
    · exact hkill3 ck3_109_113_173 rfl rfl rfl
    · exact hkill3 ck3_109_113_179 rfl rfl rfl
    · exact hkill3 ck3_109_113_181 rfl rfl rfl
    · exact hkill3 ck3_109_113_191 rfl rfl rfl
    · exact hkill3 ck3_109_113_193 rfl rfl rfl
    · exact hkill3 ck3_109_113_197 rfl rfl rfl
    · exact hkill3 ck3_109_113_199 rfl rfl rfl
    · exact hkill3 ck3_109_113_211 rfl rfl rfl
    · exact hkill3 ck3_109_113_223 rfl rfl rfl
    · exact hkill3 ck3_109_113_227 rfl rfl rfl
    · exact hkill3 ck3_109_113_229 rfl rfl rfl
    · exact hkill3 ck3_109_113_233 rfl rfl rfl
    · exact hkill3 ck3_109_113_239 rfl rfl rfl
    · exact hkill3 ck3_109_113_241 rfl rfl rfl
    · exact hkill3 ck3_109_113_251 rfl rfl rfl
    · exact hkill3 ck3_109_113_257 rfl rfl rfl
    · exact hkill3 ck3_109_113_263 rfl rfl rfl
    · exact hkill3 ck3_109_113_269 rfl rfl rfl
    · exact hkill3 ck3_109_113_271 rfl rfl rfl
    · exact hkill3 ck3_109_113_277 rfl rfl rfl
    · exact hkill3 ck3_109_113_281 rfl rfl rfl
    · exact hkill3 ck3_109_113_283 rfl rfl rfl
    · exact hkill3 ck3_109_113_293 rfl rfl rfl
  · have hp3_le : p3 ≤ 277 := by
      by_contra hgt
      have hb3 : 281 ≤ p3 := by
        have hnot : ∀ x, 278 ≤ x → x ≤ 280 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3179151360 * ((281 + 1) * (281 + 3) * (281 + 5) * (281 + 7)) ≤
          3224325403 * (281 * (281 + 2) * (281 + 4) * (281 + 6)) := by norm_num
      have hb4 : 281 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 281 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 281 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3179151360) (B := 3224325403)
        (x1 := 281) (x2 := 281 + 2) (x3 := 281 + 4) (x4 := 281 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3179151360 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3224325403 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 277 ≤ 853))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 277) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 277) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 ∨ p3 = 277 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_127_131 rfl rfl rfl
    · exact hkill3 ck3_109_127_137 rfl rfl rfl
    · exact hkill3 ck3_109_127_139 rfl rfl rfl
    · exact hkill3 ck3_109_127_149 rfl rfl rfl
    · exact hkill3 ck3_109_127_151 rfl rfl rfl
    · exact hkill3 ck3_109_127_157 rfl rfl rfl
    · exact hkill3 ck3_109_127_163 rfl rfl rfl
    · exact hkill3 ck3_109_127_167 rfl rfl rfl
    · exact hkill3 ck3_109_127_173 rfl rfl rfl
    · exact hkill3 ck3_109_127_179 rfl rfl rfl
    · exact hkill3 ck3_109_127_181 rfl rfl rfl
    · exact hkill3 ck3_109_127_191 rfl rfl rfl
    · exact hkill3 ck3_109_127_193 rfl rfl rfl
    · exact hkill3 ck3_109_127_197 rfl rfl rfl
    · exact hkill3 ck3_109_127_199 rfl rfl rfl
    · exact hkill3 ck3_109_127_211 rfl rfl rfl
    · exact hkill3 ck3_109_127_223 rfl rfl rfl
    · exact hkill3 ck3_109_127_227 rfl rfl rfl
    · exact hkill3 ck3_109_127_229 rfl rfl rfl
    · exact hkill3 ck3_109_127_233 rfl rfl rfl
    · exact hkill3 ck3_109_127_239 rfl rfl rfl
    · exact hkill3 ck3_109_127_241 rfl rfl rfl
    · exact hkill3 ck3_109_127_251 rfl rfl rfl
    · exact hkill3 ck3_109_127_257 rfl rfl rfl
    · exact hkill3 ck3_109_127_263 rfl rfl rfl
    · exact hkill3 ck3_109_127_269 rfl rfl rfl
    · exact hkill3 ck3_109_127_271 rfl rfl rfl
    · exact hkill3 ck3_109_127_277 rfl rfl rfl
  · have hp3_le : p3 ≤ 271 := by
      by_contra hgt
      have hb3 : 277 ≤ p3 := by
        have hnot : ∀ x, 272 ≤ x → x ≤ 276 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3278499840 * ((277 + 1) * (277 + 3) * (277 + 5) * (277 + 7)) ≤
          3325878959 * (277 * (277 + 2) * (277 + 4) * (277 + 6)) := by norm_num
      have hb4 : 277 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 277 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 277 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3278499840) (B := 3325878959)
        (x1 := 277) (x2 := 277 + 2) (x3 := 277 + 4) (x4 := 277 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3278499840 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3325878959 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 271 ≤ 853))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 271) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 271) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_131_137 rfl rfl rfl
    · exact hkill3 ck3_109_131_139 rfl rfl rfl
    · exact hkill3 ck3_109_131_149 rfl rfl rfl
    · exact hkill3 ck3_109_131_151 rfl rfl rfl
    · exact hkill3 ck3_109_131_157 rfl rfl rfl
    · exact hkill3 ck3_109_131_163 rfl rfl rfl
    · exact hkill3 ck3_109_131_167 rfl rfl rfl
    · exact hkill3 ck3_109_131_173 rfl rfl rfl
    · exact hkill3 ck3_109_131_179 rfl rfl rfl
    · exact hkill3 ck3_109_131_181 rfl rfl rfl
    · exact hkill3 ck3_109_131_191 rfl rfl rfl
    · exact hkill3 ck3_109_131_193 rfl rfl rfl
    · exact hkill3 ck3_109_131_197 rfl rfl rfl
    · exact hkill3 ck3_109_131_199 rfl rfl rfl
    · exact hkill3 ck3_109_131_211 rfl rfl rfl
    · exact hkill3 ck3_109_131_223 rfl rfl rfl
    · exact hkill3 ck3_109_131_227 rfl rfl rfl
    · exact hkill3 ck3_109_131_229 rfl rfl rfl
    · exact hkill3 ck3_109_131_233 rfl rfl rfl
    · exact hkill3 ck3_109_131_239 rfl rfl rfl
    · exact hkill3 ck3_109_131_241 rfl rfl rfl
    · exact hkill3 ck3_109_131_251 rfl rfl rfl
    · exact hkill3 ck3_109_131_257 rfl rfl rfl
    · exact hkill3 ck3_109_131_263 rfl rfl rfl
    · exact hkill3 ck3_109_131_269 rfl rfl rfl
    · exact hkill3 ck3_109_131_271 rfl rfl rfl
  · have hp3_le : p3 ≤ 269 := by
      by_contra hgt
      have hb3 : 271 ≤ p3 := by
        have hne : p3 ≠ 270 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3427522560 * ((271 + 1) * (271 + 3) * (271 + 5) * (271 + 7)) ≤
          3478209293 * (271 * (271 + 2) * (271 + 4) * (271 + 6)) := by norm_num
      have hb4 : 271 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 271 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 271 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3427522560) (B := 3478209293)
        (x1 := 271) (x2 := 271 + 2) (x3 := 271 + 4) (x4 := 271 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3427522560 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3478209293 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 269 ≤ 853))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 269) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 269) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_137_139 rfl rfl rfl
    · exact hkill3 ck3_109_137_149 rfl rfl rfl
    · exact hkill3 ck3_109_137_151 rfl rfl rfl
    · exact hkill3 ck3_109_137_157 rfl rfl rfl
    · exact hkill3 ck3_109_137_163 rfl rfl rfl
    · exact hkill3 ck3_109_137_167 rfl rfl rfl
    · exact hkill3 ck3_109_137_173 rfl rfl rfl
    · exact hkill3 ck3_109_137_179 rfl rfl rfl
    · exact hkill3 ck3_109_137_181 rfl rfl rfl
    · exact hkill3 ck3_109_137_191 rfl rfl rfl
    · exact hkill3 ck3_109_137_193 rfl rfl rfl
    · exact hkill3 ck3_109_137_197 rfl rfl rfl
    · exact hkill3 ck3_109_137_199 rfl rfl rfl
    · exact hkill3 ck3_109_137_211 rfl rfl rfl
    · exact hkill3 ck3_109_137_223 rfl rfl rfl
    · exact hkill3 ck3_109_137_227 rfl rfl rfl
    · exact hkill3 ck3_109_137_229 rfl rfl rfl
    · exact hkill3 ck3_109_137_233 rfl rfl rfl
    · exact hkill3 ck3_109_137_239 rfl rfl rfl
    · exact hkill3 ck3_109_137_241 rfl rfl rfl
    · exact hkill3 ck3_109_137_251 rfl rfl rfl
    · exact hkill3 ck3_109_137_257 rfl rfl rfl
    · exact hkill3 ck3_109_137_263 rfl rfl rfl
    · exact hkill3 ck3_109_137_269 rfl rfl rfl
  · have hp3_le : p3 ≤ 263 := by
      by_contra hgt
      have hb3 : 269 ≤ p3 := by
        have hnot : ∀ x, 264 ≤ x → x ≤ 268 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3477196800 * ((269 + 1) * (269 + 3) * (269 + 5) * (269 + 7)) ≤
          3528986071 * (269 * (269 + 2) * (269 + 4) * (269 + 6)) := by norm_num
      have hb4 : 269 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 269 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 269 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3477196800) (B := 3528986071)
        (x1 := 269) (x2 := 269 + 2) (x3 := 269 + 4) (x4 := 269 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 3477196800 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3528986071 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 263 ≤ 853))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 263) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 263) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_139_149 rfl rfl rfl
    · exact hkill3 ck3_109_139_151 rfl rfl rfl
    · exact hkill3 ck3_109_139_157 rfl rfl rfl
    · exact hkill3 ck3_109_139_163 rfl rfl rfl
    · exact hkill3 ck3_109_139_167 rfl rfl rfl
    · exact hkill3 ck3_109_139_173 rfl rfl rfl
    · exact hkill3 ck3_109_139_179 rfl rfl rfl
    · exact hkill3 ck3_109_139_181 rfl rfl rfl
    · exact hkill3 ck3_109_139_191 rfl rfl rfl
    · exact hkill3 ck3_109_139_193 rfl rfl rfl
    · exact hkill3 ck3_109_139_197 rfl rfl rfl
    · exact hkill3 ck3_109_139_199 rfl rfl rfl
    · exact hkill3 ck3_109_139_211 rfl rfl rfl
    · exact hkill3 ck3_109_139_223 rfl rfl rfl
    · exact hkill3 ck3_109_139_227 rfl rfl rfl
    · exact hkill3 ck3_109_139_229 rfl rfl rfl
    · exact hkill3 ck3_109_139_233 rfl rfl rfl
    · exact hkill3 ck3_109_139_239 rfl rfl rfl
    · exact hkill3 ck3_109_139_241 rfl rfl rfl
    · exact hkill3 ck3_109_139_251 rfl rfl rfl
    · exact hkill3 ck3_109_139_257 rfl rfl rfl
    · exact hkill3 ck3_109_139_263 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3725568000 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          3782869961 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3725568000) (B := 3782869961)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (149 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 149 * p3 * p4 * p5 * p6) := by
        calc _ = 3725568000 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3782869961 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 853))
      have hlt23 : 149 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 257) = [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_149_151 rfl rfl rfl
    · exact hkill3 ck3_109_149_157 rfl rfl rfl
    · exact hkill3 ck3_109_149_163 rfl rfl rfl
    · exact hkill3 ck3_109_149_167 rfl rfl rfl
    · exact hkill3 ck3_109_149_173 rfl rfl rfl
    · exact hkill3 ck3_109_149_179 rfl rfl rfl
    · exact hkill3 ck3_109_149_181 rfl rfl rfl
    · exact hkill3 ck3_109_149_191 rfl rfl rfl
    · exact hkill3 ck3_109_149_193 rfl rfl rfl
    · exact hkill3 ck3_109_149_197 rfl rfl rfl
    · exact hkill3 ck3_109_149_199 rfl rfl rfl
    · exact hkill3 ck3_109_149_211 rfl rfl rfl
    · exact hkill3 ck3_109_149_223 rfl rfl rfl
    · exact hkill3 ck3_109_149_227 rfl rfl rfl
    · exact hkill3 ck3_109_149_229 rfl rfl rfl
    · exact hkill3 ck3_109_149_233 rfl rfl rfl
    · exact hkill3 ck3_109_149_239 rfl rfl rfl
    · exact hkill3 ck3_109_149_241 rfl rfl rfl
    · exact hkill3 ck3_109_149_251 rfl rfl rfl
    · exact hkill3 ck3_109_149_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3775242240 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          3833646739 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3775242240) (B := 3833646739)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (151 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 151 * p3 * p4 * p5 * p6) := by
        calc _ = 3775242240 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3833646739 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 853))
      have hlt23 : 151 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 257) = [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_151_157 rfl rfl rfl
    · exact hkill3 ck3_109_151_163 rfl rfl rfl
    · exact hkill3 ck3_109_151_167 rfl rfl rfl
    · exact hkill3 ck3_109_151_173 rfl rfl rfl
    · exact hkill3 ck3_109_151_179 rfl rfl rfl
    · exact hkill3 ck3_109_151_181 rfl rfl rfl
    · exact hkill3 ck3_109_151_191 rfl rfl rfl
    · exact hkill3 ck3_109_151_193 rfl rfl rfl
    · exact hkill3 ck3_109_151_197 rfl rfl rfl
    · exact hkill3 ck3_109_151_199 rfl rfl rfl
    · exact hkill3 ck3_109_151_211 rfl rfl rfl
    · exact hkill3 ck3_109_151_223 rfl rfl rfl
    · exact hkill3 ck3_109_151_227 rfl rfl rfl
    · exact hkill3 ck3_109_151_229 rfl rfl rfl
    · exact hkill3 ck3_109_151_233 rfl rfl rfl
    · exact hkill3 ck3_109_151_239 rfl rfl rfl
    · exact hkill3 ck3_109_151_241 rfl rfl rfl
    · exact hkill3 ck3_109_151_251 rfl rfl rfl
    · exact hkill3 ck3_109_151_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3924264960 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3985977073 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3924264960) (B := 3985977073)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((109 + 1) * (157 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (109 * 157 * p3 * p4 * p5 * p6) := by
        calc _ = 3924264960 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3985977073 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 853))
      have hlt23 : 157 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 251) = [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_109_157_163 rfl rfl rfl
    · exact hkill3 ck3_109_157_167 rfl rfl rfl
    · exact hkill3 ck3_109_157_173 rfl rfl rfl
    · exact hkill3 ck3_109_157_179 rfl rfl rfl
    · exact hkill3 ck3_109_157_181 rfl rfl rfl
    · exact hkill3 ck3_109_157_191 rfl rfl rfl
    · exact hkill3 ck3_109_157_193 rfl rfl rfl
    · exact hkill3 ck3_109_157_197 rfl rfl rfl
    · exact hkill3 ck3_109_157_199 rfl rfl rfl
    · exact hkill3 ck3_109_157_211 rfl rfl rfl
    · exact hkill3 ck3_109_157_223 rfl rfl rfl
    · exact hkill3 ck3_109_157_227 rfl rfl rfl
    · exact hkill3 ck3_109_157_229 rfl rfl rfl
    · exact hkill3 ck3_109_157_233 rfl rfl rfl
    · exact hkill3 ck3_109_157_239 rfl rfl rfl
    · exact hkill3 ck3_109_157_241 rfl rfl rfl
    · exact hkill3 ck3_109_157_251 rfl rfl rfl
  · exact hkill2 ck_109_163 rfl rfl rfl
  · exact hkill2 ck_109_167 rfl rfl rfl
  · exact hkill2 ck_109_173 rfl rfl rfl
  · exact hkill2 ck_109_179 rfl rfl rfl
  · exact hkill2 ck_109_181 rfl rfl rfl
  · exact hkill2 ck_109_191 rfl rfl rfl
  · exact hkill2 ck_109_193 rfl rfl rfl
  · exact hkill2 ck_109_197 rfl rfl rfl
  · exact hkill2 ck_109_199 rfl rfl rfl
  · exact hkill2 ck_109_211 rfl rfl rfl
  · exact hkill2 ck_109_223 rfl rfl rfl

private lemma kill_p1_113 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 113 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 113 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (113 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (113 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 113 * p2 → A2 = 225792 * ((113 + 1) * (p2 + 1)) → B2 = 232921 * (113 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((113 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (113 * p2) * p3 * p4 * p5 * p6) = 3493815 * (113 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((113 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (113 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (113 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 113 * p2 * p3 → A3 = 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 232921 * (113 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (113 * p2 * p3) * p4 * p5 * p6) = 3493815 * (113 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (113 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (113 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 211 := by
    by_contra hgt
    have hb2 : 223 ≤ p2 := by
      have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (114 * (223 + 1) * (223 + 3) * (223 + 5) * (223 + 7) * (223 + 9)) ≤
        232921 * (113 * 223 * (223 + 2) * (223 + 4) * (223 + 6) * (223 + 8)) := by norm_num
    have hb3 : 223 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 223 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 223 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 223 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 25740288) (B := 26320073)
      (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6) (x5 := 223 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (114 * (223 + 1) * (223 + 3) * (223 + 5) * (223 + 7) * (223 + 9)) := by ring
            _ ≤ 232921 * (113 * 223 * (223 + 2) * (223 + 4) * (223 + 6) * (223 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (113 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 25740288 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 26320073 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 211 ≤ 853))
    have hlt12 : 113 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 211) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 211) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 271 := by
      by_contra hgt
      have hb3 : 277 ≤ p3 := by
        have hnot : ∀ x, 272 ≤ x → x ≤ 276 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3294756864 * ((277 + 1) * (277 + 3) * (277 + 5) * (277 + 7)) ≤
          3342649271 * (277 * (277 + 2) * (277 + 4) * (277 + 6)) := by norm_num
      have hb4 : 277 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 277 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 277 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3294756864) (B := 3342649271)
        (x1 := 277) (x2 := 277 + 2) (x3 := 277 + 4) (x4 := 277 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3294756864 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3342649271 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 271 ≤ 853))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 271) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 271) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_127_131 rfl rfl rfl
    · exact hkill3 ck3_113_127_137 rfl rfl rfl
    · exact hkill3 ck3_113_127_139 rfl rfl rfl
    · exact hkill3 ck3_113_127_149 rfl rfl rfl
    · exact hkill3 ck3_113_127_151 rfl rfl rfl
    · exact hkill3 ck3_113_127_157 rfl rfl rfl
    · exact hkill3 ck3_113_127_163 rfl rfl rfl
    · exact hkill3 ck3_113_127_167 rfl rfl rfl
    · exact hkill3 ck3_113_127_173 rfl rfl rfl
    · exact hkill3 ck3_113_127_179 rfl rfl rfl
    · exact hkill3 ck3_113_127_181 rfl rfl rfl
    · exact hkill3 ck3_113_127_191 rfl rfl rfl
    · exact hkill3 ck3_113_127_193 rfl rfl rfl
    · exact hkill3 ck3_113_127_197 rfl rfl rfl
    · exact hkill3 ck3_113_127_199 rfl rfl rfl
    · exact hkill3 ck3_113_127_211 rfl rfl rfl
    · exact hkill3 ck3_113_127_223 rfl rfl rfl
    · exact hkill3 ck3_113_127_227 rfl rfl rfl
    · exact hkill3 ck3_113_127_229 rfl rfl rfl
    · exact hkill3 ck3_113_127_233 rfl rfl rfl
    · exact hkill3 ck3_113_127_239 rfl rfl rfl
    · exact hkill3 ck3_113_127_241 rfl rfl rfl
    · exact hkill3 ck3_113_127_251 rfl rfl rfl
    · exact hkill3 ck3_113_127_257 rfl rfl rfl
    · exact hkill3 ck3_113_127_263 rfl rfl rfl
    · exact hkill3 ck3_113_127_269 rfl rfl rfl
    · exact hkill3 ck3_113_127_271 rfl rfl rfl
  · have hp3_le : p3 ≤ 269 := by
      by_contra hgt
      have hb3 : 271 ≤ p3 := by
        have hne : p3 ≠ 270 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3397718016 * ((271 + 1) * (271 + 3) * (271 + 5) * (271 + 7)) ≤
          3447929563 * (271 * (271 + 2) * (271 + 4) * (271 + 6)) := by norm_num
      have hb4 : 271 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 271 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 271 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3397718016) (B := 3447929563)
        (x1 := 271) (x2 := 271 + 2) (x3 := 271 + 4) (x4 := 271 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3397718016 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3447929563 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 269 ≤ 853))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 269) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 269) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_131_137 rfl rfl rfl
    · exact hkill3 ck3_113_131_139 rfl rfl rfl
    · exact hkill3 ck3_113_131_149 rfl rfl rfl
    · exact hkill3 ck3_113_131_151 rfl rfl rfl
    · exact hkill3 ck3_113_131_157 rfl rfl rfl
    · exact hkill3 ck3_113_131_163 rfl rfl rfl
    · exact hkill3 ck3_113_131_167 rfl rfl rfl
    · exact hkill3 ck3_113_131_173 rfl rfl rfl
    · exact hkill3 ck3_113_131_179 rfl rfl rfl
    · exact hkill3 ck3_113_131_181 rfl rfl rfl
    · exact hkill3 ck3_113_131_191 rfl rfl rfl
    · exact hkill3 ck3_113_131_193 rfl rfl rfl
    · exact hkill3 ck3_113_131_197 rfl rfl rfl
    · exact hkill3 ck3_113_131_199 rfl rfl rfl
    · exact hkill3 ck3_113_131_211 rfl rfl rfl
    · exact hkill3 ck3_113_131_223 rfl rfl rfl
    · exact hkill3 ck3_113_131_227 rfl rfl rfl
    · exact hkill3 ck3_113_131_229 rfl rfl rfl
    · exact hkill3 ck3_113_131_233 rfl rfl rfl
    · exact hkill3 ck3_113_131_239 rfl rfl rfl
    · exact hkill3 ck3_113_131_241 rfl rfl rfl
    · exact hkill3 ck3_113_131_251 rfl rfl rfl
    · exact hkill3 ck3_113_131_257 rfl rfl rfl
    · exact hkill3 ck3_113_131_263 rfl rfl rfl
    · exact hkill3 ck3_113_131_269 rfl rfl rfl
  · have hp3_le : p3 ≤ 263 := by
      by_contra hgt
      have hb3 : 269 ≤ p3 := by
        have hnot : ∀ x, 264 ≤ x → x ≤ 268 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3552159744 * ((269 + 1) * (269 + 3) * (269 + 5) * (269 + 7)) ≤
          3605850001 * (269 * (269 + 2) * (269 + 4) * (269 + 6)) := by norm_num
      have hb4 : 269 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 269 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 269 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3552159744) (B := 3605850001)
        (x1 := 269) (x2 := 269 + 2) (x3 := 269 + 4) (x4 := 269 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3552159744 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3605850001 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 263 ≤ 853))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 263) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 263) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_137_139 rfl rfl rfl
    · exact hkill3 ck3_113_137_149 rfl rfl rfl
    · exact hkill3 ck3_113_137_151 rfl rfl rfl
    · exact hkill3 ck3_113_137_157 rfl rfl rfl
    · exact hkill3 ck3_113_137_163 rfl rfl rfl
    · exact hkill3 ck3_113_137_167 rfl rfl rfl
    · exact hkill3 ck3_113_137_173 rfl rfl rfl
    · exact hkill3 ck3_113_137_179 rfl rfl rfl
    · exact hkill3 ck3_113_137_181 rfl rfl rfl
    · exact hkill3 ck3_113_137_191 rfl rfl rfl
    · exact hkill3 ck3_113_137_193 rfl rfl rfl
    · exact hkill3 ck3_113_137_197 rfl rfl rfl
    · exact hkill3 ck3_113_137_199 rfl rfl rfl
    · exact hkill3 ck3_113_137_211 rfl rfl rfl
    · exact hkill3 ck3_113_137_223 rfl rfl rfl
    · exact hkill3 ck3_113_137_227 rfl rfl rfl
    · exact hkill3 ck3_113_137_229 rfl rfl rfl
    · exact hkill3 ck3_113_137_233 rfl rfl rfl
    · exact hkill3 ck3_113_137_239 rfl rfl rfl
    · exact hkill3 ck3_113_137_241 rfl rfl rfl
    · exact hkill3 ck3_113_137_251 rfl rfl rfl
    · exact hkill3 ck3_113_137_257 rfl rfl rfl
    · exact hkill3 ck3_113_137_263 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3603640320 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          3658490147 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3603640320) (B := 3658490147)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 3603640320 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3658490147 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 853))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 257) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_139_149 rfl rfl rfl
    · exact hkill3 ck3_113_139_151 rfl rfl rfl
    · exact hkill3 ck3_113_139_157 rfl rfl rfl
    · exact hkill3 ck3_113_139_163 rfl rfl rfl
    · exact hkill3 ck3_113_139_167 rfl rfl rfl
    · exact hkill3 ck3_113_139_173 rfl rfl rfl
    · exact hkill3 ck3_113_139_179 rfl rfl rfl
    · exact hkill3 ck3_113_139_181 rfl rfl rfl
    · exact hkill3 ck3_113_139_191 rfl rfl rfl
    · exact hkill3 ck3_113_139_193 rfl rfl rfl
    · exact hkill3 ck3_113_139_197 rfl rfl rfl
    · exact hkill3 ck3_113_139_199 rfl rfl rfl
    · exact hkill3 ck3_113_139_211 rfl rfl rfl
    · exact hkill3 ck3_113_139_223 rfl rfl rfl
    · exact hkill3 ck3_113_139_227 rfl rfl rfl
    · exact hkill3 ck3_113_139_229 rfl rfl rfl
    · exact hkill3 ck3_113_139_233 rfl rfl rfl
    · exact hkill3 ck3_113_139_239 rfl rfl rfl
    · exact hkill3 ck3_113_139_241 rfl rfl rfl
    · exact hkill3 ck3_113_139_251 rfl rfl rfl
    · exact hkill3 ck3_113_139_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3861043200 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3921690877 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3861043200) (B := 3921690877)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (149 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 149 * p3 * p4 * p5 * p6) := by
        calc _ = 3861043200 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3921690877 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 853))
      have hlt23 : 149 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 251) = [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_149_151 rfl rfl rfl
    · exact hkill3 ck3_113_149_157 rfl rfl rfl
    · exact hkill3 ck3_113_149_163 rfl rfl rfl
    · exact hkill3 ck3_113_149_167 rfl rfl rfl
    · exact hkill3 ck3_113_149_173 rfl rfl rfl
    · exact hkill3 ck3_113_149_179 rfl rfl rfl
    · exact hkill3 ck3_113_149_181 rfl rfl rfl
    · exact hkill3 ck3_113_149_191 rfl rfl rfl
    · exact hkill3 ck3_113_149_193 rfl rfl rfl
    · exact hkill3 ck3_113_149_197 rfl rfl rfl
    · exact hkill3 ck3_113_149_199 rfl rfl rfl
    · exact hkill3 ck3_113_149_211 rfl rfl rfl
    · exact hkill3 ck3_113_149_223 rfl rfl rfl
    · exact hkill3 ck3_113_149_227 rfl rfl rfl
    · exact hkill3 ck3_113_149_229 rfl rfl rfl
    · exact hkill3 ck3_113_149_233 rfl rfl rfl
    · exact hkill3 ck3_113_149_239 rfl rfl rfl
    · exact hkill3 ck3_113_149_241 rfl rfl rfl
    · exact hkill3 ck3_113_149_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3912523776 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3974331023 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3912523776) (B := 3974331023)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (151 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 151 * p3 * p4 * p5 * p6) := by
        calc _ = 3912523776 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3974331023 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 853))
      have hlt23 : 151 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 251) = [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_151_157 rfl rfl rfl
    · exact hkill3 ck3_113_151_163 rfl rfl rfl
    · exact hkill3 ck3_113_151_167 rfl rfl rfl
    · exact hkill3 ck3_113_151_173 rfl rfl rfl
    · exact hkill3 ck3_113_151_179 rfl rfl rfl
    · exact hkill3 ck3_113_151_181 rfl rfl rfl
    · exact hkill3 ck3_113_151_191 rfl rfl rfl
    · exact hkill3 ck3_113_151_193 rfl rfl rfl
    · exact hkill3 ck3_113_151_197 rfl rfl rfl
    · exact hkill3 ck3_113_151_199 rfl rfl rfl
    · exact hkill3 ck3_113_151_211 rfl rfl rfl
    · exact hkill3 ck3_113_151_223 rfl rfl rfl
    · exact hkill3 ck3_113_151_227 rfl rfl rfl
    · exact hkill3 ck3_113_151_229 rfl rfl rfl
    · exact hkill3 ck3_113_151_233 rfl rfl rfl
    · exact hkill3 ck3_113_151_239 rfl rfl rfl
    · exact hkill3 ck3_113_151_241 rfl rfl rfl
    · exact hkill3 ck3_113_151_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4066965504 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          4132251461 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4066965504) (B := 4132251461)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((113 + 1) * (157 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (113 * 157 * p3 * p4 * p5 * p6) := by
        calc _ = 4066965504 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4132251461 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 853))
      have hlt23 : 157 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 241) = [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_113_157_163 rfl rfl rfl
    · exact hkill3 ck3_113_157_167 rfl rfl rfl
    · exact hkill3 ck3_113_157_173 rfl rfl rfl
    · exact hkill3 ck3_113_157_179 rfl rfl rfl
    · exact hkill3 ck3_113_157_181 rfl rfl rfl
    · exact hkill3 ck3_113_157_191 rfl rfl rfl
    · exact hkill3 ck3_113_157_193 rfl rfl rfl
    · exact hkill3 ck3_113_157_197 rfl rfl rfl
    · exact hkill3 ck3_113_157_199 rfl rfl rfl
    · exact hkill3 ck3_113_157_211 rfl rfl rfl
    · exact hkill3 ck3_113_157_223 rfl rfl rfl
    · exact hkill3 ck3_113_157_227 rfl rfl rfl
    · exact hkill3 ck3_113_157_229 rfl rfl rfl
    · exact hkill3 ck3_113_157_233 rfl rfl rfl
    · exact hkill3 ck3_113_157_239 rfl rfl rfl
    · exact hkill3 ck3_113_157_241 rfl rfl rfl
  · exact hkill2 ck_113_163 rfl rfl rfl
  · exact hkill2 ck_113_167 rfl rfl rfl
  · exact hkill2 ck_113_173 rfl rfl rfl
  · exact hkill2 ck_113_179 rfl rfl rfl
  · exact hkill2 ck_113_181 rfl rfl rfl
  · exact hkill2 ck_113_191 rfl rfl rfl
  · exact hkill2 ck_113_193 rfl rfl rfl
  · exact hkill2 ck_113_197 rfl rfl rfl
  · exact hkill2 ck_113_199 rfl rfl rfl
  · exact hkill2 ck_113_211 rfl rfl rfl

private lemma kill_p1_127 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 127 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 127 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (127 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (127 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 127 * p2 → A2 = 225792 * ((127 + 1) * (p2 + 1)) → B2 = 232921 * (127 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((127 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (127 * p2) * p3 * p4 * p5 * p6) = 3493815 * (127 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((127 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (127 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (127 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 127 * p2 * p3 → A3 = 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 232921 * (127 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (127 * p2 * p3) * p4 * p5 * p6) = 3493815 * (127 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (127 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (127 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (128 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (127 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 28901376) (B := 29580967)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (128 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (127 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (127 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 28901376 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 29580967 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 127 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 199) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3814981632 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3875106677 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3814981632) (B := 3875106677)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((127 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (127 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3814981632 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3875106677 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 853))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 251) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_127_131_137 rfl rfl rfl
    · exact hkill3 ck3_127_131_139 rfl rfl rfl
    · exact hkill3 ck3_127_131_149 rfl rfl rfl
    · exact hkill3 ck3_127_131_151 rfl rfl rfl
    · exact hkill3 ck3_127_131_157 rfl rfl rfl
    · exact hkill3 ck3_127_131_163 rfl rfl rfl
    · exact hkill3 ck3_127_131_167 rfl rfl rfl
    · exact hkill3 ck3_127_131_173 rfl rfl rfl
    · exact hkill3 ck3_127_131_179 rfl rfl rfl
    · exact hkill3 ck3_127_131_181 rfl rfl rfl
    · exact hkill3 ck3_127_131_191 rfl rfl rfl
    · exact hkill3 ck3_127_131_193 rfl rfl rfl
    · exact hkill3 ck3_127_131_197 rfl rfl rfl
    · exact hkill3 ck3_127_131_199 rfl rfl rfl
    · exact hkill3 ck3_127_131_211 rfl rfl rfl
    · exact hkill3 ck3_127_131_223 rfl rfl rfl
    · exact hkill3 ck3_127_131_227 rfl rfl rfl
    · exact hkill3 ck3_127_131_229 rfl rfl rfl
    · exact hkill3 ck3_127_131_233 rfl rfl rfl
    · exact hkill3 ck3_127_131_239 rfl rfl rfl
    · exact hkill3 ck3_127_131_241 rfl rfl rfl
    · exact hkill3 ck3_127_131_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3988389888 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          4052592479 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3988389888) (B := 4052592479)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((127 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (127 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3988389888 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4052592479 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 853))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 241) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_127_137_139 rfl rfl rfl
    · exact hkill3 ck3_127_137_149 rfl rfl rfl
    · exact hkill3 ck3_127_137_151 rfl rfl rfl
    · exact hkill3 ck3_127_137_157 rfl rfl rfl
    · exact hkill3 ck3_127_137_163 rfl rfl rfl
    · exact hkill3 ck3_127_137_167 rfl rfl rfl
    · exact hkill3 ck3_127_137_173 rfl rfl rfl
    · exact hkill3 ck3_127_137_179 rfl rfl rfl
    · exact hkill3 ck3_127_137_181 rfl rfl rfl
    · exact hkill3 ck3_127_137_191 rfl rfl rfl
    · exact hkill3 ck3_127_137_193 rfl rfl rfl
    · exact hkill3 ck3_127_137_197 rfl rfl rfl
    · exact hkill3 ck3_127_137_199 rfl rfl rfl
    · exact hkill3 ck3_127_137_211 rfl rfl rfl
    · exact hkill3 ck3_127_137_223 rfl rfl rfl
    · exact hkill3 ck3_127_137_227 rfl rfl rfl
    · exact hkill3 ck3_127_137_229 rfl rfl rfl
    · exact hkill3 ck3_127_137_233 rfl rfl rfl
    · exact hkill3 ck3_127_137_239 rfl rfl rfl
    · exact hkill3 ck3_127_137_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4046192640 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          4111754413 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4046192640) (B := 4111754413)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((127 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (127 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 4046192640 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4111754413 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 853))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 241) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_127_139_149 rfl rfl rfl
    · exact hkill3 ck3_127_139_151 rfl rfl rfl
    · exact hkill3 ck3_127_139_157 rfl rfl rfl
    · exact hkill3 ck3_127_139_163 rfl rfl rfl
    · exact hkill3 ck3_127_139_167 rfl rfl rfl
    · exact hkill3 ck3_127_139_173 rfl rfl rfl
    · exact hkill3 ck3_127_139_179 rfl rfl rfl
    · exact hkill3 ck3_127_139_181 rfl rfl rfl
    · exact hkill3 ck3_127_139_191 rfl rfl rfl
    · exact hkill3 ck3_127_139_193 rfl rfl rfl
    · exact hkill3 ck3_127_139_197 rfl rfl rfl
    · exact hkill3 ck3_127_139_199 rfl rfl rfl
    · exact hkill3 ck3_127_139_211 rfl rfl rfl
    · exact hkill3 ck3_127_139_223 rfl rfl rfl
    · exact hkill3 ck3_127_139_227 rfl rfl rfl
    · exact hkill3 ck3_127_139_229 rfl rfl rfl
    · exact hkill3 ck3_127_139_233 rfl rfl rfl
    · exact hkill3 ck3_127_139_239 rfl rfl rfl
    · exact hkill3 ck3_127_139_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4335206400 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          4407564083 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4335206400) (B := 4407564083)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((127 + 1) * (149 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (127 * 149 * p3 * p4 * p5 * p6) := by
        calc _ = 4335206400 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4407564083 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 853))
      have hlt23 : 149 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 233) = [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_127_149_151 rfl rfl rfl
    · exact hkill3 ck3_127_149_157 rfl rfl rfl
    · exact hkill3 ck3_127_149_163 rfl rfl rfl
    · exact hkill3 ck3_127_149_167 rfl rfl rfl
    · exact hkill3 ck3_127_149_173 rfl rfl rfl
    · exact hkill3 ck3_127_149_179 rfl rfl rfl
    · exact hkill3 ck3_127_149_181 rfl rfl rfl
    · exact hkill3 ck3_127_149_191 rfl rfl rfl
    · exact hkill3 ck3_127_149_193 rfl rfl rfl
    · exact hkill3 ck3_127_149_197 rfl rfl rfl
    · exact hkill3 ck3_127_149_199 rfl rfl rfl
    · exact hkill3 ck3_127_149_211 rfl rfl rfl
    · exact hkill3 ck3_127_149_223 rfl rfl rfl
    · exact hkill3 ck3_127_149_227 rfl rfl rfl
    · exact hkill3 ck3_127_149_229 rfl rfl rfl
    · exact hkill3 ck3_127_149_233 rfl rfl rfl
  · exact hkill2 ck_127_151 rfl rfl rfl
  · exact hkill2 ck_127_157 rfl rfl rfl
  · exact hkill2 ck_127_163 rfl rfl rfl
  · exact hkill2 ck_127_167 rfl rfl rfl
  · exact hkill2 ck_127_173 rfl rfl rfl
  · exact hkill2 ck_127_179 rfl rfl rfl
  · exact hkill2 ck_127_181 rfl rfl rfl
  · exact hkill2 ck_127_191 rfl rfl rfl
  · exact hkill2 ck_127_193 rfl rfl rfl
  · exact hkill2 ck_127_197 rfl rfl rfl
  · exact hkill2 ck_127_199 rfl rfl rfl

private lemma kill_p1_131 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 131 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 131 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (131 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (131 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 131 * p2 → A2 = 225792 * ((131 + 1) * (p2 + 1)) → B2 = 232921 * (131 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((131 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (131 * p2) * p3 * p4 * p5 * p6) = 3493815 * (131 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((131 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (131 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (131 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 131 * p2 * p3 → A3 = 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 232921 * (131 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (131 * p2 * p3) * p4 * p5 * p6) = 3493815 * (131 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (131 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (131 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (132 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (131 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 29804544) (B := 30512651)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (132 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (131 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (131 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 29804544 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 30512651 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 131 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 199) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4113027072 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          4180233187 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4113027072) (B := 4180233187)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((131 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (131 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 4113027072 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4180233187 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 853))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 241) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_131_137_139 rfl rfl rfl
    · exact hkill3 ck3_131_137_149 rfl rfl rfl
    · exact hkill3 ck3_131_137_151 rfl rfl rfl
    · exact hkill3 ck3_131_137_157 rfl rfl rfl
    · exact hkill3 ck3_131_137_163 rfl rfl rfl
    · exact hkill3 ck3_131_137_167 rfl rfl rfl
    · exact hkill3 ck3_131_137_173 rfl rfl rfl
    · exact hkill3 ck3_131_137_179 rfl rfl rfl
    · exact hkill3 ck3_131_137_181 rfl rfl rfl
    · exact hkill3 ck3_131_137_191 rfl rfl rfl
    · exact hkill3 ck3_131_137_193 rfl rfl rfl
    · exact hkill3 ck3_131_137_197 rfl rfl rfl
    · exact hkill3 ck3_131_137_199 rfl rfl rfl
    · exact hkill3 ck3_131_137_211 rfl rfl rfl
    · exact hkill3 ck3_131_137_223 rfl rfl rfl
    · exact hkill3 ck3_131_137_227 rfl rfl rfl
    · exact hkill3 ck3_131_137_229 rfl rfl rfl
    · exact hkill3 ck3_131_137_233 rfl rfl rfl
    · exact hkill3 ck3_131_137_239 rfl rfl rfl
    · exact hkill3 ck3_131_137_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4172636160 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          4241258489 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4172636160) (B := 4241258489)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((131 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (131 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 4172636160 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4241258489 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 853))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 241) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_131_139_149 rfl rfl rfl
    · exact hkill3 ck3_131_139_151 rfl rfl rfl
    · exact hkill3 ck3_131_139_157 rfl rfl rfl
    · exact hkill3 ck3_131_139_163 rfl rfl rfl
    · exact hkill3 ck3_131_139_167 rfl rfl rfl
    · exact hkill3 ck3_131_139_173 rfl rfl rfl
    · exact hkill3 ck3_131_139_179 rfl rfl rfl
    · exact hkill3 ck3_131_139_181 rfl rfl rfl
    · exact hkill3 ck3_131_139_191 rfl rfl rfl
    · exact hkill3 ck3_131_139_193 rfl rfl rfl
    · exact hkill3 ck3_131_139_197 rfl rfl rfl
    · exact hkill3 ck3_131_139_199 rfl rfl rfl
    · exact hkill3 ck3_131_139_211 rfl rfl rfl
    · exact hkill3 ck3_131_139_223 rfl rfl rfl
    · exact hkill3 ck3_131_139_227 rfl rfl rfl
    · exact hkill3 ck3_131_139_229 rfl rfl rfl
    · exact hkill3 ck3_131_139_233 rfl rfl rfl
    · exact hkill3 ck3_131_139_239 rfl rfl rfl
    · exact hkill3 ck3_131_139_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4470681600 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          4546384999 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4470681600) (B := 4546384999)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((131 + 1) * (149 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (131 * 149 * p3 * p4 * p5 * p6) := by
        calc _ = 4470681600 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4546384999 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 853))
      have hlt23 : 149 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 233) = [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_131_149_151 rfl rfl rfl
    · exact hkill3 ck3_131_149_157 rfl rfl rfl
    · exact hkill3 ck3_131_149_163 rfl rfl rfl
    · exact hkill3 ck3_131_149_167 rfl rfl rfl
    · exact hkill3 ck3_131_149_173 rfl rfl rfl
    · exact hkill3 ck3_131_149_179 rfl rfl rfl
    · exact hkill3 ck3_131_149_181 rfl rfl rfl
    · exact hkill3 ck3_131_149_191 rfl rfl rfl
    · exact hkill3 ck3_131_149_193 rfl rfl rfl
    · exact hkill3 ck3_131_149_197 rfl rfl rfl
    · exact hkill3 ck3_131_149_199 rfl rfl rfl
    · exact hkill3 ck3_131_149_211 rfl rfl rfl
    · exact hkill3 ck3_131_149_223 rfl rfl rfl
    · exact hkill3 ck3_131_149_227 rfl rfl rfl
    · exact hkill3 ck3_131_149_229 rfl rfl rfl
    · exact hkill3 ck3_131_149_233 rfl rfl rfl
  · exact hkill2 ck_131_151 rfl rfl rfl
  · exact hkill2 ck_131_157 rfl rfl rfl
  · exact hkill2 ck_131_163 rfl rfl rfl
  · exact hkill2 ck_131_167 rfl rfl rfl
  · exact hkill2 ck_131_173 rfl rfl rfl
  · exact hkill2 ck_131_179 rfl rfl rfl
  · exact hkill2 ck_131_181 rfl rfl rfl
  · exact hkill2 ck_131_191 rfl rfl rfl
  · exact hkill2 ck_131_193 rfl rfl rfl
  · exact hkill2 ck_131_197 rfl rfl rfl
  · exact hkill2 ck_131_199 rfl rfl rfl

private lemma kill_p1_137 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 137 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 137 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (137 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (137 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 137 * p2 → A2 = 225792 * ((137 + 1) * (p2 + 1)) → B2 = 232921 * (137 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((137 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (137 * p2) * p3 * p4 * p5 * p6) = 3493815 * (137 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((137 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (137 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (137 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 137 * p2 * p3 → A3 = 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 232921 * (137 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (137 * p2 * p3) * p4 * p5 * p6) = 3493815 * (137 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (137 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (137 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (138 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (137 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 31159296) (B := 31910177)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (138 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (137 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (137 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 31159296 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 31910177 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 137 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 199) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 4362301440 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          4435514603 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 4362301440) (B := 4435514603)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 225792 * ((137 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          232921 * (137 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 4362301440 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4435514603 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 853))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 233) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_137_139_149 rfl rfl rfl
    · exact hkill3 ck3_137_139_151 rfl rfl rfl
    · exact hkill3 ck3_137_139_157 rfl rfl rfl
    · exact hkill3 ck3_137_139_163 rfl rfl rfl
    · exact hkill3 ck3_137_139_167 rfl rfl rfl
    · exact hkill3 ck3_137_139_173 rfl rfl rfl
    · exact hkill3 ck3_137_139_179 rfl rfl rfl
    · exact hkill3 ck3_137_139_181 rfl rfl rfl
    · exact hkill3 ck3_137_139_191 rfl rfl rfl
    · exact hkill3 ck3_137_139_193 rfl rfl rfl
    · exact hkill3 ck3_137_139_197 rfl rfl rfl
    · exact hkill3 ck3_137_139_199 rfl rfl rfl
    · exact hkill3 ck3_137_139_211 rfl rfl rfl
    · exact hkill3 ck3_137_139_223 rfl rfl rfl
    · exact hkill3 ck3_137_139_227 rfl rfl rfl
    · exact hkill3 ck3_137_139_229 rfl rfl rfl
    · exact hkill3 ck3_137_139_233 rfl rfl rfl
  · exact hkill2 ck_137_149 rfl rfl rfl
  · exact hkill2 ck_137_151 rfl rfl rfl
  · exact hkill2 ck_137_157 rfl rfl rfl
  · exact hkill2 ck_137_163 rfl rfl rfl
  · exact hkill2 ck_137_167 rfl rfl rfl
  · exact hkill2 ck_137_173 rfl rfl rfl
  · exact hkill2 ck_137_179 rfl rfl rfl
  · exact hkill2 ck_137_181 rfl rfl rfl
  · exact hkill2 ck_137_191 rfl rfl rfl
  · exact hkill2 ck_137_193 rfl rfl rfl
  · exact hkill2 ck_137_197 rfl rfl rfl
  · exact hkill2 ck_137_199 rfl rfl rfl

private lemma kill_p1_139 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 139 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 139 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (139 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (139 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 139 * p2 → A2 = 225792 * ((139 + 1) * (p2 + 1)) → B2 = 232921 * (139 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((139 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (139 * p2) * p3 * p4 * p5 * p6) = 3493815 * (139 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((139 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (139 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (139 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (140 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (139 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 31610880) (B := 32376019)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (140 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (139 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (139 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 31610880 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 32376019 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 139 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 199) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_139_149 rfl rfl rfl
  · exact hkill2 ck_139_151 rfl rfl rfl
  · exact hkill2 ck_139_157 rfl rfl rfl
  · exact hkill2 ck_139_163 rfl rfl rfl
  · exact hkill2 ck_139_167 rfl rfl rfl
  · exact hkill2 ck_139_173 rfl rfl rfl
  · exact hkill2 ck_139_179 rfl rfl rfl
  · exact hkill2 ck_139_181 rfl rfl rfl
  · exact hkill2 ck_139_191 rfl rfl rfl
  · exact hkill2 ck_139_193 rfl rfl rfl
  · exact hkill2 ck_139_197 rfl rfl rfl
  · exact hkill2 ck_139_199 rfl rfl rfl

private lemma kill_p1_149 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 149 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 149 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (149 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (149 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 149 * p2 → A2 = 225792 * ((149 + 1) * (p2 + 1)) → B2 = 232921 * (149 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((149 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (149 * p2) * p3 * p4 * p5 * p6) = 3493815 * (149 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((149 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (149 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (149 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (150 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (149 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 33868800) (B := 34705229)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (150 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (149 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (149 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 33868800 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 34705229 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 149 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 199) = [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_149_151 rfl rfl rfl
  · exact hkill2 ck_149_157 rfl rfl rfl
  · exact hkill2 ck_149_163 rfl rfl rfl
  · exact hkill2 ck_149_167 rfl rfl rfl
  · exact hkill2 ck_149_173 rfl rfl rfl
  · exact hkill2 ck_149_179 rfl rfl rfl
  · exact hkill2 ck_149_181 rfl rfl rfl
  · exact hkill2 ck_149_191 rfl rfl rfl
  · exact hkill2 ck_149_193 rfl rfl rfl
  · exact hkill2 ck_149_197 rfl rfl rfl
  · exact hkill2 ck_149_199 rfl rfl rfl

private lemma kill_p1_151 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 151 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 151 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (151 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (151 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 151 * p2 → A2 = 225792 * ((151 + 1) * (p2 + 1)) → B2 = 232921 * (151 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((151 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (151 * p2) * p3 * p4 * p5 * p6) = 3493815 * (151 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((151 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (151 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (151 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (152 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        232921 * (151 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 34320384) (B := 35171071)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (152 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 232921 * (151 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (151 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 34320384 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 35171071 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 853))
    have hlt12 : 151 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 199) = [157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_151_157 rfl rfl rfl
  · exact hkill2 ck_151_163 rfl rfl rfl
  · exact hkill2 ck_151_167 rfl rfl rfl
  · exact hkill2 ck_151_173 rfl rfl rfl
  · exact hkill2 ck_151_179 rfl rfl rfl
  · exact hkill2 ck_151_181 rfl rfl rfl
  · exact hkill2 ck_151_191 rfl rfl rfl
  · exact hkill2 ck_151_193 rfl rfl rfl
  · exact hkill2 ck_151_197 rfl rfl rfl
  · exact hkill2 ck_151_199 rfl rfl rfl

private lemma kill_p1_157 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 157 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 157 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (157 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (157 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 157 * p2 → A2 = 225792 * ((157 + 1) * (p2 + 1)) → B2 = 232921 * (157 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((157 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (157 * p2) * p3 * p4 * p5 * p6) = 3493815 * (157 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((157 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (157 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (157 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 197 := by
    by_contra hgt
    have hb2 : 199 ≤ p2 := by
      have hne : p2 ≠ 198 := fun h => by subst h; norm_num at hp2_p
      exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
    have hac : 225792 * (158 * (199 + 1) * (199 + 3) * (199 + 5) * (199 + 7) * (199 + 9)) ≤
        232921 * (157 * 199 * (199 + 2) * (199 + 4) * (199 + 6) * (199 + 8)) := by norm_num
    have hb3 : 199 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 199 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 199 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 199 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 35675136) (B := 36568597)
      (x1 := 199) (x2 := 199 + 2) (x3 := 199 + 4) (x4 := 199 + 6) (x5 := 199 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (158 * (199 + 1) * (199 + 3) * (199 + 5) * (199 + 7) * (199 + 9)) := by ring
            _ ≤ 232921 * (157 * 199 * (199 + 2) * (199 + 4) * (199 + 6) * (199 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (157 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 35675136 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 36568597 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [163, 167, 173, 179, 181, 191, 193, 197] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 197 ≤ 853))
    have hlt12 : 157 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 197) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 197) = [163, 167, 173, 179, 181, 191, 193, 197] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_157_163 rfl rfl rfl
  · exact hkill2 ck_157_167 rfl rfl rfl
  · exact hkill2 ck_157_173 rfl rfl rfl
  · exact hkill2 ck_157_179 rfl rfl rfl
  · exact hkill2 ck_157_181 rfl rfl rfl
  · exact hkill2 ck_157_191 rfl rfl rfl
  · exact hkill2 ck_157_193 rfl rfl rfl
  · exact hkill2 ck_157_197 rfl rfl rfl

private lemma kill_p1_163 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 163 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 163 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (163 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (163 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 163 * p2 → A2 = 225792 * ((163 + 1) * (p2 + 1)) → B2 = 232921 * (163 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((163 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (163 * p2) * p3 * p4 * p5 * p6) = 3493815 * (163 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((163 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (163 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (163 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (164 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        232921 * (163 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 37029888) (B := 37966123)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (164 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 232921 * (163 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (163 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 37029888 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 37966123 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [167, 173, 179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 853))
    have hlt12 : 163 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 163 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 163 x && Nat.ble x 193) = [167, 173, 179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_163_167 rfl rfl rfl
  · exact hkill2 ck_163_173 rfl rfl rfl
  · exact hkill2 ck_163_179 rfl rfl rfl
  · exact hkill2 ck_163_181 rfl rfl rfl
  · exact hkill2 ck_163_191 rfl rfl rfl
  · exact hkill2 ck_163_193 rfl rfl rfl

private lemma kill_p1_167 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 167 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 167 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (167 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((167 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (167 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 167 * p2 → A2 = 225792 * ((167 + 1) * (p2 + 1)) → B2 = 232921 * (167 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((167 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (167 * p2) * p3 * p4 * p5 * p6) = 3493815 * (167 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((167 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((167 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (167 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (167 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (168 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        232921 * (167 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 37933056) (B := 38897807)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (168 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 232921 * (167 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((167 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (167 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 37933056 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 38897807 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [173, 179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 853))
    have hlt12 : 167 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 167 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 167 x && Nat.ble x 193) = [173, 179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_167_173 rfl rfl rfl
  · exact hkill2 ck_167_179 rfl rfl rfl
  · exact hkill2 ck_167_181 rfl rfl rfl
  · exact hkill2 ck_167_191 rfl rfl rfl
  · exact hkill2 ck_167_193 rfl rfl rfl

private lemma kill_p1_173 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 173 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 173 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (173 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((173 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (173 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 173 * p2 → A2 = 225792 * ((173 + 1) * (p2 + 1)) → B2 = 232921 * (173 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((173 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (173 * p2) * p3 * p4 * p5 * p6) = 3493815 * (173 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((173 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((173 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (173 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (173 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 225792 * (174 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        232921 * (173 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 39287808) (B := 40295333)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (174 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 232921 * (173 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((173 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (173 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 39287808 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 40295333 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 853))
    have hlt12 : 173 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 173 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 173 x && Nat.ble x 193) = [179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl
  · exact hkill2 ck_173_179 rfl rfl rfl
  · exact hkill2 ck_173_181 rfl rfl rfl
  · exact hkill2 ck_173_191 rfl rfl rfl
  · exact hkill2 ck_173_193 rfl rfl rfl

private lemma kill_p1_179 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 179 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 109 ≤ p2) (hp3_lo : 109 ≤ p3) (hp3_hi : p3 ≤ 853)
    (hp4_lo : 109 ≤ p4) (hp4_hi : p4 ≤ 853) (hp5_lo : 109 ≤ p5)
    (hvol : 179 * p2 * p3 * p4 * p5 * p6 < 286220077479775)
    (hnvol : 3493815 * (179 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 225792 * ((179 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (179 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 179 * p2 → A2 = 225792 * ((179 + 1) * (p2 + 1)) → B2 = 232921 * (179 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 225792 * ((179 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 225792) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (232921 * (179 * p2) * p3 * p4 * p5 * p6) = 3493815 * (179 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 225792 * ((179 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 225792 * ((179 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 232921 * (179 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 232921 * (179 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 191 := by
    by_contra hgt
    have hb2 : 193 ≤ p2 := by
      have hne : p2 ≠ 192 := fun h => by subst h; norm_num at hp2_p
      exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
    have hac : 225792 * (180 * (193 + 1) * (193 + 3) * (193 + 5) * (193 + 7) * (193 + 9)) ≤
        232921 * (179 * 193 * (193 + 2) * (193 + 4) * (193 + 6) * (193 + 8)) := by norm_num
    have hb3 : 193 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 193 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 193 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 193 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 40642560) (B := 41692859)
      (x1 := 193) (x2 := 193 + 2) (x3 := 193 + 4) (x4 := 193 + 6) (x5 := 193 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 225792 * (180 * (193 + 1) * (193 + 3) * (193 + 5) * (193 + 7) * (193 + 9)) := by ring
            _ ≤ 232921 * (179 * 193 * (193 + 2) * (193 + 4) * (193 + 6) * (193 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 225792 * ((179 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        232921 * (179 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 40642560 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 41692859 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [181, 191] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 191 ≤ 853))
    have hlt12 : 179 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 179 x && Nat.ble x 191) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 179 x && Nat.ble x 191) = [181, 191] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 181 ∨ p2 = 191 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl
  · exact hkill2 ck_179_181 rfl rfl rfl
  · exact hkill2 ck_179_191 rfl rfl rfl

end OMA.P_E470_Full_k6_41

open Finset ArithmeticFunction OMA.P_E470_Full_k6_41 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs ys hfit _hpp
  dsimp only
  intro hnlt hweird _hdef
  rcases hfit with ⟨hxs, hys, hylen⟩
  rcases xs with _ | ⟨⟨x1p, e1⟩, xs⟩; · cases hxs
  cases hxs with | cons hx1 hxs =>
  rcases xs with _ | ⟨⟨x2p, e2⟩, xs⟩; · cases hxs
  cases hxs with | cons hx2 hxs =>
  rcases xs with _ | ⟨⟨x3p, e3⟩, xs⟩; · cases hxs
  cases hxs with | cons hx3 hxs =>
  rcases xs with _ | ⟨⟨x4p, e4⟩, xs⟩; · cases hxs
  cases hxs with | cons hx4 hxs =>
  rcases xs with _ | ⟨⟨x5p, e5⟩, xs⟩; · cases hxs
  cases hxs with | cons hx5 hxs =>
  rcases xs with _ | ⟨⟨x6p, e6⟩, xs⟩; · cases hxs
  cases hxs with | cons hx6 hxs =>
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases hx1 with ⟨_, h1p, _, h1e⟩; rcases hx2 with ⟨_, h2p, _, h2e⟩
  rcases hx3 with ⟨_, h3p, _, h3e⟩; rcases hx4 with ⟨_, h4p, _, h4e⟩
  rcases hx5 with ⟨_, h5p, _, h5e⟩
  rcases hx6 with ⟨_, h6p, _, h6e⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p h5e h6p h6e
  have hx1p : x1p = 3 := h1p.symm; have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm; have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm; have hx6p : x6p = 41 := h6p.symm
  have he1 : e1 = 1 := (h1e rfl).symm; have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm; have he4 : e4 = 1 := (h4e rfl).symm
  have he5 : e5 = 1 := (h5e rfl).symm
  have he6 : e6 = 1 := (h6e rfl).symm
  subst he6
  subst hx1p; subst hx2p; subst hx3p; subst hx4p; subst hx5p; subst hx6p
  subst he1; subst he2; subst he3; subst he4; subst he5
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩,
    _ | ⟨⟨p5, a5⟩, _ | ⟨⟨p6, a6⟩, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_nil, List.length_cons] at hylen; omega)
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨hp1_ge, _, hp1_p, hp1_odd, ha1,
    hp2_ge, _, hp2_p, hp2_odd, ha2,
    hp3_ge, _, hp3_p, hp3_odd, ha3,
    hp4_ge, _, hp4_p, hp4_odd, ha4,
    hp5_ge, _, hp5_p, hp5_odd, ha5,
    hp6_ge, _, hp6_p, hp6_odd, ha6, _⟩
  set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (41, 1)] ++
    [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]).map
    fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    have hab : n.Abundant := hweird.1
    rw [h0, Nat.Abundant] at hab; simp at hab)
  have hn_eq : n = 85215 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp1_min : 109 ≤ p1 := by
    omega
  have hp2_min : 113 ≤ p2 := by
    have hnot : ∀ x, 111 ≤ x → x ≤ 112 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2_p
  have hp3_min : 127 ≤ p3 := by
    have hnot : ∀ x, 115 ≤ x → x ≤ 126 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p3 (by omega) (by omega) hp3_p
  have hp4_min : 131 ≤ p4 := by
    have hnot : ∀ x, 129 ≤ x → x ≤ 130 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
  have hp5_min : 137 ≤ p5 := by
    have hnot : ∀ x, 133 ≤ x → x ≤ 136 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5_p
  have hp_last_p : Nat.Prime 41 := by norm_num
  have hcp := @coprime_primes
  have hc_p1 : Nat.Coprime (85215 * 41 ^ 1) p1 :=
    (coprime_pref5 p1 hp1_p (by omega)).mul_left ((hcp hp_last_p hp1_p (by omega)).pow_left 1)
  have hc_p2 : Nat.Coprime (85215 * 41 ^ 1 * p1 ^ a1) p2 :=
    ((coprime_pref5 p2 hp2_p (by omega)).mul_left ((hcp hp_last_p hp2_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp2_p (by omega)).pow_left a1)
  have hc_p3 : Nat.Coprime (85215 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2) p3 :=
    (((coprime_pref5 p3 hp3_p (by omega)).mul_left ((hcp hp_last_p hp3_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp3_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp3_p (by omega)).pow_left a2)
  have hc_p4 : Nat.Coprime (85215 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) p4 :=
    ((((coprime_pref5 p4 hp4_p (by omega)).mul_left ((hcp hp_last_p hp4_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp4_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp4_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp4_p (by omega)).pow_left a3)
  have hc_p5 : Nat.Coprime (85215 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) p5 :=
    (((((coprime_pref5 p5 hp5_p (by omega)).mul_left ((hcp hp_last_p hp5_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp5_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp5_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp5_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp5_p (by omega)).pow_left a4)
  have hc_p6 : Nat.Coprime (85215 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) p6 :=
    ((((((coprime_pref5 p6 hp6_p (by omega)).mul_left ((hcp hp_last_p hp6_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp6_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp6_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp6_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp6_p (by omega)).pow_left a4)).mul_left
      ((hcp hp5_p hp6_p (by omega)).pow_left a5)
  have hsig_n : sigma 1 n =
      161280 * sigma 1 (41 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
    rw [hn_eq,
      sigma_mul_cop (hc_p6.pow_right a6),
      sigma_mul_cop (hc_p5.pow_right a5),
      sigma_mul_cop (hc_p4.pow_right a4),
      sigma_mul_cop (hc_p3.pow_right a3),
      sigma_mul_cop (hc_p2.pow_right a2),
      sigma_mul_cop (hc_p1.pow_right a1),
      sigma_mul_cop ((coprime_pref5 41 hp_last_p (by norm_num)).pow_right 1),
      sigma_pref5]
  have habund : 2 * n < sigma 1 n := by
    have h1 := sigma_one_eq_sum_proper_add n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have he30 : sigma 1 n = 2 * n + 30 := by
    have hodd_pow : ∀ p a, Odd p → (p ^ a) % 2 = 1 := fun p a ho => by
      rw [← Nat.odd_iff]; exact ho.pow
    have h15 : 15 ∣ n := by
      rw [hn_eq]; exact ⟨5681 * 41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6, by ring⟩
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h3 := hodd_pow p1 a1 hp1_odd; have h4 := hodd_pow p2 a2 hp2_odd
      have h5 := hodd_pow p3 a3 hp3_odd; have h6 := hodd_pow p4 a4 hp4_odd
      have h7 := hodd_pow p5 a5 hp5_odd; have h8 := hodd_pow p6 a6 hp6_odd
      simp [Nat.mul_mod, h3, h4, h5, h6, h7, h8]
    have h60 : 60 ∣ sigma 1 n := by
      rw [hsig_n]; exact ⟨2688 * sigma 1 (41 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6), by ring⟩
    have h2n_mod : (2 * n) % 60 = 30 := by obtain ⟨k, hk⟩ := h15; omega
    have hsig_mod : (sigma 1 n) % 60 = 0 := Nat.mod_eq_zero_of_dvd h60
    by_contra hne30
    have hex_ge : 50 ≤ sigma 1 n - 2 * n := by omega
    have hpow_ge : ∀ p a : ℕ, p.Prime → 1 ≤ a → p ≤ p ^ a := fun p a hp ha => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hprod_le_n : 85215 * 41 * p1 * p2 * p3 * p4 * p5 * p6 ≤ n := by
      rw [hn_eq]
      have hl := hpow_ge 41 1 hp_last_p le_rfl
      have h1 := hpow_ge p1 a1 hp1_p ha1; have h2 := hpow_ge p2 a2 hp2_p ha2
      have h3 := hpow_ge p3 a3 hp3_p ha3; have h4 := hpow_ge p4 a4 hp4_p ha4
      have h5 := hpow_ge p5 a5 hp5_p ha5; have h6 := hpow_ge p6 a6 hp6_p ha6
      gcongr
    have hQ_le : p1 * p2 * p3 * p4 * p5 * p6 ≤ 286220077479774 := by
      have : 3493815 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        calc 3493815 * (p1 * p2 * p3 * p4 * p5 * p6) = 85215 * 41 * p1 * p2 * p3 * p4 * p5 * p6 := by norm_num; ring
          _ ≤ n := hprod_le_n
      omega
    have hsig_ub : 85265 * sigma 1 n ≤ 322560 * n := by
      have rl := sigma_prime_pow_lt_q 41 41 1 hp_last_p (by norm_num) le_rfl
      have r1 := sigma_prime_pow_lt_q p1 109 a1 hp1_p (by norm_num) hp1_min
      have r2 := sigma_prime_pow_lt_q p2 109 a2 hp2_p (by norm_num) (by omega)
      have r3 := sigma_prime_pow_lt_q p3 109 a3 hp3_p (by norm_num) (by omega)
      have r4 := sigma_prime_pow_lt_q p4 109 a4 hp4_p (by norm_num) (by omega)
      have r5 := sigma_prime_pow_lt_q p5 109 a5 hp5_p (by norm_num) (by omega)
      have r6 := sigma_prime_pow_lt_q p6 109 a6 hp6_p (by norm_num) (by omega)
      have hmul_r : (40 * 108 ^ 6) *
          (sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
            sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) ≤
          (41 * 109 ^ 6) *
          (41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by
        have hABC := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul rl.le r1.le) (Nat.mul_le_mul r2.le r3.le))
          (Nat.mul_le_mul (Nat.mul_le_mul r4.le r5.le) r6.le)
        calc _ = (40 * sigma 1 (41 ^ 1) * (108 * sigma 1 (p1 ^ a1))) *
                 ((108 * sigma 1 (p2 ^ a2)) * (108 * sigma 1 (p3 ^ a3))) *
                 (((108 * sigma 1 (p4 ^ a4)) * (108 * sigma 1 (p5 ^ a5))) *
                   (108 * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ _ := hABC
          _ = _ := by ring
      have hcoef : 85265 * 161280 * (41 * 109 ^ 6) ≤
          322560 * 85215 * (40 * 108 ^ 6) := by norm_num
      have hfin : (40 * 108 ^ 6) * (85265 * sigma 1 n) ≤
          (40 * 108 ^ 6) * (322560 * n) := by
        rw [hsig_n, hn_eq]
        calc _ = (85265 * 161280) * ((40 * 108 ^ 6) *
                   (sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
                     sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ (85265 * 161280) * ((41 * 109 ^ 6) *
                (41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6)) :=
              Nat.mul_le_mul_left _ hmul_r
          _ = (85265 * 161280 * (41 * 109 ^ 6)) *
                (41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
          _ ≤ (322560 * 85215 * (40 * 108 ^ 6)) *
                (41 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) :=
              Nat.mul_le_mul_right _ hcoef
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hex_le : sigma 1 n - 2 * n ≤ 76015 * sigma 1 (41 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
      have hfin : 161280 * (sigma 1 n - 2 * n) ≤ 76015 * sigma 1 n := by omega
      have hsig_eq : 76015 * sigma 1 n = 161280 * (76015 * sigma 1 (41 ^ 1) *
          sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
          sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) := by
        rw [hsig_n]; ring
      rw [hsig_eq] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_pref5_covers
    obtain ⟨Da, hDa_sub, hDa_cov⟩ := covers_mul_prime_pow 1 hD0_sub hD0_cov (by omega)
      hp_last_p (coprime_pref5 41 hp_last_p (by norm_num)) (by norm_num)
    have hU0_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) := by
      have h1 : 1 ≤ sigma 1 (41 ^ 1) :=
        Nat.le_trans (Nat.one_le_pow _ _ hp_last_p.pos) (sigma_prime_pow_ge_self 41 _ hp_last_p)
      calc 50 ≤ 76015 := by norm_num
        _ = 76015 * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hU0_lb : 3192630 ≤ 76015 * sigma 1 (41 ^ 1) := by
      have hl : 42 ≤ sigma 1 (41 ^ 1) := by
        calc 42 = 41 ^ 0 * (41 + 1) := by ring
          _ ≤ 41 ^ ((1) - 1) * (41 + 1) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp_last_p.pos)
          _ ≤ sigma 1 (41 ^ 1) :=
              sigma_prime_pow_ge_mul_add_one 41 _ hp_last_p le_rfl
      calc 3192630 = 76015 * 42 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hs_ge : ∀ p a, p.Prime → p ≤ p ^ a → p ≤ sigma 1 (p ^ a) := fun p a hp hl =>
      hl.trans (sigma_prime_pow_ge_self p a hp)
    have hg1 : 50 * p1 + 50 ≤ 76015 * sigma 1 (41 ^ 1) := by
      have h6' : p1 ^ 6 ≤ 286220077479774 := by
        have h12 : p1 ≤ p2 := le_trans (Nat.le_add_right p1 2) hp2_ge
        have h13 : p1 ≤ p3 := le_trans h12 (le_trans (Nat.le_add_right p2 2) hp3_ge)
        have h14 : p1 ≤ p4 := le_trans h13 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h15 : p1 ≤ p5 := le_trans h14 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h16 : p1 ≤ p6 := le_trans h15 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc p1 ^ 6 = p1 * p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl h12) h13) h14) h15) h16
          _ ≤ 286220077479774 := hQ_le
      have hb : p1 ≤ 258 := by
        by_contra hc
        have hpow := Nat.pow_le_pow_left (show 259 ≤ p1 by omega) 6
        have hbig : 286220077479774 < 259 ^ 6 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h6') hbig) (Nat.lt_irrefl _)
      exact (show 50 * p1 + 50 ≤ 3192630 by omega).trans hU0_lb
    obtain ⟨D1, hD1_sub, hD1_cov⟩ := covers_mul_prime_pow a1 hDa_sub hDa_cov hU0_ge hp1_p hc_p1 hg1
    have hU1_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h1 : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 ≤ 76015 * sigma 1 (41 ^ 1) := hU0_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg2 : 50 * p2 + 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h5' : 109 * p2 ^ 5 ≤ 286220077479774 := by
        have h23 : p2 ≤ p3 := le_trans (Nat.le_add_right p2 2) hp3_ge
        have h24 : p2 ≤ p4 := le_trans h23 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h25 : p2 ≤ p5 := le_trans h24 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h26 : p2 ≤ p6 := le_trans h25 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 109 * p2 ^ 5 = 109 * (p2 * p2 * p2 * p2 * p2) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul hp1_min (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23) h24) h25) h26)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 286220077479774 := hQ_le
      have hb : p2 ≤ 306 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 109 (Nat.pow_le_pow_left (show 307 ≤ p2 by omega) 5)
        have hbig : 286220077479774 < 109 * 307 ^ 5 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h5') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 * p2 + 50 ≤ 3192630 := by omega
        _ ≤ 76015 * sigma 1 (41 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (41 ^ 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1_le
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow a2 hD1_sub hD1_cov hU1_ge hp2_p hc_p2 hg2
    have hU2_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h1 : 1 ≤ sigma 1 (p2 ^ a2) := le_trans (Nat.one_le_pow _ _ hp2_p.pos) (sigma_prime_pow_ge_self p2 a2 hp2_p)
      calc 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) := hU1_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg3 : 50 * p3 + 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h4' : (109 * 113) * p3 ^ 4 ≤ 286220077479774 := by
        have h34 : p3 ≤ p4 := le_trans (Nat.le_add_right p3 2) hp4_ge
        have h35 : p3 ≤ p5 := le_trans h34 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h36 : p3 ≤ p6 := le_trans h35 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc (109 * 113) * p3 ^ 4 = (109 * 113) * (p3 * p3 * p3 * p3) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) h35) h36)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 286220077479774 := hQ_le
      have hb : p3 ≤ 392 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left (109 * 113) (Nat.pow_le_pow_left (show 393 ≤ p3 by omega) 4)
        have hbig : 286220077479774 < (109 * 113) * 393 ^ 4 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h4') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
        Nat.mul_pos (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p))
      calc 50 * p3 + 50 ≤ 3192630 := by omega
        _ ≤ 76015 * sigma 1 (41 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (41 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (41 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow a3 hD2_sub hD2_cov hU2_ge hp3_p hc_p3 hg3
    have hU3_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h1 : 1 ≤ sigma 1 (p3 ^ a3) := le_trans (Nat.one_le_pow _ _ hp3_p.pos) (sigma_prime_pow_ge_self p3 a3 hp3_p)
      calc 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := hU2_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg4 : 50 * p4 + 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h3' : 1564259 * p4 ^ 3 ≤ 286220077479774 := by
        have h45 : p4 ≤ p5 := le_trans (Nat.le_add_right p4 2) hp5_ge
        have h46 : p4 ≤ p6 := le_trans h45 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 1564259 * p4 ^ 3 = (109 * 113 * 127) * (p4 * p4 * p4) := by norm_num; ring
          _ ≤ (p1 * p2 * p3) * (p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min)
                (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h45) h46)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 286220077479774 := hQ_le
      have hb : p4 ≤ 569 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 1564259 (Nat.pow_le_pow_left (show 570 ≤ p4 by omega) 3)
        have hbig : 286220077479774 < 1564259 * 570 ^ 3 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h3') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
        Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p))
      calc 50 * p4 + 50 ≤ 3192630 := by omega
        _ ≤ 76015 * sigma 1 (41 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (41 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (41 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow a4 hD3_sub hD3_cov hU3_ge hp4_p hc_p4 hg4
    have hU4_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h1 : 1 ≤ sigma 1 (p4 ^ a4) := le_trans (Nat.one_le_pow _ _ hp4_p.pos) (sigma_prime_pow_ge_self p4 a4 hp4_p)
      calc 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := hU3_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg5 : 50 * p5 + 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h2' : 204917929 * p5 ^ 2 ≤ 286220077479774 := by
        have h56 : p5 ≤ p6 := le_trans (Nat.le_add_right p5 2) hp6_ge
        calc 204917929 * p5 ^ 2 = (109 * 113 * 127 * 131) * (p5 * p5) := by norm_num; ring
          _ ≤ (p1 * p2 * p3 * p4) * (p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min)
                (Nat.mul_le_mul le_rfl h56)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 286220077479774 := hQ_le
      have hb : p5 ≤ 1183 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 204917929 (Nat.pow_le_pow_left (show 1184 ≤ p5 by omega) 2)
        have hbig : 286220077479774 < 204917929 * 1184 ^ 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h2') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p)))
          (lt_of_lt_of_le (pow_pos hp4_p.pos a4) (sigma_prime_pow_ge_self p4 a4 hp4_p))
      calc 50 * p5 + 50 ≤ 3192630 := by omega
        _ ≤ 76015 * sigma 1 (41 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (41 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (41 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D5, hD5_sub, hD5_cov⟩ := covers_mul_prime_pow a5 hD4_sub hD4_cov hU4_ge hp5_p hc_p5 hg5
    have hU5_ge : 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have h1 : 1 ≤ sigma 1 (p5 ^ a5) := le_trans (Nat.one_le_pow _ _ hp5_p.pos) (sigma_prime_pow_ge_self p5 a5 hp5_p)
      calc 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := hU4_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg6 : 50 * p6 + 50 ≤ 76015 * sigma 1 (41 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have hP5 : 28073756273 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 28073756273 = 109 * 113 * 127 * 131 * 137 := by norm_num
          _ ≤ p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min) hp5_min
      have hs5 : p1 * p2 * p3 * p4 * p5 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
        have s1 := hs_ge p1 a1 hp1_p (hpow_ge p1 a1 hp1_p ha1)
        have s2 := hs_ge p2 a2 hp2_p (hpow_ge p2 a2 hp2_p ha2)
        have s3 := hs_ge p3 a3 hp3_p (hpow_ge p3 a3 hp3_p ha3)
        have s4 := hs_ge p4 a4 hp4_p (hpow_ge p4 a4 hp4_p ha4)
        have s5 := hs_ge p5 a5 hp5_p (hpow_ge p5 a5 hp5_p ha5)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4) s5
      have hmul_b : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤ 3192630 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
        have h1' : 50 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ 50 * 286220077479774 := Nat.mul_le_mul_left 50 hQ_le
        have h2' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) * (p1 * p2 * p3 * p4 * p5) :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num) hP5)
            _ = _ := by ring
        have h3' : 50 * 286220077479774 ≤ 3192629 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          have hnum : 50 * 286220077479774 ≤ 3192629 * 28073756273 ^ 2 := by norm_num
          exact hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP5 2))
        calc (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50)
            = 50 * (p1 * p2 * p3 * p4 * p5 * p6) + 50 * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ 3192629 * (p1 * p2 * p3 * p4 * p5) ^ 2 + (p1 * p2 * p3 * p4 * p5) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 3192630 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤
          (p1 * p2 * p3 * p4 * p5) * (76015 * sigma 1 (41 ^ 1) *
            sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) := by
        calc _ ≤ 3192630 * (p1 * p2 * p3 * p4 * p5) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4 * p5) * (3192630 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ (p1 * p2 * p3 * p4 * p5) * ((76015 * sigma 1 (41 ^ 1)) *
                (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hU0_lb hs5)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_p.pos hp2_p.pos) hp3_p.pos) hp4_p.pos) hp5_p.pos)
    obtain ⟨D6, hD6_sub, hD6_cov⟩ := covers_mul_prime_pow a6 hD5_sub hD5_cov hU5_ge hp6_p hc_p6 hg6
    rw [← hn_eq] at hD6_sub
    obtain ⟨T, hT_sub, hT_sum⟩ := hD6_cov (sigma 1 n - 2 * n) hex_ge hex_le
    have hT_pd : T ⊆ n.properDivisors := hT_sub.trans hD6_sub
    have hcomp_sum : ∑ x ∈ n.properDivisors \ T, x = n := by
      have hs := Finset.sum_sdiff hT_pd (f := id)
      simp only [id_eq] at hs
      have hsq := sigma_one_eq_sum_proper_add n hn_pos
      omega
    exact hweird.2 ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, hcomp_sum⟩
  by_cases ha_ge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 ∨ 2 ≤ a6
  · let Qrem := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
    have hQrem_lb : 109 ≤ Qrem := by
      rcases ha_ge2 with h | h | h | h | h | h
      · have hp' : 109 ≤ p1 ^ (a1 - 1) :=
          (show 109 ≤ p1 ^ 1 by simpa using hp1_min).trans (Nat.pow_le_pow_right hp1_p.pos (by omega))
        calc 109 = 109 * 1 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hp' (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 109 ≤ p2 ^ (a2 - 1) :=
          (show 109 ≤ p2 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp2_p.pos (by omega))
        calc 109 = 1 * 109 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) hp') (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 109 ≤ p3 ^ (a3 - 1) :=
          (show 109 ≤ p3 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp3_p.pos (by omega))
        calc 109 = 1 * 1 * 109 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) hp')
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 109 ≤ p4 ^ (a4 - 1) :=
          (show 109 ≤ p4 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp4_p.pos (by omega))
        calc 109 = 1 * 1 * 1 * 109 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              hp') (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 109 ≤ p5 ^ (a5 - 1) :=
          (show 109 ≤ p5 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp5_p.pos (by omega))
        calc 109 = 1 * 1 * 1 * 1 * 109 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) hp') (pow_pos hp6_p.pos _)
      · have hp' : 109 ≤ p6 ^ (a6 - 1) :=
          (show 109 ≤ p6 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp6_p.pos (by omega))
        calc 109 = 1 * 1 * 1 * 1 * 1 * 109 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) hp'
    have hQrem_pos : 1 ≤ Qrem := by omega
    have hn_fac : n = Qrem * (3493815 * (p1 * p2 * p3 * p4 * p5 * p6)) := by
      rw [hn_eq, pow_one]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      have h6 : p6 ^ a6 = p6 ^ (a6 - 1) * p6 := by conv_lhs => rw [← Nat.sub_add_cancel ha6, pow_succ]
      rw [h1, h2, h3, h4, h5, h6]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have hsp_last : sigma 1 (41 ^ 1) = 42 := by
        have := sigma_prime_pow_eq 41 1 hp_last_p; simpa [Finset.sum_range_succ, add_comm] using this
      rw [hsp_last]
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have s6 := sigma_prime_pow_ge_mul_add_one p6 a6 hp6_p ha6
      have hS1_eq : 6773760 = 161280 * 42 := by norm_num
      calc Qrem * (6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)))
          = 161280 * 42 *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) *
              (p5 ^ (a5 - 1) * (p5 + 1)) * (p6 ^ (a6 - 1) * (p6 + 1)) := by
            rw [hS1_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 380825835 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
      have : 380825835 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        rw [hn_fac]
        calc 380825835 * (p1 * p2 * p3 * p4 * p5 * p6) = 109 * (3493815 * (p1 * p2 * p3 * p4 * p5 * p6)) := by ring
          _ ≤ Qrem * (3493815 * (p1 * p2 * p3 * p4 * p5 * p6)) := Nat.mul_le_mul_right _ hQrem_lb
      omega
    have hle : 6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        (2 * 3493815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos; exact hp6_p.pos
      have h1 : Qrem * (6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤
          Qrem * ((2 * 3493815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 3493815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_6_gen (M_vol := 380825835) (M_sig := 3493815) (S_M := 6773760) (B := 118)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have ha1_1 : a1 = 1 := by omega
  have ha2_1 : a2 = 1 := by omega
  have ha3_1 : a3 = 1 := by omega
  have ha4_1 : a4 = 1 := by omega
  have ha5_1 : a5 = 1 := by omega
  have ha6_1 : a6 = 1 := by omega
  subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1; subst ha5_1; subst ha6_1
  have hn_a1 : n = 3493815 * (p1 * p2 * p3 * p4 * p5 * p6) := by
    rw [hn_eq]; simp only [pow_one]; ring
  have hsig_a1 : sigma 1 n = 6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
    rw [hsig_n]
    have sp : ∀ p, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
      have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
    rw [sp 41 hp_last_p, sp p1 hp1_p, sp p2 hp2_p, sp p3 hp3_p, sp p4 hp4_p, sp p5 hp5_p, sp p6 hp6_p]
    ring
  have hdio : 225792 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      232921 * (p1 * p2 * p3 * p4 * p5 * p6) + 1 := by
    rw [hsig_a1, hn_a1] at he30
    have hmul : 30 * (225792 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
        30 * (232921 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) := by
      have hL : 30 * (225792 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
          6773760 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
      have hR : 30 * (232921 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) =
          2 * (3493815 * (p1 * p2 * p3 * p4 * p5 * p6)) + 30 := by ring
      rw [hL, hR]; exact he30
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  have hp1_hi : 109 ≤ p1 := by
    omega
  have hnvol : 3493815 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by rwa [← hn_a1]
  have hvol : p1 * p2 * p3 * p4 * p5 * p6 < 286220077479775 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hnvol (by norm_num : 10 ^ 21 ≤ 3493815 * 286220077479775))
  have hp1_le : p1 ≤ 179 :=
    p1_le_max hp1_p hp2_p hp3_p hp4_p hp5_p hp6_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hdio
  have hp2_hi : p2 ≤ 853 := by
    by_contra hgt
    have hp2_cut : 857 ≤ p2 := by
      have hnot : ∀ x, 854 ≤ x → x ≤ 856 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have h3c : 857 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge
    have h4c : 857 + 4 ≤ p4 := le_trans (Nat.add_le_add_right h3c 2) hp4_ge
    have h5c : 857 + 6 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 857 + 8 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 109 * 857 * (857 + 2) * (857 + 4) * (857 + 6) * (857 + 8) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_cut) h3c) h4c) h5c) h6c
    have hbig : 286220077479775 ≤ 109 * 857 * (857 + 2) * (857 + 4) * (857 + 6) * (857 + 8) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp2_next : 113 ≤ p2 := by
    have hnot : ∀ x, 111 ≤ x → x ≤ 112 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p2 (le_trans (Nat.add_le_add_right hp1_hi 2) hp2_ge) hle hp2_p)
  have hp3_hi : p3 ≤ 853 := by
    by_contra hgt
    have hp3_cut : 857 ≤ p3 := by
      have hnot : ∀ x, 854 ≤ x → x ≤ 856 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
    have h4c : 857 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge
    have h5c : 857 + 4 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 857 + 6 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 109 * 113 * 857 * (857 + 2) * (857 + 4) * (857 + 6) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_cut) h4c) h5c) h6c
    have hbig : 286220077479775 ≤ 109 * 113 * 857 * (857 + 2) * (857 + 4) * (857 + 6) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp3_next : 127 ≤ p3 := by
    have hnot : ∀ x, 115 ≤ x → x ≤ 126 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p3 (le_trans (Nat.add_le_add_right hp2_next 2) hp3_ge) hle hp3_p)
  have hp4_hi : p4 ≤ 853 := by
    by_contra hgt
    have hp4_cut : 857 ≤ p4 := by
      have hnot : ∀ x, 854 ≤ x → x ≤ 856 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p4 (Nat.lt_of_not_ge hgt) hle hp4_p)
    have h5c : 857 + 2 ≤ p5 := le_trans (Nat.add_le_add_right hp4_cut 2) hp5_ge
    have h6c : 857 + 4 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 109 * 113 * 127 * 857 * (857 + 2) * (857 + 4) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_next) hp4_cut) h5c) h6c
    have hbig : 286220077479775 ≤ 109 * 113 * 127 * 857 * (857 + 2) * (857 + 4) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp1_in : p1 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] := by
    have hm := mem_primesAll hp1_p hp1_hi (le_trans hp1_le (by norm_num : 179 ≤ 853))
    have hf : p1 ∈ primesAll.filter (fun x => Nat.ble x 179) :=
      List.mem_filter.mpr ⟨hm, Nat.ble_eq.mpr hp1_le⟩
    have heq : primesAll.filter (fun x => Nat.ble x 179) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179] := by rfl
    rwa [heq] at hf
  have hp2_lo : 109 ≤ p2 := le_trans hp1_hi (le_trans (Nat.le_add_right p1 2) hp2_ge)
  have hp3_lo : 109 ≤ p3 := le_trans hp2_lo (le_trans (Nat.le_add_right p2 2) hp3_ge)
  have hp4_lo : 109 ≤ p4 := le_trans hp3_lo (le_trans (Nat.le_add_right p3 2) hp4_ge)
  have hp5_lo : 109 ≤ p5 := le_trans hp4_lo (le_trans (Nat.le_add_right p4 2) hp5_ge)
  have hp1_eqs : p1 = 109 ∨ p1 = 113 ∨ p1 = 127 ∨ p1 = 131 ∨ p1 = 137 ∨ p1 = 139 ∨ p1 = 149 ∨ p1 = 151 ∨ p1 = 157 ∨ p1 = 163 ∨ p1 = 167 ∨ p1 = 173 ∨ p1 = 179 := by simpa using hp1_in
  rcases hp1_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_p1_109 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_113 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_127 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_131 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_137 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_139 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_149 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_151 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_157 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_163 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_167 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_173 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_179 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
