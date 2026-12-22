import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Proof of `H2` under `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1`

Closed box `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(71,1,false)], 73, 6`.
1. Since `15 ∣ n` with `n` odd and `60 ∣ σ(n)`, `σ(n) - 2n ≡ 30 (mod 60)`.
   Proper divisors of `85215 = 3·5·13·19·23` cover `[50, 76015]` via kernel-`rfl`
   `checkSubTbl` (`l0TblA/B/C`) + `covers_greedy`; iterating
   `covers_mul_prime_pow` forces `σ(n) = 2n + 30`.
2. Pure `ℕ` 6-variable AM-GM (`contra_6_gen`) rules out all `e ≥ 2` (if unfixed) and all
   `e = 1` with any exponent `a_i ≥ 2`.
3. Kernel-`rfl` short-circuiting `checkP2_body`/`checkP3_body`/`checkP4_body`/`ok5_tail`
   checks (`contra_4`/`contra_3`/`contra_2`/`d ∣ (A - 1)`) over `182` primes
   `[73, 1231]` eliminate every remaining tuple (`p5_cut = 1237`,
   `92` `(p1,p2)` + `572` `(p1,p2,p3)` lemmas, `297159` active `ok5` checks).
-/

namespace OMA.P_E470_Full_k6_71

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

private def primesAll : List ℕ := [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231]

private lemma primesAll_cb_0 :
    (List.range 60).all (fun i =>
      let x := 73 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_1 :
    (List.range 60).all (fun i =>
      let x := 133 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_2 :
    (List.range 60).all (fun i =>
      let x := 193 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_3 :
    (List.range 60).all (fun i =>
      let x := 253 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_4 :
    (List.range 60).all (fun i =>
      let x := 313 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_5 :
    (List.range 60).all (fun i =>
      let x := 373 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_6 :
    (List.range 60).all (fun i =>
      let x := 433 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_7 :
    (List.range 60).all (fun i =>
      let x := 493 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_8 :
    (List.range 60).all (fun i =>
      let x := 553 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_9 :
    (List.range 60).all (fun i =>
      let x := 613 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_10 :
    (List.range 60).all (fun i =>
      let x := 673 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_11 :
    (List.range 60).all (fun i =>
      let x := 733 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_12 :
    (List.range 60).all (fun i =>
      let x := 793 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_13 :
    (List.range 60).all (fun i =>
      let x := 853 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_14 :
    (List.range 60).all (fun i =>
      let x := 913 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_15 :
    (List.range 60).all (fun i =>
      let x := 973 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_16 :
    (List.range 60).all (fun i =>
      let x := 1033 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_17 :
    (List.range 60).all (fun i =>
      let x := 1093 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_18 :
    (List.range 60).all (fun i =>
      let x := 1153 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_19 :
    (List.range 19).all (fun i =>
      let x := 1213 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl

private lemma mem_primesAll {x : ℕ} (hx : x.Prime) (hlo : 73 ≤ x) (hhi : x ≤ 1231) :
    x ∈ primesAll := by
  have hb : (Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by
    by_cases hc0 : x ≤ 132
    · have hb := List.all_eq_true.mp primesAll_cb_0 (x - 73) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 73 + (x - 73) = x by omega] at hb
    by_cases hc1 : x ≤ 192
    · have hb := List.all_eq_true.mp primesAll_cb_1 (x - 133) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 133 + (x - 133) = x by omega] at hb
    by_cases hc2 : x ≤ 252
    · have hb := List.all_eq_true.mp primesAll_cb_2 (x - 193) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 193 + (x - 193) = x by omega] at hb
    by_cases hc3 : x ≤ 312
    · have hb := List.all_eq_true.mp primesAll_cb_3 (x - 253) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 253 + (x - 253) = x by omega] at hb
    by_cases hc4 : x ≤ 372
    · have hb := List.all_eq_true.mp primesAll_cb_4 (x - 313) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 313 + (x - 313) = x by omega] at hb
    by_cases hc5 : x ≤ 432
    · have hb := List.all_eq_true.mp primesAll_cb_5 (x - 373) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 373 + (x - 373) = x by omega] at hb
    by_cases hc6 : x ≤ 492
    · have hb := List.all_eq_true.mp primesAll_cb_6 (x - 433) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 433 + (x - 433) = x by omega] at hb
    by_cases hc7 : x ≤ 552
    · have hb := List.all_eq_true.mp primesAll_cb_7 (x - 493) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 493 + (x - 493) = x by omega] at hb
    by_cases hc8 : x ≤ 612
    · have hb := List.all_eq_true.mp primesAll_cb_8 (x - 553) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 553 + (x - 553) = x by omega] at hb
    by_cases hc9 : x ≤ 672
    · have hb := List.all_eq_true.mp primesAll_cb_9 (x - 613) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 613 + (x - 613) = x by omega] at hb
    by_cases hc10 : x ≤ 732
    · have hb := List.all_eq_true.mp primesAll_cb_10 (x - 673) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 673 + (x - 673) = x by omega] at hb
    by_cases hc11 : x ≤ 792
    · have hb := List.all_eq_true.mp primesAll_cb_11 (x - 733) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 733 + (x - 733) = x by omega] at hb
    by_cases hc12 : x ≤ 852
    · have hb := List.all_eq_true.mp primesAll_cb_12 (x - 793) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 793 + (x - 793) = x by omega] at hb
    by_cases hc13 : x ≤ 912
    · have hb := List.all_eq_true.mp primesAll_cb_13 (x - 853) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 853 + (x - 853) = x by omega] at hb
    by_cases hc14 : x ≤ 972
    · have hb := List.all_eq_true.mp primesAll_cb_14 (x - 913) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 913 + (x - 913) = x by omega] at hb
    by_cases hc15 : x ≤ 1032
    · have hb := List.all_eq_true.mp primesAll_cb_15 (x - 973) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 973 + (x - 973) = x by omega] at hb
    by_cases hc16 : x ≤ 1092
    · have hb := List.all_eq_true.mp primesAll_cb_16 (x - 1033) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 1033 + (x - 1033) = x by omega] at hb
    by_cases hc17 : x ≤ 1152
    · have hb := List.all_eq_true.mp primesAll_cb_17 (x - 1093) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 1093 + (x - 1093) = x by omega] at hb
    by_cases hc18 : x ≤ 1212
    · have hb := List.all_eq_true.mp primesAll_cb_18 (x - 1153) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 1153 + (x - 1153) = x by omega] at hb
    have hb := List.all_eq_true.mp primesAll_cb_19 (x - 1213) (List.mem_range.mpr (by omega))
    dsimp only at hb; rwa [show 1213 + (x - 1213) = x by omega] at hb
  simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
  have hnotd : ∀ q : ℕ, q.Prime → q ≤ 35 → x % q ≠ 0 := fun q hq hqle hmod => by
    rcases hx.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hxeq
    · exact hq.ne_one h1
    · omega
  have hrem_elim : (x % 2 = 0 ∨ x % 3 = 0 ∨ x % 5 = 0 ∨ x % 7 = 0 ∨ x % 11 = 0 ∨ x % 13 = 0 ∨ x % 17 = 0 ∨ x % 19 = 0 ∨ x % 23 = 0 ∨ x % 29 = 0 ∨ x % 31 = 0) → False := by
    intro hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h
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
    · exact hnotd 31 (by norm_num) (by omega) h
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
      Nat.ble 165282016572828 (pp5 * (p5 + 2)) ||
      Nat.ble (A * (p5 + 3)) (B * (p5 + 2)) ||
      (ok5_tail 165282016572827 pp5 A B p5 && checkP4_go pp4 A4 B4 rest)

private def checkP4_body (pp4 A4 B4 : ℕ) (ps : List ℕ) : Bool :=
  let Mp4 := 15 * B4
  let Sp4 := 30 * A4
  let c2 :=
    if Nat.blt Sp4 (2 * Mp4 + 1) then
      let B2 := (2 * Sp4) / (2 * Mp4 + 1 - Sp4)
      Nat.ble 1000000000000000000000 (Mp4 * B2 * B2)
    else true
  c2 ||
  ((Nat.ble 165282016572828 (pp4 * 1237 * (1237 + 2)) ||
    Nat.ble (A4 * (1237 + 1) * (1237 + 3)) (B4 * 1237 * (1237 + 2))) &&
   checkP4_go pp4 A4 B4 ps)

private def checkP3_go (pp3 A3 B3 : ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
      let pp4 := pp3 * p4
      let A4 := A3 * (p4 + 1)
      let B4 := B3 * p4
      Nat.ble 165282016572828 (pp4 * (p4 + 2) * (p4 + 4)) ||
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
      Nat.ble 165282016572828 (pp3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) ||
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
    (hvol : pp4 * p5 * p6 < 165282016572828)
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
        exact ok5_core (lim := 165282016572827) (by norm_num) (Nat.mul_pos hpp4_pos hp5_pos) hA5 h56 hvol hdio hok5
      · exact ih hrest hmem hpw

private lemma checkP4_body_sound {pp4 A4 B4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP4_body pp4 A4 B4 ps = true)
    (hpp4_pos : 0 < pp4)
    (hA4 : 2 ≤ A4)
    (hsort : ps.Pairwise (· < ·))
    (hp5_in : p5 ≤ 1231 → p5 ∈ ps)
    (hp5_p : p5.Prime)
    (hp5_lo : 73 ≤ p5)
    (h56 : p5 + 2 ≤ p6)
    (hvol : pp4 * p5 * p6 < 165282016572828)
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
  · have hp5_le : p5 ≤ 1231 := by
      by_contra hgt
      have hp5_cut : 1237 ≤ p5 := by
        have hnot : ∀ x, 1232 ≤ x → x ≤ 1236 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p5 (by omega) (by omega) hp5_p
      rcases hcut with hv5 | ha5
      · have hle_v : pp4 * 1237 * (1237 + 2) ≤ pp4 * p5 * p6 := by
          have := Nat.mul_le_mul hp5_cut (show 1237 + 2 ≤ p6 by omega)
          calc _ = pp4 * (1237 * (1237 + 2)) := by ring
            _ ≤ pp4 * (p5 * p6) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        exact absurd (lt_of_le_of_lt (le_trans hv5 hle_v) hvol) (Nat.lt_irrefl _)
      · have hm := abund_mono_2 (A := A4) (B := B4) (x := 1237) (u := 1237 + 2) (y := p5) (v := p6)
          (by norm_num) (by norm_num) hp5_cut (le_trans (Nat.add_le_add_right hp5_cut 2) h56)
          (by
            calc _ = A4 * (1237 + 1) * (1237 + 3) := by ring
              _ ≤ B4 * 1237 * (1237 + 2) := ha5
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
    (hp5_p : p5.Prime) (hp5_lo : 73 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 165282016572828)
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
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231)
    (hp5_lo : 73 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 165282016572828)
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
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231)
    (hp5_lo : 73 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 165282016572828)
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
    (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231)
    (hp5_lo : 73 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 165282016572828)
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

set_option maxRecDepth 2000 in private lemma primesAll_sorted : primesAll.Pairwise (· < ·) :=
  isSortedBool_sound (by rfl)

set_option maxRecDepth 2000 in private lemma ck3_73_79_83 : checkP3_body 478661 192483164160 193068393011 (primesAll.filter (fun y => Nat.blt 83 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_89 : checkP3_body 513263 206231961600 207025144313 (primesAll.filter (fun y => Nat.blt 89 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_97 : checkP3_body 559399 224563691520 225634146049 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_101 : checkP3_body 582467 233729556480 234938646917 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_103 : checkP3_body 594001 238312488960 239590897351 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_107 : checkP3_body 617069 247478353920 248895398219 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_109 : checkP3_body 628603 252061286400 253547648653 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_113 : checkP3_body 651671 261227151360 262852149521 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_127 : checkP3_body 732409 293307678720 295417902559 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_131 : checkP3_body 755477 302473543680 304722403427 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_137 : checkP3_body 790079 316222341120 318679154729 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_139 : checkP3_body 801613 320805273600 323331405163 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_149 : checkP3_body 859283 343719936000 346592657333 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_151 : checkP3_body 870817 348302868480 351244907767 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_157 : checkP3_body 905419 362051665920 365201659069 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_163 : checkP3_body 940021 375800463360 379158410371 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_167 : checkP3_body 963089 384966328320 388462911239 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_173 : checkP3_body 997691 398715125760 402419662541 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_179 : checkP3_body 1032293 412463923200 416376413843 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_181 : checkP3_body 1043827 417046855680 421028664277 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_191 : checkP3_body 1101497 439961518080 444289916447 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_193 : checkP3_body 1113031 444544450560 448942166881 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_197 : checkP3_body 1136099 453710315520 458246667749 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_199 : checkP3_body 1147633 458293248000 462898918183 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_211 : checkP3_body 1216837 485790842880 490812420787 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_223 : checkP3_body 1286041 513288437760 518725923391 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_227 : checkP3_body 1309109 522454302720 528030424259 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_229 : checkP3_body 1320643 527037235200 532682674693 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_233 : checkP3_body 1343711 536203100160 541987175561 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_239 : checkP3_body 1378313 549951897600 555943926863 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_241 : checkP3_body 1389847 554534830080 560596177297 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_251 : checkP3_body 1447517 577449492480 583857429467 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_79_257 : checkP3_body 1482119 591198289920 597814180769 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_89 : checkP3_body 539251 216543559680 217507430101 (primesAll.filter (fun y => Nat.blt 89 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_97 : checkP3_body 587723 235791876096 237058659773 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_101 : checkP3_body 611959 245416034304 246834274609 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_103 : checkP3_body 624077 250228113408 251722082027 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_107 : checkP3_body 648313 259852271616 261497696863 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_109 : checkP3_body 660431 264664350720 266385504281 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_113 : checkP3_body 684667 274288508928 276161119117 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_127 : checkP3_body 769493 307973062656 310375771043 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_131 : checkP3_body 793729 317597220864 320151385879 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_137 : checkP3_body 830083 332033458176 334814808133 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_139 : checkP3_body 842201 336845537280 339702615551 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_149 : checkP3_body 902791 360905932800 364141652641 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_151 : checkP3_body 914909 365718011904 369029460059 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_157 : checkP3_body 951263 380154249216 383692882313 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_163 : checkP3_body 987617 394590486528 398356304567 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_167 : checkP3_body 1011853 404214644736 408131919403 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_173 : checkP3_body 1048207 418650882048 422795341657 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_179 : checkP3_body 1084561 433087119360 437458763911 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_181 : checkP3_body 1096679 437899198464 442346571329 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_191 : checkP3_body 1157269 461959593984 466785608419 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_193 : checkP3_body 1169387 466771673088 471673415837 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_197 : checkP3_body 1193623 476395831296 481449030673 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_199 : checkP3_body 1205741 481207910400 486336838091 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_211 : checkP3_body 1278449 510080385024 515663682599 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_223 : checkP3_body 1351157 538952859648 544990527107 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_227 : checkP3_body 1375393 548577017856 554766141943 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_229 : checkP3_body 1387511 553389096960 559653949361 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_233 : checkP3_body 1411747 563013255168 569429564197 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_239 : checkP3_body 1448101 577449492480 584092986451 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_241 : checkP3_body 1460219 582261571584 588980793869 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_83_251 : checkP3_body 1520809 606321967104 613419830959 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_97 : checkP3_body 630209 252634152960 254195430359 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_101 : checkP3_body 656197 262945751040 264677716147 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_103 : checkP3_body 669191 268101550080 269918859041 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_107 : checkP3_body 695179 278413148160 280401144829 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_109 : checkP3_body 708173 283568947200 285642287723 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_113 : checkP3_body 734161 293880545280 296124573511 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_127 : checkP3_body 825119 329971138560 332812573769 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_131 : checkP3_body 851107 340282736640 343294859557 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_137 : checkP3_body 890089 355750133760 359018288239 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_139 : checkP3_body 903083 360905932800 364259431133 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_149 : checkP3_body 968053 386684928000 390465145603 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_151 : checkP3_body 981047 391840727040 395706288497 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_157 : checkP3_body 1020029 407308124160 411429717179 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_163 : checkP3_body 1059011 422775521280 427153145861 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_167 : checkP3_body 1084999 433087119360 437635431649 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_173 : checkP3_body 1123981 448554516480 453358860331 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_179 : checkP3_body 1162963 464021913600 469082289013 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_181 : checkP3_body 1175957 469177712640 474323431907 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_191 : checkP3_body 1240927 494956707840 500529146377 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_193 : checkP3_body 1253921 500112506880 505770289271 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_197 : checkP3_body 1279909 510424104960 516252575059 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_199 : checkP3_body 1292903 515579904000 521493717953 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_211 : checkP3_body 1370867 546514698240 552940575317 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_223 : checkP3_body 1448831 577449492480 584387432681 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_227 : checkP3_body 1474819 587761090560 594869718469 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_229 : checkP3_body 1487813 592916889600 600110861363 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_233 : checkP3_body 1513801 603228487680 610593147151 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_89_239 : checkP3_body 1552783 618695884800 626316575833 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_101 : checkP3_body 715181 286318706688 288468971531 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_103 : checkP3_body 729343 291932798976 294181228393 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_107 : checkP3_body 757667 303160983552 305605742117 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_109 : checkP3_body 771829 308775075840 311317998979 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_113 : checkP3_body 800153 320003260416 322742512703 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_127 : checkP3_body 899287 359301906432 362728310737 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_131 : checkP3_body 927611 370530091008 374152824461 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_137 : checkP3_body 970097 387372367872 391289595047 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_139 : checkP3_body 984259 392986460160 397001851909 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_149 : checkP3_body 1055069 421056921600 425563136219 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_151 : checkP3_body 1069231 426671013888 431275393081 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_157 : checkP3_body 1111717 443513290752 448412163667 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_163 : checkP3_body 1154203 460355567616 465548934253 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_167 : checkP3_body 1182527 471583752192 476973447977 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_173 : checkP3_body 1225013 488426029056 494110218563 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_179 : checkP3_body 1267499 505268305920 511246989149 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_181 : checkP3_body 1281661 510882398208 516959246011 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_191 : checkP3_body 1352471 538952859648 545520530321 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_193 : checkP3_body 1366633 544566951936 551232787183 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_197 : checkP3_body 1394957 555795136512 562657300907 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_199 : checkP3_body 1409119 561409228800 568369557769 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_211 : checkP3_body 1494091 595093782528 602643098941 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_223 : checkP3_body 1579063 628778336256 636916640113 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_97_227 : checkP3_body 1607387 640006520832 648341153837 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_103 : checkP3_body 759419 303848423424 306312413069 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_107 : checkP3_body 788911 315534901248 318208040761 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_109 : checkP3_body 803657 321378140160 324155854607 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_113 : checkP3_body 833149 333064617984 336051482299 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_127 : checkP3_body 936371 373967290368 377686179221 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_131 : checkP3_body 965863 385653768192 389581806913 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_137 : checkP3_body 1010101 403183484928 407425248451 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_139 : checkP3_body 1024847 409026723840 413373062297 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_149 : checkP3_body 1098577 438242918400 443112131527 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_151 : checkP3_body 1113323 444086157312 449059945373 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_157 : checkP3_body 1157561 461615874048 466903386911 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_163 : checkP3_body 1201799 479145590784 484746828449 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_167 : checkP3_body 1231291 490832068608 496642456141 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_173 : checkP3_body 1275529 508361785344 514485897679 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_179 : checkP3_body 1319767 525891502080 532329339217 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_181 : checkP3_body 1334513 531734740992 538277153063 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_191 : checkP3_body 1408243 560950935552 568016222293 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_193 : checkP3_body 1422989 566794174464 573964036139 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_197 : checkP3_body 1452481 578480652288 585859663831 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_199 : checkP3_body 1467227 584323891200 591807477677 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_101_211 : checkP3_body 1555703 619383324672 627494360753 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_107 : checkP3_body 804533 321721860096 324509190083 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_109 : checkP3_body 819571 327679672320 330574782421 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_113 : checkP3_body 849647 339595296768 342705967097 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_127 : checkP3_body 954913 381299982336 385165113463 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_131 : checkP3_body 984989 393215606784 397296298139 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_137 : checkP3_body 1030103 411089043456 415493075153 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_139 : checkP3_body 1045141 417046855680 421558667491 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_149 : checkP3_body 1120331 446835916800 451886629181 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_151 : checkP3_body 1135369 452793729024 457952221519 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_157 : checkP3_body 1180483 470667165696 476148998533 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_163 : checkP3_body 1225597 488540602368 494345775547 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_167 : checkP3_body 1255673 500456226816 506476960223 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_173 : checkP3_body 1300787 518329663488 524673737237 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_179 : checkP3_body 1345901 536203100160 542870514251 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_181 : checkP3_body 1360939 542160912384 548936106589 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_191 : checkP3_body 1436129 571949973504 579264068279 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_193 : checkP3_body 1451167 577907785728 585329660617 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_197 : checkP3_body 1481243 589823410176 597460845293 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_199 : checkP3_body 1496281 595781222400 603526437631 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_103_211 : checkP3_body 1586509 631528095744 639919991659 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_109 : checkP3_body 851399 340282736640 343412638049 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_113 : checkP3_body 882643 352656654336 356014936693 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_127 : checkP3_body 991997 395965366272 400122981947 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_131 : checkP3_body 1023241 408339283968 412725280591 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_137 : checkP3_body 1070107 426900160512 431628728557 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_139 : checkP3_body 1085729 433087119360 437929877879 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_149 : checkP3_body 1163839 464021913600 469435624489 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_151 : checkP3_body 1179461 470208872448 475736773811 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_157 : checkP3_body 1226327 488769748992 494640221777 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_163 : checkP3_body 1273193 507330625536 513543669743 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_167 : checkP3_body 1304437 519704543232 526145968387 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_173 : checkP3_body 1351303 538265419776 545049416353 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_179 : checkP3_body 1398169 556826296320 563952864319 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_181 : checkP3_body 1413791 563013255168 570254013641 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_191 : checkP3_body 1491901 593948049408 601759760251 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_193 : checkP3_body 1507523 600135008256 608060909573 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_197 : checkP3_body 1538767 612508925952 620663208217 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_199 : checkP3_body 1554389 618695884800 626964357539 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_107_211 : checkP3_body 1648121 655817637888 664771253471 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_113 : checkP3_body 899141 359187333120 362669421491 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_127 : checkP3_body 1010539 403298058240 407601916189 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_131 : checkP3_body 1042367 415901122560 420439771817 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_137 : checkP3_body 1090109 434805719040 439696555259 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_139 : checkP3_body 1106023 441107251200 446115483073 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_149 : checkP3_body 1185593 472614912000 478210122143 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_151 : checkP3_body 1201507 478916444160 484629049957 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_157 : checkP3_body 1249249 497821040640 503885833399 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_163 : checkP3_body 1296991 516725637120 523142616841 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_167 : checkP3_body 1328819 529328701440 535980472469 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_173 : checkP3_body 1376561 548233297920 555237255911 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_179 : checkP3_body 1424303 567137894400 574494039353 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_181 : checkP3_body 1440217 573439426560 580912967167 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_191 : checkP3_body 1519787 604947087360 613007606237 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_193 : checkP3_body 1535701 611248619520 619426534051 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_197 : checkP3_body 1567529 623851683840 632264389679 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_199 : checkP3_body 1583443 630153216000 638683317493 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_109_211 : checkP3_body 1678927 667962408960 677196884377 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_127 : checkP3_body 1047623 417963442176 422559784673 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_131 : checkP3_body 1080619 431024799744 435868754269 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_137 : checkP3_body 1130113 450616836096 455832208663 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_139 : checkP3_body 1146611 457147514880 462486693461 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_149 : checkP3_body 1229101 489800908800 495759117451 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_151 : checkP3_body 1245599 496331587584 502413602249 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_157 : checkP3_body 1295093 515923623936 522377056643 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_163 : checkP3_body 1344587 535515660288 542340511037 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_167 : checkP3_body 1377583 548577017856 555649480633 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_173 : checkP3_body 1427077 568169054208 575612935027 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_179 : checkP3_body 1476571 587761090560 595576389421 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_181 : checkP3_body 1493069 594291769344 602230874219 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_191 : checkP3_body 1575559 626945163264 635503298209 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_193 : checkP3_body 1592057 633475842048 642157783007 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_197 : checkP3_body 1625053 646537199616 655466752603 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_73_113_199 : checkP3_body 1641551 653067878400 662121237401 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_127 : checkP2_body 9271 3666345984 3739467121 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_131 : checkP2_body 9563 3780919296 3857245613 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_137 : checkP2_body 10001 3952779264 4033913351 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_139 : checkP2_body 10147 4010065920 4092802597 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_149 : checkP2_body 10877 4296499200 4387248827 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_151 : checkP2_body 11023 4353785856 4446138073 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_157 : checkP2_body 11461 4525645824 4622805811 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_163 : checkP2_body 11899 4697505792 4799473549 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_167 : checkP2_body 12191 4812079104 4917252041 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_73_173 : checkP2_body 12629 4983939072 5093919779 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_89 : checkP3_body 583573 234101145600 235384753123 (primesAll.filter (fun y => Nat.blt 89 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_97 : checkP3_body 636029 254910136320 256542933179 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_101 : checkP3_body 662257 265314631680 267122023207 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_103 : checkP3_body 675371 270516879360 272411568221 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_107 : checkP3_body 701599 280921374720 282990658249 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_109 : checkP3_body 714713 286123622400 288280203263 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_113 : checkP3_body 740941 296528117760 298859293291 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_127 : checkP3_body 832739 332943851520 335886108389 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_131 : checkP3_body 858967 343348346880 346465198417 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_137 : checkP3_body 898309 358955089920 362333833459 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_139 : checkP3_body 911423 364157337600 367623378473 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_149 : checkP3_body 976993 390168576000 394071103543 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_151 : checkP3_body 990107 395370823680 399360648557 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_157 : checkP3_body 1029449 410977566720 415229283599 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_163 : checkP3_body 1068791 426584309760 431097918641 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_167 : checkP3_body 1095019 436988805120 441677008669 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_173 : checkP3_body 1134361 452595548160 457545643711 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_179 : checkP3_body 1173703 468202291200 473414278753 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_181 : checkP3_body 1186817 473404538880 478703823767 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_191 : checkP3_body 1252387 499415777280 505151548837 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_193 : checkP3_body 1265501 504618024960 510441093851 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_197 : checkP3_body 1291729 515022520320 521020183879 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_199 : checkP3_body 1304843 520224768000 526309728893 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_211 : checkP3_body 1383527 551438254080 558046998977 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_223 : checkP3_body 1462211 582651740160 589784269061 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_227 : checkP3_body 1488439 593056235520 600363359089 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_229 : checkP3_body 1501553 598258483200 605652904103 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_83_233 : checkP3_body 1527781 608662978560 616231994131 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_97 : checkP3_body 682007 273118003200 275088205457 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_101 : checkP3_body 710131 284265676800 286432048981 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_103 : checkP3_body 724193 289839513600 292103970743 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_107 : checkP3_body 752317 300987187200 303447814267 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_109 : checkP3_body 766379 306561024000 309119736029 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_113 : checkP3_body 794503 317708697600 320463579553 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_127 : checkP3_body 892937 356725555200 360167031887 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_131 : checkP3_body 921061 367873228800 371510875411 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_137 : checkP3_body 963247 384594739200 388526640697 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_139 : checkP3_body 977309 390168576000 394198562459 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_149 : checkP3_body 1047619 418037760000 422558171269 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_151 : checkP3_body 1061681 423611596800 428230093031 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_157 : checkP3_body 1103867 440333107200 445245858317 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_163 : checkP3_body 1146053 457054617600 462261623603 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_167 : checkP3_body 1174177 468202291200 473605467127 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_173 : checkP3_body 1216363 484923801600 490621232413 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_179 : checkP3_body 1258549 501645312000 507636997699 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_181 : checkP3_body 1272611 507219148800 513308919461 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_191 : checkP3_body 1342921 535088332800 541668528271 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_193 : checkP3_body 1356983 540662169600 547340450033 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_197 : checkP3_body 1385107 551809843200 558684293557 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_199 : checkP3_body 1399169 557383680000 564356215319 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_211 : checkP3_body 1483541 590826700800 598387745891 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_89_223 : checkP3_body 1567913 624269721600 632419276463 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_101 : checkP3_body 773963 309533736960 312178750013 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_103 : checkP3_body 789289 315603025920 318360507439 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_107 : checkP3_body 819941 327741603840 330724022291 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_109 : checkP3_body 835267 333810892800 336905779717 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_113 : checkP3_body 865919 345949470720 349269294569 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_127 : checkP3_body 973201 388434493440 392541596551 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_131 : checkP3_body 1003853 400573071360 404905111403 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_137 : checkP3_body 1049831 418780938240 423450383681 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_139 : checkP3_body 1065157 424850227200 429632141107 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_149 : checkP3_body 1141787 455196672000 460540928237 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_151 : checkP3_body 1157113 461265960960 466722685663 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_157 : checkP3_body 1203091 479473827840 485267957941 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_163 : checkP3_body 1249069 497681694720 503813230219 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_167 : checkP3_body 1279721 509820272640 516176745071 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_173 : checkP3_body 1325699 528028139520 534722017349 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_179 : checkP3_body 1371677 546236006400 553267289627 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_181 : checkP3_body 1387003 552305295360 559449047053 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_191 : checkP3_body 1463633 582651740160 590357834183 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_193 : checkP3_body 1478959 588721029120 596539591609 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_197 : checkP3_body 1509611 600859607040 608903106461 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_199 : checkP3_body 1524937 606928896000 615084863887 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_97_211 : checkP3_body 1616893 643344629760 652175408443 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_103 : checkP3_body 821837 328484782080 331488775787 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_107 : checkP3_body 853753 341118812160 344362126303 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_109 : checkP3_body 869711 347435827200 350798801561 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_113 : checkP3_body 901627 360069857280 363672152077 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_127 : checkP3_body 1013333 404288962560 408728878883 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_131 : checkP3_body 1045249 416922992640 421602229399 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_137 : checkP3_body 1093123 435874037760 440912255173 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_139 : checkP3_body 1109081 442191052800 447348930431 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_149 : checkP3_body 1188871 473776128000 479532306721 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_151 : checkP3_body 1204829 480093143040 485968981979 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_157 : checkP3_body 1252703 499044188160 505279007753 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_163 : checkP3_body 1300577 517995233280 524589033527 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_167 : checkP3_body 1332493 530629263360 537462384043 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_173 : checkP3_body 1380367 549580308480 556772409817 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_179 : checkP3_body 1428241 568531353600 576082435591 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_181 : checkP3_body 1444199 574848368640 582519110849 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_191 : checkP3_body 1523989 606433443840 614702487139 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_193 : checkP3_body 1539947 612750458880 621139162397 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_197 : checkP3_body 1571863 625384488960 634012512913 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_101_199 : checkP3_body 1587821 631701504000 640449188171 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_107 : checkP3_body 870659 347807416320 351181178309 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_109 : checkP3_body 886933 354248294400 357745312483 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_113 : checkP3_body 919481 367130050560 370873580831 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_127 : checkP3_body 1033399 412216197120 416822520049 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_131 : checkP3_body 1065947 425097953280 429950788397 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_137 : checkP3_body 1114769 444420587520 449643190919 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_139 : checkP3_body 1131043 450861465600 456207325093 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_149 : checkP3_body 1212413 483065856000 489027995963 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_151 : checkP3_body 1228687 489506734080 495592130137 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_157 : checkP3_body 1277509 508829368320 515284532659 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_163 : checkP3_body 1326331 528152002560 534976935181 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_167 : checkP3_body 1358879 541033758720 548105203529 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_173 : checkP3_body 1407701 560356392960 567797606051 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_179 : checkP3_body 1456523 579679027200 587490008573 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_181 : checkP3_body 1472797 586119905280 594054142747 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_191 : checkP3_body 1554167 618324295680 626874813617 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_193 : checkP3_body 1570441 624765173760 633438947791 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_197 : checkP3_body 1602989 637646929920 646567216139 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_103_199 : checkP3_body 1619263 644087808000 653131350313 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_109 : checkP3_body 921377 367873228800 371638334327 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_113 : checkP3_body 955189 381250437120 385276438339 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_127 : checkP3_body 1073531 428070666240 433009802381 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_131 : checkP3_body 1107343 441447874560 446647906393 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_137 : checkP3_body 1158061 461513687040 467105062411 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_139 : checkP3_body 1174967 468202291200 473924114417 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_149 : checkP3_body 1259497 501645312000 508019374447 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_151 : checkP3_body 1276403 508333916160 514838426453 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_157 : checkP3_body 1327121 528399728640 535295582471 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_163 : checkP3_body 1377839 548465541120 555752738489 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_167 : checkP3_body 1411651 561842749440 569390842501 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_173 : checkP3_body 1462369 581908561920 589847998519 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_179 : checkP3_body 1513087 601974374400 610305154537 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_181 : checkP3_body 1529993 608662978560 617124206543 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_191 : checkP3_body 1614523 642105999360 651219466573 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_193 : checkP3_body 1631429 648794603520 658038518579 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_197 : checkP3_body 1665241 662171811840 671676622591 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_107_199 : checkP3_body 1682147 668860416000 678495674597 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_113 : checkP3_body 973043 388310630400 392477867093 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_127 : checkP3_body 1093597 435997900800 441103443547 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_131 : checkP3_body 1128041 449622835200 454996465391 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_137 : checkP3_body 1179707 470060236800 475835998157 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_139 : checkP3_body 1196929 476872704000 482782509079 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_149 : checkP3_body 1283039 510935040000 517515063689 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_151 : checkP3_body 1300261 517747507200 524461574611 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_157 : checkP3_body 1351927 538184908800 545301107377 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_163 : checkP3_body 1403593 558622310400 566140640143 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_167 : checkP3_body 1438037 572247244800 580033661987 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_173 : checkP3_body 1489703 592684646400 600873194753 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_179 : checkP3_body 1541369 613122048000 621712727519 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_181 : checkP3_body 1558591 619934515200 628659238441 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_191 : checkP3_body 1644701 653996851200 663391793051 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_193 : checkP3_body 1661923 660809318400 670338303973 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_197 : checkP3_body 1696367 674434252800 684231325817 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_79_109_199 : checkP3_body 1713589 681246720000 691177836739 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_113 : checkP2_body 8927 3530096640 3600714377 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_127 : checkP2_body 10033 3963617280 4046820583 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_131 : checkP2_body 10349 4087480320 4174279499 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_137 : checkP2_body 10823 4273274880 4365467873 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_139 : checkP2_body 10981 4335206400 4429197331 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_149 : checkP2_body 11771 4644864000 4747844621 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_151 : checkP2_body 11929 4706795520 4811574079 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_157 : checkP2_body 12403 4892590080 5002762453 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_163 : checkP2_body 12877 5078384640 5193950827 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_79_167 : checkP2_body 13193 5202247680 5321409743 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_97 : checkP3_body 716539 286773903360 289016722189 (primesAll.filter (fun y => Nat.blt 97 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_101 : checkP3_body 746087 298478960640 300934937537 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_103 : checkP3_body 760861 304331489280 306894045211 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_107 : checkP3_body 790409 316036546560 318812260559 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_109 : checkP3_body 805183 321889075200 324771368233 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_113 : checkP3_body 834731 333594132480 336689583581 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_127 : checkP3_body 938149 374561832960 378403337299 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_131 : checkP3_body 967697 386266890240 390321552647 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_137 : checkP3_body 1012019 403824476160 408198875669 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_139 : checkP3_body 1026793 409677004800 414157983343 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_149 : checkP3_body 1100663 438939648000 443953521713 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_151 : checkP3_body 1115437 444792176640 449912629387 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_157 : checkP3_body 1159759 462349762560 467789952409 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_163 : checkP3_body 1204081 479907348480 485667275431 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_167 : checkP3_body 1233629 491612405760 497585490779 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_173 : checkP3_body 1277951 509169991680 515462813801 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_179 : checkP3_body 1322273 526727577600 533340136823 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_181 : checkP3_body 1337047 532580106240 539299244497 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_191 : checkP3_body 1410917 561842749440 569094782867 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_193 : checkP3_body 1425691 567695278080 575053890541 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_197 : checkP3_body 1455239 579400335360 586972105889 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_199 : checkP3_body 1470013 585252864000 592931213563 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_89_211 : checkP3_body 1558657 620368035840 628685859607 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_101 : checkP3_body 813151 325010423808 327985269001 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_103 : checkP3_body 829253 331383177216 334480026803 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_107 : checkP3_body 861457 344128684032 347469542407 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_109 : checkP3_body 877559 350501437440 353964300209 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_113 : checkP3_body 909763 363246944256 366953815813 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_127 : checkP3_body 1022477 407856218112 412417120427 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_131 : checkP3_body 1054681 420601724928 425406636031 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_137 : checkP3_body 1102987 439719985152 444890909437 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_139 : checkP3_body 1119089 446092738560 451385667239 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_149 : checkP3_body 1199599 477956505600 483859456249 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_151 : checkP3_body 1215701 484329259008 490354214051 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_157 : checkP3_body 1264007 503447519232 509838487457 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_163 : checkP3_body 1312313 522565779456 529322760863 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_167 : checkP3_body 1344517 535311286272 542312276467 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_173 : checkP3_body 1392823 554429546496 561796549873 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_179 : checkP3_body 1441129 573547806720 581280823279 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_181 : checkP3_body 1457231 579920560128 587775581081 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_191 : checkP3_body 1537741 611784327168 620249370091 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_193 : checkP3_body 1553843 618157080576 626744127893 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_197 : checkP3_body 1586047 630902587392 639733643497 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_97_199 : checkP3_body 1602149 637275340800 646228401299 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_103 : checkP3_body 863449 344909021184 348273017599 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_107 : checkP3_body 896981 358174752768 361798183331 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_109 : checkP3_body 913747 364807618560 368560766197 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_113 : checkP3_body 947279 378073350144 382085931929 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_127 : checkP3_body 1064641 424503410688 429424011991 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_131 : checkP3_body 1098173 437769142272 442949177723 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_137 : checkP3_body 1148471 457667739648 463236926321 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_139 : checkP3_body 1165237 464300605440 469999509187 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_149 : checkP3_body 1249067 497464934400 503812423517 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_151 : checkP3_body 1265833 504097800192 510575006383 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_157 : checkP3_body 1316131 523996397568 530862754981 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_163 : checkP3_body 1366429 543894994944 551150503579 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_167 : checkP3_body 1399961 557160726528 564675669311 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_173 : checkP3_body 1450259 577059323904 584963417909 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_179 : checkP3_body 1500557 596957921280 605251166507 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_181 : checkP3_body 1517323 603590787072 612013749373 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_191 : checkP3_body 1601153 636755116032 645826663703 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_193 : checkP3_body 1617919 643387981824 652589246569 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_197 : checkP3_body 1651451 656653713408 666114412301 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_101_199 : checkP3_body 1668217 663286579200 672876995167 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_107 : checkP3_body 914743 365197787136 368962503793 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_109 : checkP3_body 931841 371960709120 375858999191 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_113 : checkP3_body 966037 385486553088 389651989987 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_127 : checkP3_body 1085723 432827006976 437927457773 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_131 : checkP3_body 1119919 446352850944 451720448569 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_137 : checkP3_body 1171213 466641616896 472409934763 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_139 : checkP3_body 1188311 473404538880 479306430161 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_149 : checkP3_body 1273801 507219148800 513788907151 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_151 : checkP3_body 1290899 513982070784 520685402549 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_157 : checkP3_body 1342193 534270836736 541374888743 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_163 : checkP3_body 1393487 554559602688 562064374937 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_167 : checkP3_body 1427683 568085446656 575857365733 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_173 : checkP3_body 1478977 588374212608 596546851927 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_179 : checkP3_body 1530271 608662978560 617236338121 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_181 : checkP3_body 1547369 615425900544 624132833519 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_191 : checkP3_body 1632859 649240510464 658615310509 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_193 : checkP3_body 1649957 656003432448 665511805907 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_197 : checkP3_body 1684153 669529276416 679304796703 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_103_199 : checkP3_body 1701251 676292198400 686201292101 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_109 : checkP3_body 968029 386266890240 390455465179 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_113 : checkP3_body 1003553 400312958976 404784106103 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_127 : checkP3_body 1127887 449474199552 454934349337 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_131 : checkP3_body 1163411 463520268288 469262990261 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_137 : checkP3_body 1216697 484589371392 490755951647 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_139 : checkP3_body 1234459 491612405760 497920272109 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_149 : checkP3_body 1323269 526727577600 533741874419 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_151 : checkP3_body 1341031 533750611968 540906194881 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_157 : checkP3_body 1394317 554819715072 562399156267 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_163 : checkP3_body 1447603 575888818176 583892117653 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_167 : checkP3_body 1483127 589934886912 598220758577 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_173 : checkP3_body 1536413 611003990016 619713719963 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_179 : checkP3_body 1589699 632073093120 641206681349 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_181 : checkP3_body 1607461 639096127488 648371001811 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_191 : checkP3_body 1696271 674211299328 684192604121 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_193 : checkP3_body 1714033 681234333696 691356924583 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_107_197 : checkP3_body 1749557 695280402432 705685565507 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_113 : checkP3_body 1022311 407726161920 412350164161 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_127 : checkP3_body 1148969 457797795840 463437795119 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_131 : checkP3_body 1185157 472103976960 478034261107 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_137 : checkP3_body 1239439 493563248640 499928960089 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_139 : checkP3_body 1257533 500716339200 507227193083 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_149 : checkP3_body 1348003 536481792000 543718358053 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_151 : checkP3_body 1366097 543634882560 551016591047 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_157 : checkP3_body 1420379 565094154240 572911290029 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_163 : checkP3_body 1474661 586553425920 594805989011 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_167 : checkP3_body 1510849 600859607040 609402454999 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_173 : checkP3_body 1565131 622318878720 631297153981 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_179 : checkP3_body 1619413 643778150400 653191852963 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_181 : checkP3_body 1637507 650931240960 660490085957 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_191 : checkP3_body 1727977 686696693760 696981250927 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_83_109_193 : checkP3_body 1746071 693849784320 704279483921 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_113 : checkP2_body 9379 3706601472 3783029029 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_127 : checkP2_body 10541 4161798144 4251722891 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_131 : checkP2_body 10873 4291854336 4385635423 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_137 : checkP2_body 11371 4486938624 4586504221 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_139 : checkP2_body 11537 4551966720 4653460487 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_149 : checkP2_body 12367 4877107200 4988241817 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_151 : checkP2_body 12533 4942135296 5055198083 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_157 : checkP2_body 13031 5137219584 5256066881 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_83_163 : checkP2_body 13529 5332303872 5456935679 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_101 : checkP3_body 871933 348225454080 351695047483 (primesAll.filter (fun y => Nat.blt 101 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_103 : checkP3_body 889199 355053404160 358659305849 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_107 : checkP3_body 923731 368709304320 372587822581 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_109 : checkP3_body 940997 375537254400 379552080947 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_113 : checkP3_body 975529 389193154560 393480597679 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_127 : checkP3_body 1096391 436988805120 442230406241 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_131 : checkP3_body 1130923 450644705280 456158922973 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_137 : checkP3_body 1182721 471128555520 477051698071 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_139 : checkP3_body 1199987 477956505600 484015956437 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_149 : checkP3_body 1286317 512096256000 518837248267 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_151 : checkP3_body 1303583 518924206080 525801506633 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_157 : checkP3_body 1355381 539408056320 546694281731 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_163 : checkP3_body 1407179 559891906560 567587056829 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_167 : checkP3_body 1441711 573547806720 581515573561 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_173 : checkP3_body 1493509 594031656960 602408348659 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_179 : checkP3_body 1545307 614515507200 623301123757 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_181 : checkP3_body 1562573 621343457280 630265382123 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_191 : checkP3_body 1648903 655483207680 665086673953 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_193 : checkP3_body 1666169 662311157760 672050932319 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_97_197 : checkP3_body 1700701 675967057920 685979449051 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_103 : checkP3_body 925867 369545379840 373449380317 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_107 : checkP3_body 961823 383758663680 387952268873 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_109 : checkP3_body 979801 390865305600 395203713151 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_113 : checkP3_body 1015757 405078589440 409706601707 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_127 : checkP3_body 1141603 454825082880 460466711653 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_131 : checkP3_body 1177559 469038366720 474969600209 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_137 : checkP3_body 1231493 490358292480 496723933043 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_139 : checkP3_body 1249471 497464934400 503975377321 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_149 : checkP3_body 1339361 532998144000 540232598711 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_151 : checkP3_body 1357339 540104785920 547484042989 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_157 : checkP3_body 1411273 561424711680 569238375823 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_163 : checkP3_body 1465207 582744637440 590992708657 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_167 : checkP3_body 1501163 596957921280 605495597213 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_173 : checkP3_body 1555097 618277847040 627249930047 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_179 : checkP3_body 1609031 639597772800 649004262881 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_181 : checkP3_body 1627009 646704414720 656255707159 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_191 : checkP3_body 1716899 682237624320 692512928549 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_101_193 : checkP3_body 1734877 689344266240 699764372827 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_107 : checkP3_body 980869 391283343360 395634492019 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_109 : checkP3_body 999203 398529331200 403029529253 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_113 : checkP3_body 1035871 413021306880 417819603721 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_127 : checkP3_body 1164209 463743221760 469584864359 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_131 : checkP3_body 1200877 478235197440 484374938827 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_137 : checkP3_body 1255879 499973160960 506560050529 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_139 : checkP3_body 1274213 507219148800 513955087763 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_149 : checkP3_body 1365883 543449088000 550930273933 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_151 : checkP3_body 1384217 550695075840 558325311167 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_157 : checkP3_body 1439219 572433039360 580510422869 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_163 : checkP3_body 1494221 594171002880 602695534571 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_167 : checkP3_body 1530889 608662978560 617485609039 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_173 : checkP3_body 1585891 630400942080 639670720741 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_179 : checkP3_body 1640893 652138905600 661855832443 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_181 : checkP3_body 1659227 659384893440 669250869677 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_103_191 : checkP3_body 1750897 695614832640 706226055847 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_109 : checkP3_body 1038007 413857382400 418681161457 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_113 : checkP3_body 1076099 428906741760 434045607749 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_127 : checkP3_body 1209421 481579499520 487821169771 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_131 : checkP3_body 1247513 496628858880 503185616063 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_137 : checkP3_body 1304651 519202897920 526232285501 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_139 : checkP3_body 1323697 526727577600 533914508647 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_149 : checkP3_body 1418927 564350976000 572325624377 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_151 : checkP3_body 1437973 571875655680 580007847523 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_157 : checkP3_body 1495111 594449694720 603054516961 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_163 : checkP3_body 1552249 617023733760 626101186399 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_167 : checkP3_body 1590341 632073093120 641465632691 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_173 : checkP3_body 1647479 654647132160 664512302129 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_179 : checkP3_body 1704617 677221171200 687558971567 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_89_107_181 : checkP3_body 1723663 684745850880 695241194713 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_109 : checkP2_body 9701 3832012800 3912908051 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_113 : checkP2_body 10057 3971358720 4056501007 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_127 : checkP2_body 11303 4459069440 4559076353 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_131 : checkP2_body 11659 4598415360 4702669309 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_137 : checkP2_body 12193 4807434240 4918058743 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_139 : checkP2_body 12371 4877107200 4989855221 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_149 : checkP2_body 13261 5225472000 5348837611 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_151 : checkP2_body 13439 5295144960 5420634089 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_89_157 : checkP2_body 13973 5504163840 5636023523 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_103 : checkP3_body 1009091 402393858048 407017863941 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_107 : checkP3_body 1048279 417870544896 422824382929 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_109 : checkP3_body 1067873 425608888320 430727642423 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_113 : checkP3_body 1107061 441085575168 446534161411 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_127 : checkP3_body 1244219 495253979136 501856977869 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_131 : checkP3_body 1283407 510730665984 517663496857 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_137 : checkP3_body 1342189 533945696256 541373275339 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_139 : checkP3_body 1361783 541684039680 549276534833 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_149 : checkP3_body 1459753 580375756800 588792832303 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_151 : checkP3_body 1479347 588114100224 596696091797 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_157 : checkP3_body 1538129 611329130496 620405870279 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_163 : checkP3_body 1596911 634544160768 644115648761 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_167 : checkP3_body 1636099 650020847616 659922167749 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_173 : checkP3_body 1694881 673235877888 683631946231 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_179 : checkP3_body 1753663 696450908160 707341724713 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_181 : checkP3_body 1773257 704189251584 715244984207 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_107 : checkP3_body 1069037 426064084992 431197142987 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_109 : checkP3_body 1089019 433954160640 439256902669 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_113 : checkP3_body 1128983 449734311936 455376422033 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_127 : checkP3_body 1268857 504964841472 511794739807 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_131 : checkP3_body 1308821 520744992768 527914259171 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_137 : checkP3_body 1368767 544415219712 552093538217 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_139 : checkP3_body 1388749 552305295360 560153297899 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_149 : checkP3_body 1488659 591755673600 600452096309 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_151 : checkP3_body 1508641 599645749248 608511855991 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_157 : checkP3_body 1568587 623315976192 632691135037 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_163 : checkP3_body 1628533 646986203136 656870414083 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_167 : checkP3_body 1668497 662766354432 672989933447 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_173 : checkP3_body 1728443 686436581376 697169212493 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_179 : checkP3_body 1788389 710106808320 721348491539 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_181 : checkP3_body 1808371 717996883968 729408251221 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_107 : checkP2_body 10379 4096770048 4186380029 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_109 : checkP2_body 10573 4172636160 4264630123 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_113 : checkP2_body 10961 4324368384 4421130311 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_127 : checkP2_body 12319 4855431168 4968880969 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_131 : checkP2_body 12707 5007163392 5125381157 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_137 : checkP2_body 13289 5234761728 5360131439 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_139 : checkP2_body 13483 5310627840 5438381533 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_149 : checkP2_body 14453 5689958400 5829632003 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_151 : checkP2_body 14647 5765824512 5907882097 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_157 : checkP2_body 15229 5993422848 6142632379 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_103 : checkP2_body 10403 4106059776 4196060453 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_107 : checkP2_body 10807 4263985152 4359014257 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_109 : checkP2_body 11009 4342947840 4440491159 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_113 : checkP2_body 11413 4500873216 4603444963 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_127 : checkP2_body 12827 5053612032 5173783277 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_131 : checkP2_body 13231 5211537408 5336737081 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_137 : checkP2_body 13837 5448425472 5581167787 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_139 : checkP2_body 14039 5527388160 5662644689 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_149 : checkP2_body 15049 5922201600 6070029199 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_151 : checkP2_body 15251 6001164288 6151506101 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_107 : checkP2_body 11021 4347592704 4445331371 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_109 : checkP2_body 11227 4428103680 4528421677 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_113 : checkP2_body 11639 4589125632 4694602289 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_127 : checkP2_body 13081 5152702464 5276234431 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_131 : checkP2_body 13493 5313724416 5442415043 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_137 : checkP2_body 14111 5555257344 5691685961 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_139 : checkP2_body 14317 5635768320 5774776267 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_149 : checkP2_body 15347 6038323200 6190227797 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_151 : checkP2_body 15553 6118834176 6273318103 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_109 : checkP2_body 11663 4598415360 4704282713 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_113 : checkP2_body 12091 4765630464 4876916941 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_127 : checkP2_body 13589 5350883328 5481136739 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_131 : checkP2_body 14017 5518098432 5653770967 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_137 : checkP2_body 14659 5768921088 5912722309 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_139 : checkP2_body 14873 5852528640 5999039423 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_149 : checkP2_body 15943 6270566400 6430624993 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_151 : checkP2_body 16157 6354173952 6516942107 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_113 : checkP2_body 12317 4853882880 4968074267 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_127 : checkP2_body 13843 5449973760 5583587893 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_131 : checkP2_body 14279 5620285440 5759448929 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_137 : checkP2_body 14933 5875752960 6023240483 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_139 : checkP2_body 15151 5960908800 6111171001 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_149 : checkP2_body 16241 6386688000 6550823591 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_151 : checkP2_body 16459 6471843840 6638754109 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_127 : checkP2_body 14351 5648154624 5788490201 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_131 : checkP2_body 14803 5824659456 5970804853 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_137 : checkP2_body 15481 6089416704 6244276831 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_139 : checkP2_body 15707 6177669120 6335434157 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_149 : checkP2_body 16837 6618931200 6791220787 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_131 : checkP2_body 16637 6539968512 6710550587 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_137 : checkP2_body 17399 6837239808 7017904049 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_139 : checkP2_body 17653 6936330240 7120355203 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_137 : checkP2_body 17947 7050903552 7238940397 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_139 : checkP2_body 18209 7153090560 7344618359 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl

private lemma p1_le_max {p1 p2 p3 p4 p5 p6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hdio : 387072 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) :
    p1 ≤ 131 := by
  by_contra hgt
  have hb1 : 137 ≤ p1 := by
    have hnot : ∀ x, 132 ≤ x → x ≤ 136 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1
  have hb2 : 139 ≤ p2 := by
    have : p2 ≠ 138 := fun h => by subst h; norm_num at hp2
    omega
  have hb3 : 149 ≤ p3 := by
    have hnot : ∀ x, 140 ≤ x → x ≤ 148 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p3 (by omega) (by omega) hp3
  have hb4 : 151 ≤ p4 := by
    have : p4 ≠ 150 := fun h => by subst h; norm_num at hp4
    omega
  have hb5 : 157 ≤ p5 := by
    have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5
  have hb6 : 163 ≤ p6 := by
    have hnot : ∀ x, 158 ≤ x → x ≤ 162 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p6 (by omega) (by omega) hp6
  have hcoef : 387072 * (11414132352000) ≤ 403351 * (10964424463087) := by norm_num
  have hm := abund_mono_6 (A := 387072) (B := 403351)
    (x1 := 137) (x2 := 139) (x3 := 149) (x4 := 151) (x5 := 157) (x6 := 163)
    (y1 := p1) (y2 := p2) (y3 := p3) (y4 := p4) (y5 := p5) (y6 := p6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb1 hb2 hb3 hb4 hb5 hb6 (by convert hcoef using 1)
  rw [hdio] at hm
  exact Nat.not_succ_le_self _ hm

private lemma kill_p1_73 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 73 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 73 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (73 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (73 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 73 * p2 → A2 = 387072 * ((73 + 1) * (p2 + 1)) → B2 = 403351 * (73 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((73 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (73 * p2) * p3 * p4 * p5 * p6) = 6050265 * (73 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((73 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (73 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (73 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 73 * p2 * p3 → A3 = 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 403351 * (73 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (73 * p2 * p3) * p4 * p5 * p6) = 6050265 * (73 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (73 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (73 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 173 := by
    by_contra hgt
    have hb2 : 179 ≤ p2 := by
      have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (74 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) ≤
        403351 * (73 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := by norm_num
    have hb3 : 179 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 179 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 179 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 179 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 28643328) (B := 29444623)
      (x1 := 179) (x2 := 179 + 2) (x3 := 179 + 4) (x4 := 179 + 6) (x5 := 179 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (74 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) := by ring
            _ ≤ 403351 * (73 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((73 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (73 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 28643328 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 29444623 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 173 ≤ 1231))
    have hlt12 : 73 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 73 x && Nat.ble x 173) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 73 x && Nat.ble x 173) = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 79 ∨ p2 = 83 ∨ p2 = 89 ∨ p2 = 97 ∨ p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2291466240 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          2326125217 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2291466240) (B := 2326125217)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (79 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 79 * p3 * p4 * p5 * p6) := by
        calc _ = 2291466240 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2326125217 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 1231))
      have hlt23 : 79 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 79 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 79 x && Nat.ble x 257) = [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 83 ∨ p3 = 89 ∨ p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_79_83 rfl rfl rfl
    · exact hkill3 ck3_73_79_89 rfl rfl rfl
    · exact hkill3 ck3_73_79_97 rfl rfl rfl
    · exact hkill3 ck3_73_79_101 rfl rfl rfl
    · exact hkill3 ck3_73_79_103 rfl rfl rfl
    · exact hkill3 ck3_73_79_107 rfl rfl rfl
    · exact hkill3 ck3_73_79_109 rfl rfl rfl
    · exact hkill3 ck3_73_79_113 rfl rfl rfl
    · exact hkill3 ck3_73_79_127 rfl rfl rfl
    · exact hkill3 ck3_73_79_131 rfl rfl rfl
    · exact hkill3 ck3_73_79_137 rfl rfl rfl
    · exact hkill3 ck3_73_79_139 rfl rfl rfl
    · exact hkill3 ck3_73_79_149 rfl rfl rfl
    · exact hkill3 ck3_73_79_151 rfl rfl rfl
    · exact hkill3 ck3_73_79_157 rfl rfl rfl
    · exact hkill3 ck3_73_79_163 rfl rfl rfl
    · exact hkill3 ck3_73_79_167 rfl rfl rfl
    · exact hkill3 ck3_73_79_173 rfl rfl rfl
    · exact hkill3 ck3_73_79_179 rfl rfl rfl
    · exact hkill3 ck3_73_79_181 rfl rfl rfl
    · exact hkill3 ck3_73_79_191 rfl rfl rfl
    · exact hkill3 ck3_73_79_193 rfl rfl rfl
    · exact hkill3 ck3_73_79_197 rfl rfl rfl
    · exact hkill3 ck3_73_79_199 rfl rfl rfl
    · exact hkill3 ck3_73_79_211 rfl rfl rfl
    · exact hkill3 ck3_73_79_223 rfl rfl rfl
    · exact hkill3 ck3_73_79_227 rfl rfl rfl
    · exact hkill3 ck3_73_79_229 rfl rfl rfl
    · exact hkill3 ck3_73_79_233 rfl rfl rfl
    · exact hkill3 ck3_73_79_239 rfl rfl rfl
    · exact hkill3 ck3_73_79_241 rfl rfl rfl
    · exact hkill3 ck3_73_79_251 rfl rfl rfl
    · exact hkill3 ck3_73_79_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2406039552 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          2443903709 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2406039552) (B := 2443903709)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (83 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 83 * p3 * p4 * p5 * p6) := by
        calc _ = 2406039552 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2443903709 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 1231))
      have hlt23 : 83 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 251) = [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 89 ∨ p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_83_89 rfl rfl rfl
    · exact hkill3 ck3_73_83_97 rfl rfl rfl
    · exact hkill3 ck3_73_83_101 rfl rfl rfl
    · exact hkill3 ck3_73_83_103 rfl rfl rfl
    · exact hkill3 ck3_73_83_107 rfl rfl rfl
    · exact hkill3 ck3_73_83_109 rfl rfl rfl
    · exact hkill3 ck3_73_83_113 rfl rfl rfl
    · exact hkill3 ck3_73_83_127 rfl rfl rfl
    · exact hkill3 ck3_73_83_131 rfl rfl rfl
    · exact hkill3 ck3_73_83_137 rfl rfl rfl
    · exact hkill3 ck3_73_83_139 rfl rfl rfl
    · exact hkill3 ck3_73_83_149 rfl rfl rfl
    · exact hkill3 ck3_73_83_151 rfl rfl rfl
    · exact hkill3 ck3_73_83_157 rfl rfl rfl
    · exact hkill3 ck3_73_83_163 rfl rfl rfl
    · exact hkill3 ck3_73_83_167 rfl rfl rfl
    · exact hkill3 ck3_73_83_173 rfl rfl rfl
    · exact hkill3 ck3_73_83_179 rfl rfl rfl
    · exact hkill3 ck3_73_83_181 rfl rfl rfl
    · exact hkill3 ck3_73_83_191 rfl rfl rfl
    · exact hkill3 ck3_73_83_193 rfl rfl rfl
    · exact hkill3 ck3_73_83_197 rfl rfl rfl
    · exact hkill3 ck3_73_83_199 rfl rfl rfl
    · exact hkill3 ck3_73_83_211 rfl rfl rfl
    · exact hkill3 ck3_73_83_223 rfl rfl rfl
    · exact hkill3 ck3_73_83_227 rfl rfl rfl
    · exact hkill3 ck3_73_83_229 rfl rfl rfl
    · exact hkill3 ck3_73_83_233 rfl rfl rfl
    · exact hkill3 ck3_73_83_239 rfl rfl rfl
    · exact hkill3 ck3_73_83_241 rfl rfl rfl
    · exact hkill3 ck3_73_83_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 239 := by
      by_contra hgt
      have hb3 : 241 ≤ p3 := by
        have hne : p3 ≠ 240 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 2577899520 * ((241 + 1) * (241 + 3) * (241 + 5) * (241 + 7)) ≤
          2620571447 * (241 * (241 + 2) * (241 + 4) * (241 + 6)) := by norm_num
      have hb4 : 241 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 241 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 241 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2577899520) (B := 2620571447)
        (x1 := 241) (x2 := 241 + 2) (x3 := 241 + 4) (x4 := 241 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (89 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 89 * p3 * p4 * p5 * p6) := by
        calc _ = 2577899520 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2620571447 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 239 ≤ 1231))
      have hlt23 : 89 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 239) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 239) = [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_89_97 rfl rfl rfl
    · exact hkill3 ck3_73_89_101 rfl rfl rfl
    · exact hkill3 ck3_73_89_103 rfl rfl rfl
    · exact hkill3 ck3_73_89_107 rfl rfl rfl
    · exact hkill3 ck3_73_89_109 rfl rfl rfl
    · exact hkill3 ck3_73_89_113 rfl rfl rfl
    · exact hkill3 ck3_73_89_127 rfl rfl rfl
    · exact hkill3 ck3_73_89_131 rfl rfl rfl
    · exact hkill3 ck3_73_89_137 rfl rfl rfl
    · exact hkill3 ck3_73_89_139 rfl rfl rfl
    · exact hkill3 ck3_73_89_149 rfl rfl rfl
    · exact hkill3 ck3_73_89_151 rfl rfl rfl
    · exact hkill3 ck3_73_89_157 rfl rfl rfl
    · exact hkill3 ck3_73_89_163 rfl rfl rfl
    · exact hkill3 ck3_73_89_167 rfl rfl rfl
    · exact hkill3 ck3_73_89_173 rfl rfl rfl
    · exact hkill3 ck3_73_89_179 rfl rfl rfl
    · exact hkill3 ck3_73_89_181 rfl rfl rfl
    · exact hkill3 ck3_73_89_191 rfl rfl rfl
    · exact hkill3 ck3_73_89_193 rfl rfl rfl
    · exact hkill3 ck3_73_89_197 rfl rfl rfl
    · exact hkill3 ck3_73_89_199 rfl rfl rfl
    · exact hkill3 ck3_73_89_211 rfl rfl rfl
    · exact hkill3 ck3_73_89_223 rfl rfl rfl
    · exact hkill3 ck3_73_89_227 rfl rfl rfl
    · exact hkill3 ck3_73_89_229 rfl rfl rfl
    · exact hkill3 ck3_73_89_233 rfl rfl rfl
    · exact hkill3 ck3_73_89_239 rfl rfl rfl
  · have hp3_le : p3 ≤ 227 := by
      by_contra hgt
      have hb3 : 229 ≤ p3 := by
        have hne : p3 ≠ 228 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 2807046144 * ((229 + 1) * (229 + 3) * (229 + 5) * (229 + 7)) ≤
          2856128431 * (229 * (229 + 2) * (229 + 4) * (229 + 6)) := by norm_num
      have hb4 : 229 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 229 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 229 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2807046144) (B := 2856128431)
        (x1 := 229) (x2 := 229 + 2) (x3 := 229 + 4) (x4 := 229 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (97 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 97 * p3 * p4 * p5 * p6) := by
        calc _ = 2807046144 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2856128431 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 227 ≤ 1231))
      have hlt23 : 97 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 227) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 227) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_97_101 rfl rfl rfl
    · exact hkill3 ck3_73_97_103 rfl rfl rfl
    · exact hkill3 ck3_73_97_107 rfl rfl rfl
    · exact hkill3 ck3_73_97_109 rfl rfl rfl
    · exact hkill3 ck3_73_97_113 rfl rfl rfl
    · exact hkill3 ck3_73_97_127 rfl rfl rfl
    · exact hkill3 ck3_73_97_131 rfl rfl rfl
    · exact hkill3 ck3_73_97_137 rfl rfl rfl
    · exact hkill3 ck3_73_97_139 rfl rfl rfl
    · exact hkill3 ck3_73_97_149 rfl rfl rfl
    · exact hkill3 ck3_73_97_151 rfl rfl rfl
    · exact hkill3 ck3_73_97_157 rfl rfl rfl
    · exact hkill3 ck3_73_97_163 rfl rfl rfl
    · exact hkill3 ck3_73_97_167 rfl rfl rfl
    · exact hkill3 ck3_73_97_173 rfl rfl rfl
    · exact hkill3 ck3_73_97_179 rfl rfl rfl
    · exact hkill3 ck3_73_97_181 rfl rfl rfl
    · exact hkill3 ck3_73_97_191 rfl rfl rfl
    · exact hkill3 ck3_73_97_193 rfl rfl rfl
    · exact hkill3 ck3_73_97_197 rfl rfl rfl
    · exact hkill3 ck3_73_97_199 rfl rfl rfl
    · exact hkill3 ck3_73_97_211 rfl rfl rfl
    · exact hkill3 ck3_73_97_223 rfl rfl rfl
    · exact hkill3 ck3_73_97_227 rfl rfl rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2921619456 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          2973906923 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2921619456) (B := 2973906923)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 2921619456 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2973906923 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 211) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_101_103 rfl rfl rfl
    · exact hkill3 ck3_73_101_107 rfl rfl rfl
    · exact hkill3 ck3_73_101_109 rfl rfl rfl
    · exact hkill3 ck3_73_101_113 rfl rfl rfl
    · exact hkill3 ck3_73_101_127 rfl rfl rfl
    · exact hkill3 ck3_73_101_131 rfl rfl rfl
    · exact hkill3 ck3_73_101_137 rfl rfl rfl
    · exact hkill3 ck3_73_101_139 rfl rfl rfl
    · exact hkill3 ck3_73_101_149 rfl rfl rfl
    · exact hkill3 ck3_73_101_151 rfl rfl rfl
    · exact hkill3 ck3_73_101_157 rfl rfl rfl
    · exact hkill3 ck3_73_101_163 rfl rfl rfl
    · exact hkill3 ck3_73_101_167 rfl rfl rfl
    · exact hkill3 ck3_73_101_173 rfl rfl rfl
    · exact hkill3 ck3_73_101_179 rfl rfl rfl
    · exact hkill3 ck3_73_101_181 rfl rfl rfl
    · exact hkill3 ck3_73_101_191 rfl rfl rfl
    · exact hkill3 ck3_73_101_193 rfl rfl rfl
    · exact hkill3 ck3_73_101_197 rfl rfl rfl
    · exact hkill3 ck3_73_101_199 rfl rfl rfl
    · exact hkill3 ck3_73_101_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2978906112 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3032796169 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2978906112) (B := 3032796169)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 2978906112 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3032796169 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 211) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_103_107 rfl rfl rfl
    · exact hkill3 ck3_73_103_109 rfl rfl rfl
    · exact hkill3 ck3_73_103_113 rfl rfl rfl
    · exact hkill3 ck3_73_103_127 rfl rfl rfl
    · exact hkill3 ck3_73_103_131 rfl rfl rfl
    · exact hkill3 ck3_73_103_137 rfl rfl rfl
    · exact hkill3 ck3_73_103_139 rfl rfl rfl
    · exact hkill3 ck3_73_103_149 rfl rfl rfl
    · exact hkill3 ck3_73_103_151 rfl rfl rfl
    · exact hkill3 ck3_73_103_157 rfl rfl rfl
    · exact hkill3 ck3_73_103_163 rfl rfl rfl
    · exact hkill3 ck3_73_103_167 rfl rfl rfl
    · exact hkill3 ck3_73_103_173 rfl rfl rfl
    · exact hkill3 ck3_73_103_179 rfl rfl rfl
    · exact hkill3 ck3_73_103_181 rfl rfl rfl
    · exact hkill3 ck3_73_103_191 rfl rfl rfl
    · exact hkill3 ck3_73_103_193 rfl rfl rfl
    · exact hkill3 ck3_73_103_197 rfl rfl rfl
    · exact hkill3 ck3_73_103_199 rfl rfl rfl
    · exact hkill3 ck3_73_103_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3093479424 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3150574661 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3093479424) (B := 3150574661)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 3093479424 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3150574661 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 211) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_107_109 rfl rfl rfl
    · exact hkill3 ck3_73_107_113 rfl rfl rfl
    · exact hkill3 ck3_73_107_127 rfl rfl rfl
    · exact hkill3 ck3_73_107_131 rfl rfl rfl
    · exact hkill3 ck3_73_107_137 rfl rfl rfl
    · exact hkill3 ck3_73_107_139 rfl rfl rfl
    · exact hkill3 ck3_73_107_149 rfl rfl rfl
    · exact hkill3 ck3_73_107_151 rfl rfl rfl
    · exact hkill3 ck3_73_107_157 rfl rfl rfl
    · exact hkill3 ck3_73_107_163 rfl rfl rfl
    · exact hkill3 ck3_73_107_167 rfl rfl rfl
    · exact hkill3 ck3_73_107_173 rfl rfl rfl
    · exact hkill3 ck3_73_107_179 rfl rfl rfl
    · exact hkill3 ck3_73_107_181 rfl rfl rfl
    · exact hkill3 ck3_73_107_191 rfl rfl rfl
    · exact hkill3 ck3_73_107_193 rfl rfl rfl
    · exact hkill3 ck3_73_107_197 rfl rfl rfl
    · exact hkill3 ck3_73_107_199 rfl rfl rfl
    · exact hkill3 ck3_73_107_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3150766080 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3209463907 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3150766080) (B := 3209463907)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 3150766080 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3209463907 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 211) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_109_113 rfl rfl rfl
    · exact hkill3 ck3_73_109_127 rfl rfl rfl
    · exact hkill3 ck3_73_109_131 rfl rfl rfl
    · exact hkill3 ck3_73_109_137 rfl rfl rfl
    · exact hkill3 ck3_73_109_139 rfl rfl rfl
    · exact hkill3 ck3_73_109_149 rfl rfl rfl
    · exact hkill3 ck3_73_109_151 rfl rfl rfl
    · exact hkill3 ck3_73_109_157 rfl rfl rfl
    · exact hkill3 ck3_73_109_163 rfl rfl rfl
    · exact hkill3 ck3_73_109_167 rfl rfl rfl
    · exact hkill3 ck3_73_109_173 rfl rfl rfl
    · exact hkill3 ck3_73_109_179 rfl rfl rfl
    · exact hkill3 ck3_73_109_181 rfl rfl rfl
    · exact hkill3 ck3_73_109_191 rfl rfl rfl
    · exact hkill3 ck3_73_109_193 rfl rfl rfl
    · exact hkill3 ck3_73_109_197 rfl rfl rfl
    · exact hkill3 ck3_73_109_199 rfl rfl rfl
    · exact hkill3 ck3_73_109_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3265339392 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3327242399 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3265339392) (B := 3327242399)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((73 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (73 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 3265339392 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3327242399 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 199) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_73_113_127 rfl rfl rfl
    · exact hkill3 ck3_73_113_131 rfl rfl rfl
    · exact hkill3 ck3_73_113_137 rfl rfl rfl
    · exact hkill3 ck3_73_113_139 rfl rfl rfl
    · exact hkill3 ck3_73_113_149 rfl rfl rfl
    · exact hkill3 ck3_73_113_151 rfl rfl rfl
    · exact hkill3 ck3_73_113_157 rfl rfl rfl
    · exact hkill3 ck3_73_113_163 rfl rfl rfl
    · exact hkill3 ck3_73_113_167 rfl rfl rfl
    · exact hkill3 ck3_73_113_173 rfl rfl rfl
    · exact hkill3 ck3_73_113_179 rfl rfl rfl
    · exact hkill3 ck3_73_113_181 rfl rfl rfl
    · exact hkill3 ck3_73_113_191 rfl rfl rfl
    · exact hkill3 ck3_73_113_193 rfl rfl rfl
    · exact hkill3 ck3_73_113_197 rfl rfl rfl
    · exact hkill3 ck3_73_113_199 rfl rfl rfl
  · exact hkill2 ck_73_127 rfl rfl rfl
  · exact hkill2 ck_73_131 rfl rfl rfl
  · exact hkill2 ck_73_137 rfl rfl rfl
  · exact hkill2 ck_73_139 rfl rfl rfl
  · exact hkill2 ck_73_149 rfl rfl rfl
  · exact hkill2 ck_73_151 rfl rfl rfl
  · exact hkill2 ck_73_157 rfl rfl rfl
  · exact hkill2 ck_73_163 rfl rfl rfl
  · exact hkill2 ck_73_167 rfl rfl rfl
  · exact hkill2 ck_73_173 rfl rfl rfl

private lemma kill_p1_79 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 79 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 79 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (79 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (79 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 79 * p2 → A2 = 387072 * ((79 + 1) * (p2 + 1)) → B2 = 403351 * (79 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((79 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (79 * p2) * p3 * p4 * p5 * p6) = 6050265 * (79 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((79 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (79 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (79 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 79 * p2 * p3 → A3 = 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 403351 * (79 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (79 * p2 * p3) * p4 * p5 * p6) = 6050265 * (79 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (79 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (79 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 167 := by
    by_contra hgt
    have hb2 : 173 ≤ p2 := by
      have hnot : ∀ x, 168 ≤ x → x ≤ 172 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (80 * (173 + 1) * (173 + 3) * (173 + 5) * (173 + 7) * (173 + 9)) ≤
        403351 * (79 * 173 * (173 + 2) * (173 + 4) * (173 + 6) * (173 + 8)) := by norm_num
    have hb3 : 173 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 173 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 173 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 173 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 30965760) (B := 31864729)
      (x1 := 173) (x2 := 173 + 2) (x3 := 173 + 4) (x4 := 173 + 6) (x5 := 173 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (80 * (173 + 1) * (173 + 3) * (173 + 5) * (173 + 7) * (173 + 9)) := by ring
            _ ≤ 403351 * (79 * 173 * (173 + 2) * (173 + 4) * (173 + 6) * (173 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((79 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (79 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 30965760 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 31864729 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 167 ≤ 1231))
    have hlt12 : 79 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 79 x && Nat.ble x 167) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 79 x && Nat.ble x 167) = [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 83 ∨ p2 = 89 ∨ p2 = 97 ∨ p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2601123840 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          2644772507 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2601123840) (B := 2644772507)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (83 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 83 * p3 * p4 * p5 * p6) := by
        calc _ = 2601123840 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2644772507 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 1231))
      have hlt23 : 83 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 233) = [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 89 ∨ p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_83_89 rfl rfl rfl
    · exact hkill3 ck3_79_83_97 rfl rfl rfl
    · exact hkill3 ck3_79_83_101 rfl rfl rfl
    · exact hkill3 ck3_79_83_103 rfl rfl rfl
    · exact hkill3 ck3_79_83_107 rfl rfl rfl
    · exact hkill3 ck3_79_83_109 rfl rfl rfl
    · exact hkill3 ck3_79_83_113 rfl rfl rfl
    · exact hkill3 ck3_79_83_127 rfl rfl rfl
    · exact hkill3 ck3_79_83_131 rfl rfl rfl
    · exact hkill3 ck3_79_83_137 rfl rfl rfl
    · exact hkill3 ck3_79_83_139 rfl rfl rfl
    · exact hkill3 ck3_79_83_149 rfl rfl rfl
    · exact hkill3 ck3_79_83_151 rfl rfl rfl
    · exact hkill3 ck3_79_83_157 rfl rfl rfl
    · exact hkill3 ck3_79_83_163 rfl rfl rfl
    · exact hkill3 ck3_79_83_167 rfl rfl rfl
    · exact hkill3 ck3_79_83_173 rfl rfl rfl
    · exact hkill3 ck3_79_83_179 rfl rfl rfl
    · exact hkill3 ck3_79_83_181 rfl rfl rfl
    · exact hkill3 ck3_79_83_191 rfl rfl rfl
    · exact hkill3 ck3_79_83_193 rfl rfl rfl
    · exact hkill3 ck3_79_83_197 rfl rfl rfl
    · exact hkill3 ck3_79_83_199 rfl rfl rfl
    · exact hkill3 ck3_79_83_211 rfl rfl rfl
    · exact hkill3 ck3_79_83_223 rfl rfl rfl
    · exact hkill3 ck3_79_83_227 rfl rfl rfl
    · exact hkill3 ck3_79_83_229 rfl rfl rfl
    · exact hkill3 ck3_79_83_233 rfl rfl rfl
  · have hp3_le : p3 ≤ 223 := by
      by_contra hgt
      have hb3 : 227 ≤ p3 := by
        have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2786918400 * ((227 + 1) * (227 + 3) * (227 + 5) * (227 + 7)) ≤
          2835960881 * (227 * (227 + 2) * (227 + 4) * (227 + 6)) := by norm_num
      have hb4 : 227 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 227 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 227 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2786918400) (B := 2835960881)
        (x1 := 227) (x2 := 227 + 2) (x3 := 227 + 4) (x4 := 227 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (89 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 89 * p3 * p4 * p5 * p6) := by
        calc _ = 2786918400 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2835960881 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 223 ≤ 1231))
      have hlt23 : 89 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 223) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 223) = [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_89_97 rfl rfl rfl
    · exact hkill3 ck3_79_89_101 rfl rfl rfl
    · exact hkill3 ck3_79_89_103 rfl rfl rfl
    · exact hkill3 ck3_79_89_107 rfl rfl rfl
    · exact hkill3 ck3_79_89_109 rfl rfl rfl
    · exact hkill3 ck3_79_89_113 rfl rfl rfl
    · exact hkill3 ck3_79_89_127 rfl rfl rfl
    · exact hkill3 ck3_79_89_131 rfl rfl rfl
    · exact hkill3 ck3_79_89_137 rfl rfl rfl
    · exact hkill3 ck3_79_89_139 rfl rfl rfl
    · exact hkill3 ck3_79_89_149 rfl rfl rfl
    · exact hkill3 ck3_79_89_151 rfl rfl rfl
    · exact hkill3 ck3_79_89_157 rfl rfl rfl
    · exact hkill3 ck3_79_89_163 rfl rfl rfl
    · exact hkill3 ck3_79_89_167 rfl rfl rfl
    · exact hkill3 ck3_79_89_173 rfl rfl rfl
    · exact hkill3 ck3_79_89_179 rfl rfl rfl
    · exact hkill3 ck3_79_89_181 rfl rfl rfl
    · exact hkill3 ck3_79_89_191 rfl rfl rfl
    · exact hkill3 ck3_79_89_193 rfl rfl rfl
    · exact hkill3 ck3_79_89_197 rfl rfl rfl
    · exact hkill3 ck3_79_89_199 rfl rfl rfl
    · exact hkill3 ck3_79_89_211 rfl rfl rfl
    · exact hkill3 ck3_79_89_223 rfl rfl rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3034644480 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3090878713 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3034644480) (B := 3090878713)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (97 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 97 * p3 * p4 * p5 * p6) := by
        calc _ = 3034644480 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3090878713 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 97 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 211) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_97_101 rfl rfl rfl
    · exact hkill3 ck3_79_97_103 rfl rfl rfl
    · exact hkill3 ck3_79_97_107 rfl rfl rfl
    · exact hkill3 ck3_79_97_109 rfl rfl rfl
    · exact hkill3 ck3_79_97_113 rfl rfl rfl
    · exact hkill3 ck3_79_97_127 rfl rfl rfl
    · exact hkill3 ck3_79_97_131 rfl rfl rfl
    · exact hkill3 ck3_79_97_137 rfl rfl rfl
    · exact hkill3 ck3_79_97_139 rfl rfl rfl
    · exact hkill3 ck3_79_97_149 rfl rfl rfl
    · exact hkill3 ck3_79_97_151 rfl rfl rfl
    · exact hkill3 ck3_79_97_157 rfl rfl rfl
    · exact hkill3 ck3_79_97_163 rfl rfl rfl
    · exact hkill3 ck3_79_97_167 rfl rfl rfl
    · exact hkill3 ck3_79_97_173 rfl rfl rfl
    · exact hkill3 ck3_79_97_179 rfl rfl rfl
    · exact hkill3 ck3_79_97_181 rfl rfl rfl
    · exact hkill3 ck3_79_97_191 rfl rfl rfl
    · exact hkill3 ck3_79_97_193 rfl rfl rfl
    · exact hkill3 ck3_79_97_197 rfl rfl rfl
    · exact hkill3 ck3_79_97_199 rfl rfl rfl
    · exact hkill3 ck3_79_97_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3158507520 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3218337629 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3158507520) (B := 3218337629)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 3158507520 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3218337629 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_101_103 rfl rfl rfl
    · exact hkill3 ck3_79_101_107 rfl rfl rfl
    · exact hkill3 ck3_79_101_109 rfl rfl rfl
    · exact hkill3 ck3_79_101_113 rfl rfl rfl
    · exact hkill3 ck3_79_101_127 rfl rfl rfl
    · exact hkill3 ck3_79_101_131 rfl rfl rfl
    · exact hkill3 ck3_79_101_137 rfl rfl rfl
    · exact hkill3 ck3_79_101_139 rfl rfl rfl
    · exact hkill3 ck3_79_101_149 rfl rfl rfl
    · exact hkill3 ck3_79_101_151 rfl rfl rfl
    · exact hkill3 ck3_79_101_157 rfl rfl rfl
    · exact hkill3 ck3_79_101_163 rfl rfl rfl
    · exact hkill3 ck3_79_101_167 rfl rfl rfl
    · exact hkill3 ck3_79_101_173 rfl rfl rfl
    · exact hkill3 ck3_79_101_179 rfl rfl rfl
    · exact hkill3 ck3_79_101_181 rfl rfl rfl
    · exact hkill3 ck3_79_101_191 rfl rfl rfl
    · exact hkill3 ck3_79_101_193 rfl rfl rfl
    · exact hkill3 ck3_79_101_197 rfl rfl rfl
    · exact hkill3 ck3_79_101_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3220439040 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3282067087 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3220439040) (B := 3282067087)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 3220439040 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3282067087 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_103_107 rfl rfl rfl
    · exact hkill3 ck3_79_103_109 rfl rfl rfl
    · exact hkill3 ck3_79_103_113 rfl rfl rfl
    · exact hkill3 ck3_79_103_127 rfl rfl rfl
    · exact hkill3 ck3_79_103_131 rfl rfl rfl
    · exact hkill3 ck3_79_103_137 rfl rfl rfl
    · exact hkill3 ck3_79_103_139 rfl rfl rfl
    · exact hkill3 ck3_79_103_149 rfl rfl rfl
    · exact hkill3 ck3_79_103_151 rfl rfl rfl
    · exact hkill3 ck3_79_103_157 rfl rfl rfl
    · exact hkill3 ck3_79_103_163 rfl rfl rfl
    · exact hkill3 ck3_79_103_167 rfl rfl rfl
    · exact hkill3 ck3_79_103_173 rfl rfl rfl
    · exact hkill3 ck3_79_103_179 rfl rfl rfl
    · exact hkill3 ck3_79_103_181 rfl rfl rfl
    · exact hkill3 ck3_79_103_191 rfl rfl rfl
    · exact hkill3 ck3_79_103_193 rfl rfl rfl
    · exact hkill3 ck3_79_103_197 rfl rfl rfl
    · exact hkill3 ck3_79_103_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3344302080 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3409526003 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3344302080) (B := 3409526003)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 3344302080 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3409526003 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 199) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_107_109 rfl rfl rfl
    · exact hkill3 ck3_79_107_113 rfl rfl rfl
    · exact hkill3 ck3_79_107_127 rfl rfl rfl
    · exact hkill3 ck3_79_107_131 rfl rfl rfl
    · exact hkill3 ck3_79_107_137 rfl rfl rfl
    · exact hkill3 ck3_79_107_139 rfl rfl rfl
    · exact hkill3 ck3_79_107_149 rfl rfl rfl
    · exact hkill3 ck3_79_107_151 rfl rfl rfl
    · exact hkill3 ck3_79_107_157 rfl rfl rfl
    · exact hkill3 ck3_79_107_163 rfl rfl rfl
    · exact hkill3 ck3_79_107_167 rfl rfl rfl
    · exact hkill3 ck3_79_107_173 rfl rfl rfl
    · exact hkill3 ck3_79_107_179 rfl rfl rfl
    · exact hkill3 ck3_79_107_181 rfl rfl rfl
    · exact hkill3 ck3_79_107_191 rfl rfl rfl
    · exact hkill3 ck3_79_107_193 rfl rfl rfl
    · exact hkill3 ck3_79_107_197 rfl rfl rfl
    · exact hkill3 ck3_79_107_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3406233600 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3473255461 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3406233600) (B := 3473255461)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((79 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (79 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 3406233600 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3473255461 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 199) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_79_109_113 rfl rfl rfl
    · exact hkill3 ck3_79_109_127 rfl rfl rfl
    · exact hkill3 ck3_79_109_131 rfl rfl rfl
    · exact hkill3 ck3_79_109_137 rfl rfl rfl
    · exact hkill3 ck3_79_109_139 rfl rfl rfl
    · exact hkill3 ck3_79_109_149 rfl rfl rfl
    · exact hkill3 ck3_79_109_151 rfl rfl rfl
    · exact hkill3 ck3_79_109_157 rfl rfl rfl
    · exact hkill3 ck3_79_109_163 rfl rfl rfl
    · exact hkill3 ck3_79_109_167 rfl rfl rfl
    · exact hkill3 ck3_79_109_173 rfl rfl rfl
    · exact hkill3 ck3_79_109_179 rfl rfl rfl
    · exact hkill3 ck3_79_109_181 rfl rfl rfl
    · exact hkill3 ck3_79_109_191 rfl rfl rfl
    · exact hkill3 ck3_79_109_193 rfl rfl rfl
    · exact hkill3 ck3_79_109_197 rfl rfl rfl
    · exact hkill3 ck3_79_109_199 rfl rfl rfl
  · exact hkill2 ck_79_113 rfl rfl rfl
  · exact hkill2 ck_79_127 rfl rfl rfl
  · exact hkill2 ck_79_131 rfl rfl rfl
  · exact hkill2 ck_79_137 rfl rfl rfl
  · exact hkill2 ck_79_139 rfl rfl rfl
  · exact hkill2 ck_79_149 rfl rfl rfl
  · exact hkill2 ck_79_151 rfl rfl rfl
  · exact hkill2 ck_79_157 rfl rfl rfl
  · exact hkill2 ck_79_163 rfl rfl rfl
  · exact hkill2 ck_79_167 rfl rfl rfl

private lemma kill_p1_83 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 83 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 83 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (83 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (83 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 83 * p2 → A2 = 387072 * ((83 + 1) * (p2 + 1)) → B2 = 403351 * (83 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((83 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (83 * p2) * p3 * p4 * p5 * p6) = 6050265 * (83 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((83 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (83 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (83 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 83 * p2 * p3 → A3 = 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 403351 * (83 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (83 * p2 * p3) * p4 * p5 * p6) = 6050265 * (83 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (83 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (83 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 163 := by
    by_contra hgt
    have hb2 : 167 ≤ p2 := by
      have hnot : ∀ x, 164 ≤ x → x ≤ 166 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (84 * (167 + 1) * (167 + 3) * (167 + 5) * (167 + 7) * (167 + 9)) ≤
        403351 * (83 * 167 * (167 + 2) * (167 + 4) * (167 + 6) * (167 + 8)) := by norm_num
    have hb3 : 167 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 167 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 167 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 167 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 32514048) (B := 33478133)
      (x1 := 167) (x2 := 167 + 2) (x3 := 167 + 4) (x4 := 167 + 6) (x5 := 167 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (84 * (167 + 1) * (167 + 3) * (167 + 5) * (167 + 7) * (167 + 9)) := by ring
            _ ≤ 403351 * (83 * 167 * (167 + 2) * (167 + 4) * (167 + 6) * (167 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((83 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (83 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 32514048 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 33478133 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 163 ≤ 1231))
    have hlt12 : 83 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 163) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 83 x && Nat.ble x 163) = [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 89 ∨ p2 = 97 ∨ p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2926264320 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          2979553837 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2926264320) (B := 2979553837)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (89 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 89 * p3 * p4 * p5 * p6) := by
        calc _ = 2926264320 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2979553837 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 1231))
      have hlt23 : 89 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 211) = [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 97 ∨ p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_89_97 rfl rfl rfl
    · exact hkill3 ck3_83_89_101 rfl rfl rfl
    · exact hkill3 ck3_83_89_103 rfl rfl rfl
    · exact hkill3 ck3_83_89_107 rfl rfl rfl
    · exact hkill3 ck3_83_89_109 rfl rfl rfl
    · exact hkill3 ck3_83_89_113 rfl rfl rfl
    · exact hkill3 ck3_83_89_127 rfl rfl rfl
    · exact hkill3 ck3_83_89_131 rfl rfl rfl
    · exact hkill3 ck3_83_89_137 rfl rfl rfl
    · exact hkill3 ck3_83_89_139 rfl rfl rfl
    · exact hkill3 ck3_83_89_149 rfl rfl rfl
    · exact hkill3 ck3_83_89_151 rfl rfl rfl
    · exact hkill3 ck3_83_89_157 rfl rfl rfl
    · exact hkill3 ck3_83_89_163 rfl rfl rfl
    · exact hkill3 ck3_83_89_167 rfl rfl rfl
    · exact hkill3 ck3_83_89_173 rfl rfl rfl
    · exact hkill3 ck3_83_89_179 rfl rfl rfl
    · exact hkill3 ck3_83_89_181 rfl rfl rfl
    · exact hkill3 ck3_83_89_191 rfl rfl rfl
    · exact hkill3 ck3_83_89_193 rfl rfl rfl
    · exact hkill3 ck3_83_89_197 rfl rfl rfl
    · exact hkill3 ck3_83_89_199 rfl rfl rfl
    · exact hkill3 ck3_83_89_211 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3186376704 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3247378901 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3186376704) (B := 3247378901)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (97 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 97 * p3 * p4 * p5 * p6) := by
        calc _ = 3186376704 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3247378901 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 97 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 199) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_97_101 rfl rfl rfl
    · exact hkill3 ck3_83_97_103 rfl rfl rfl
    · exact hkill3 ck3_83_97_107 rfl rfl rfl
    · exact hkill3 ck3_83_97_109 rfl rfl rfl
    · exact hkill3 ck3_83_97_113 rfl rfl rfl
    · exact hkill3 ck3_83_97_127 rfl rfl rfl
    · exact hkill3 ck3_83_97_131 rfl rfl rfl
    · exact hkill3 ck3_83_97_137 rfl rfl rfl
    · exact hkill3 ck3_83_97_139 rfl rfl rfl
    · exact hkill3 ck3_83_97_149 rfl rfl rfl
    · exact hkill3 ck3_83_97_151 rfl rfl rfl
    · exact hkill3 ck3_83_97_157 rfl rfl rfl
    · exact hkill3 ck3_83_97_163 rfl rfl rfl
    · exact hkill3 ck3_83_97_167 rfl rfl rfl
    · exact hkill3 ck3_83_97_173 rfl rfl rfl
    · exact hkill3 ck3_83_97_179 rfl rfl rfl
    · exact hkill3 ck3_83_97_181 rfl rfl rfl
    · exact hkill3 ck3_83_97_191 rfl rfl rfl
    · exact hkill3 ck3_83_97_193 rfl rfl rfl
    · exact hkill3 ck3_83_97_197 rfl rfl rfl
    · exact hkill3 ck3_83_97_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3316432896 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3381291433 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3316432896) (B := 3381291433)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 3316432896 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3381291433 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_101_103 rfl rfl rfl
    · exact hkill3 ck3_83_101_107 rfl rfl rfl
    · exact hkill3 ck3_83_101_109 rfl rfl rfl
    · exact hkill3 ck3_83_101_113 rfl rfl rfl
    · exact hkill3 ck3_83_101_127 rfl rfl rfl
    · exact hkill3 ck3_83_101_131 rfl rfl rfl
    · exact hkill3 ck3_83_101_137 rfl rfl rfl
    · exact hkill3 ck3_83_101_139 rfl rfl rfl
    · exact hkill3 ck3_83_101_149 rfl rfl rfl
    · exact hkill3 ck3_83_101_151 rfl rfl rfl
    · exact hkill3 ck3_83_101_157 rfl rfl rfl
    · exact hkill3 ck3_83_101_163 rfl rfl rfl
    · exact hkill3 ck3_83_101_167 rfl rfl rfl
    · exact hkill3 ck3_83_101_173 rfl rfl rfl
    · exact hkill3 ck3_83_101_179 rfl rfl rfl
    · exact hkill3 ck3_83_101_181 rfl rfl rfl
    · exact hkill3 ck3_83_101_191 rfl rfl rfl
    · exact hkill3 ck3_83_101_193 rfl rfl rfl
    · exact hkill3 ck3_83_101_197 rfl rfl rfl
    · exact hkill3 ck3_83_101_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 199 := by
      by_contra hgt
      have hb3 : 211 ≤ p3 := by
        have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3381460992 * ((211 + 1) * (211 + 3) * (211 + 5) * (211 + 7)) ≤
          3448247699 * (211 * (211 + 2) * (211 + 4) * (211 + 6)) := by norm_num
      have hb4 : 211 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 211 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 211 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3381460992) (B := 3448247699)
        (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 3381460992 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3448247699 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 199 ≤ 1231))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_103_107 rfl rfl rfl
    · exact hkill3 ck3_83_103_109 rfl rfl rfl
    · exact hkill3 ck3_83_103_113 rfl rfl rfl
    · exact hkill3 ck3_83_103_127 rfl rfl rfl
    · exact hkill3 ck3_83_103_131 rfl rfl rfl
    · exact hkill3 ck3_83_103_137 rfl rfl rfl
    · exact hkill3 ck3_83_103_139 rfl rfl rfl
    · exact hkill3 ck3_83_103_149 rfl rfl rfl
    · exact hkill3 ck3_83_103_151 rfl rfl rfl
    · exact hkill3 ck3_83_103_157 rfl rfl rfl
    · exact hkill3 ck3_83_103_163 rfl rfl rfl
    · exact hkill3 ck3_83_103_167 rfl rfl rfl
    · exact hkill3 ck3_83_103_173 rfl rfl rfl
    · exact hkill3 ck3_83_103_179 rfl rfl rfl
    · exact hkill3 ck3_83_103_181 rfl rfl rfl
    · exact hkill3 ck3_83_103_191 rfl rfl rfl
    · exact hkill3 ck3_83_103_193 rfl rfl rfl
    · exact hkill3 ck3_83_103_197 rfl rfl rfl
    · exact hkill3 ck3_83_103_199 rfl rfl rfl
  · have hp3_le : p3 ≤ 197 := by
      by_contra hgt
      have hb3 : 199 ≤ p3 := by
        have hne : p3 ≠ 198 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3511517184 * ((199 + 1) * (199 + 3) * (199 + 5) * (199 + 7)) ≤
          3582160231 * (199 * (199 + 2) * (199 + 4) * (199 + 6)) := by norm_num
      have hb4 : 199 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 199 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 199 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3511517184) (B := 3582160231)
        (x1 := 199) (x2 := 199 + 2) (x3 := 199 + 4) (x4 := 199 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 3511517184 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3582160231 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 197 ≤ 1231))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 197) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 197) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_107_109 rfl rfl rfl
    · exact hkill3 ck3_83_107_113 rfl rfl rfl
    · exact hkill3 ck3_83_107_127 rfl rfl rfl
    · exact hkill3 ck3_83_107_131 rfl rfl rfl
    · exact hkill3 ck3_83_107_137 rfl rfl rfl
    · exact hkill3 ck3_83_107_139 rfl rfl rfl
    · exact hkill3 ck3_83_107_149 rfl rfl rfl
    · exact hkill3 ck3_83_107_151 rfl rfl rfl
    · exact hkill3 ck3_83_107_157 rfl rfl rfl
    · exact hkill3 ck3_83_107_163 rfl rfl rfl
    · exact hkill3 ck3_83_107_167 rfl rfl rfl
    · exact hkill3 ck3_83_107_173 rfl rfl rfl
    · exact hkill3 ck3_83_107_179 rfl rfl rfl
    · exact hkill3 ck3_83_107_181 rfl rfl rfl
    · exact hkill3 ck3_83_107_191 rfl rfl rfl
    · exact hkill3 ck3_83_107_193 rfl rfl rfl
    · exact hkill3 ck3_83_107_197 rfl rfl rfl
  · have hp3_le : p3 ≤ 193 := by
      by_contra hgt
      have hb3 : 197 ≤ p3 := by
        have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3576545280 * ((197 + 1) * (197 + 3) * (197 + 5) * (197 + 7)) ≤
          3649116497 * (197 * (197 + 2) * (197 + 4) * (197 + 6)) := by norm_num
      have hb4 : 197 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 197 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 197 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3576545280) (B := 3649116497)
        (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((83 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (83 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 3576545280 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3649116497 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 193 ≤ 1231))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 193) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 193) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_83_109_113 rfl rfl rfl
    · exact hkill3 ck3_83_109_127 rfl rfl rfl
    · exact hkill3 ck3_83_109_131 rfl rfl rfl
    · exact hkill3 ck3_83_109_137 rfl rfl rfl
    · exact hkill3 ck3_83_109_139 rfl rfl rfl
    · exact hkill3 ck3_83_109_149 rfl rfl rfl
    · exact hkill3 ck3_83_109_151 rfl rfl rfl
    · exact hkill3 ck3_83_109_157 rfl rfl rfl
    · exact hkill3 ck3_83_109_163 rfl rfl rfl
    · exact hkill3 ck3_83_109_167 rfl rfl rfl
    · exact hkill3 ck3_83_109_173 rfl rfl rfl
    · exact hkill3 ck3_83_109_179 rfl rfl rfl
    · exact hkill3 ck3_83_109_181 rfl rfl rfl
    · exact hkill3 ck3_83_109_191 rfl rfl rfl
    · exact hkill3 ck3_83_109_193 rfl rfl rfl
  · exact hkill2 ck_83_113 rfl rfl rfl
  · exact hkill2 ck_83_127 rfl rfl rfl
  · exact hkill2 ck_83_131 rfl rfl rfl
  · exact hkill2 ck_83_137 rfl rfl rfl
  · exact hkill2 ck_83_139 rfl rfl rfl
  · exact hkill2 ck_83_149 rfl rfl rfl
  · exact hkill2 ck_83_151 rfl rfl rfl
  · exact hkill2 ck_83_157 rfl rfl rfl
  · exact hkill2 ck_83_163 rfl rfl rfl

private lemma kill_p1_89 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 89 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 89 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (89 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (89 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 89 * p2 → A2 = 387072 * ((89 + 1) * (p2 + 1)) → B2 = 403351 * (89 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((89 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (89 * p2) * p3 * p4 * p5 * p6) = 6050265 * (89 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((89 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (89 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (89 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 89 * p2 * p3 → A3 = 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 403351 * (89 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (89 * p2 * p3) * p4 * p5 * p6) = 6050265 * (89 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (89 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (89 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 157 := by
    by_contra hgt
    have hb2 : 163 ≤ p2 := by
      have hnot : ∀ x, 158 ≤ x → x ≤ 162 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (90 * (163 + 1) * (163 + 3) * (163 + 5) * (163 + 7) * (163 + 9)) ≤
        403351 * (89 * 163 * (163 + 2) * (163 + 4) * (163 + 6) * (163 + 8)) := by norm_num
    have hb3 : 163 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 163 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 163 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 163 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 34836480) (B := 35898239)
      (x1 := 163) (x2 := 163 + 2) (x3 := 163 + 4) (x4 := 163 + 6) (x5 := 163 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (90 * (163 + 1) * (163 + 3) * (163 + 5) * (163 + 7) * (163 + 9)) := by ring
            _ ≤ 403351 * (89 * 163 * (163 + 2) * (163 + 4) * (163 + 6) * (163 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((89 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (89 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 34836480 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 35898239 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 157 ≤ 1231))
    have hlt12 : 89 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 157) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 89 x && Nat.ble x 157) = [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 97 ∨ p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 197 := by
      by_contra hgt
      have hb3 : 199 ≤ p3 := by
        have hne : p3 ≠ 198 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3413975040 * ((199 + 1) * (199 + 3) * (199 + 5) * (199 + 7)) ≤
          3482129183 * (199 * (199 + 2) * (199 + 4) * (199 + 6)) := by norm_num
      have hb4 : 199 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 199 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 199 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3413975040) (B := 3482129183)
        (x1 := 199) (x2 := 199 + 2) (x3 := 199 + 4) (x4 := 199 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((89 + 1) * (97 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (89 * 97 * p3 * p4 * p5 * p6) := by
        calc _ = 3413975040 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3482129183 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 197 ≤ 1231))
      have hlt23 : 97 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 197) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 197) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 101 ∨ p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_89_97_101 rfl rfl rfl
    · exact hkill3 ck3_89_97_103 rfl rfl rfl
    · exact hkill3 ck3_89_97_107 rfl rfl rfl
    · exact hkill3 ck3_89_97_109 rfl rfl rfl
    · exact hkill3 ck3_89_97_113 rfl rfl rfl
    · exact hkill3 ck3_89_97_127 rfl rfl rfl
    · exact hkill3 ck3_89_97_131 rfl rfl rfl
    · exact hkill3 ck3_89_97_137 rfl rfl rfl
    · exact hkill3 ck3_89_97_139 rfl rfl rfl
    · exact hkill3 ck3_89_97_149 rfl rfl rfl
    · exact hkill3 ck3_89_97_151 rfl rfl rfl
    · exact hkill3 ck3_89_97_157 rfl rfl rfl
    · exact hkill3 ck3_89_97_163 rfl rfl rfl
    · exact hkill3 ck3_89_97_167 rfl rfl rfl
    · exact hkill3 ck3_89_97_173 rfl rfl rfl
    · exact hkill3 ck3_89_97_179 rfl rfl rfl
    · exact hkill3 ck3_89_97_181 rfl rfl rfl
    · exact hkill3 ck3_89_97_191 rfl rfl rfl
    · exact hkill3 ck3_89_97_193 rfl rfl rfl
    · exact hkill3 ck3_89_97_197 rfl rfl rfl
  · have hp3_le : p3 ≤ 193 := by
      by_contra hgt
      have hb3 : 197 ≤ p3 := by
        have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3553320960 * ((197 + 1) * (197 + 3) * (197 + 5) * (197 + 7)) ≤
          3625722139 * (197 * (197 + 2) * (197 + 4) * (197 + 6)) := by norm_num
      have hb4 : 197 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 197 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 197 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3553320960) (B := 3625722139)
        (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((89 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (89 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 3553320960 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3625722139 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 193 ≤ 1231))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 193) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 193) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_89_101_103 rfl rfl rfl
    · exact hkill3 ck3_89_101_107 rfl rfl rfl
    · exact hkill3 ck3_89_101_109 rfl rfl rfl
    · exact hkill3 ck3_89_101_113 rfl rfl rfl
    · exact hkill3 ck3_89_101_127 rfl rfl rfl
    · exact hkill3 ck3_89_101_131 rfl rfl rfl
    · exact hkill3 ck3_89_101_137 rfl rfl rfl
    · exact hkill3 ck3_89_101_139 rfl rfl rfl
    · exact hkill3 ck3_89_101_149 rfl rfl rfl
    · exact hkill3 ck3_89_101_151 rfl rfl rfl
    · exact hkill3 ck3_89_101_157 rfl rfl rfl
    · exact hkill3 ck3_89_101_163 rfl rfl rfl
    · exact hkill3 ck3_89_101_167 rfl rfl rfl
    · exact hkill3 ck3_89_101_173 rfl rfl rfl
    · exact hkill3 ck3_89_101_179 rfl rfl rfl
    · exact hkill3 ck3_89_101_181 rfl rfl rfl
    · exact hkill3 ck3_89_101_191 rfl rfl rfl
    · exact hkill3 ck3_89_101_193 rfl rfl rfl
  · have hp3_le : p3 ≤ 191 := by
      by_contra hgt
      have hb3 : 193 ≤ p3 := by
        have hne : p3 ≠ 192 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3622993920 * ((193 + 1) * (193 + 3) * (193 + 5) * (193 + 7)) ≤
          3697518617 * (193 * (193 + 2) * (193 + 4) * (193 + 6)) := by norm_num
      have hb4 : 193 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 193 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 193 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3622993920) (B := 3697518617)
        (x1 := 193) (x2 := 193 + 2) (x3 := 193 + 4) (x4 := 193 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((89 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (89 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 3622993920 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3697518617 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 191 ≤ 1231))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 191) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 191) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_89_103_107 rfl rfl rfl
    · exact hkill3 ck3_89_103_109 rfl rfl rfl
    · exact hkill3 ck3_89_103_113 rfl rfl rfl
    · exact hkill3 ck3_89_103_127 rfl rfl rfl
    · exact hkill3 ck3_89_103_131 rfl rfl rfl
    · exact hkill3 ck3_89_103_137 rfl rfl rfl
    · exact hkill3 ck3_89_103_139 rfl rfl rfl
    · exact hkill3 ck3_89_103_149 rfl rfl rfl
    · exact hkill3 ck3_89_103_151 rfl rfl rfl
    · exact hkill3 ck3_89_103_157 rfl rfl rfl
    · exact hkill3 ck3_89_103_163 rfl rfl rfl
    · exact hkill3 ck3_89_103_167 rfl rfl rfl
    · exact hkill3 ck3_89_103_173 rfl rfl rfl
    · exact hkill3 ck3_89_103_179 rfl rfl rfl
    · exact hkill3 ck3_89_103_181 rfl rfl rfl
    · exact hkill3 ck3_89_103_191 rfl rfl rfl
  · have hp3_le : p3 ≤ 181 := by
      by_contra hgt
      have hb3 : 191 ≤ p3 := by
        have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3762339840 * ((191 + 1) * (191 + 3) * (191 + 5) * (191 + 7)) ≤
          3841111573 * (191 * (191 + 2) * (191 + 4) * (191 + 6)) := by norm_num
      have hb4 : 191 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 191 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 191 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3762339840) (B := 3841111573)
        (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((89 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (89 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 3762339840 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3841111573 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 181 ≤ 1231))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 181) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 181) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_89_107_109 rfl rfl rfl
    · exact hkill3 ck3_89_107_113 rfl rfl rfl
    · exact hkill3 ck3_89_107_127 rfl rfl rfl
    · exact hkill3 ck3_89_107_131 rfl rfl rfl
    · exact hkill3 ck3_89_107_137 rfl rfl rfl
    · exact hkill3 ck3_89_107_139 rfl rfl rfl
    · exact hkill3 ck3_89_107_149 rfl rfl rfl
    · exact hkill3 ck3_89_107_151 rfl rfl rfl
    · exact hkill3 ck3_89_107_157 rfl rfl rfl
    · exact hkill3 ck3_89_107_163 rfl rfl rfl
    · exact hkill3 ck3_89_107_167 rfl rfl rfl
    · exact hkill3 ck3_89_107_173 rfl rfl rfl
    · exact hkill3 ck3_89_107_179 rfl rfl rfl
    · exact hkill3 ck3_89_107_181 rfl rfl rfl
  · exact hkill2 ck_89_109 rfl rfl rfl
  · exact hkill2 ck_89_113 rfl rfl rfl
  · exact hkill2 ck_89_127 rfl rfl rfl
  · exact hkill2 ck_89_131 rfl rfl rfl
  · exact hkill2 ck_89_137 rfl rfl rfl
  · exact hkill2 ck_89_139 rfl rfl rfl
  · exact hkill2 ck_89_149 rfl rfl rfl
  · exact hkill2 ck_89_151 rfl rfl rfl
  · exact hkill2 ck_89_157 rfl rfl rfl

private lemma kill_p1_97 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 97 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 97 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (97 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (97 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 97 * p2 → A2 = 387072 * ((97 + 1) * (p2 + 1)) → B2 = 403351 * (97 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((97 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (97 * p2) * p3 * p4 * p5 * p6) = 6050265 * (97 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((97 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (97 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (97 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 97 * p2 * p3 → A3 = 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 403351 * (97 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (97 * p2 * p3) * p4 * p5 * p6) = 6050265 * (97 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (97 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (97 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 157 := by
    by_contra hgt
    have hb2 : 163 ≤ p2 := by
      have hnot : ∀ x, 158 ≤ x → x ≤ 162 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (98 * (163 + 1) * (163 + 3) * (163 + 5) * (163 + 7) * (163 + 9)) ≤
        403351 * (97 * 163 * (163 + 2) * (163 + 4) * (163 + 6) * (163 + 8)) := by norm_num
    have hb3 : 163 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 163 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 163 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 163 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 37933056) (B := 39125047)
      (x1 := 163) (x2 := 163 + 2) (x3 := 163 + 4) (x4 := 163 + 6) (x5 := 163 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (98 * (163 + 1) * (163 + 3) * (163 + 5) * (163 + 7) * (163 + 9)) := by ring
            _ ≤ 403351 * (97 * 163 * (163 + 2) * (163 + 4) * (163 + 6) * (163 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (97 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 37933056 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 39125047 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 157 ≤ 1231))
    have hlt12 : 97 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 157) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 157) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 181 := by
      by_contra hgt
      have hb3 : 191 ≤ p3 := by
        have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3869171712 * ((191 + 1) * (191 + 3) * (191 + 5) * (191 + 7)) ≤
          3951629747 * (191 * (191 + 2) * (191 + 4) * (191 + 6)) := by norm_num
      have hb4 : 191 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 191 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 191 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3869171712) (B := 3951629747)
        (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((97 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (97 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 3869171712 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3951629747 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 181 ≤ 1231))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 181) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 181) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_101_103 rfl rfl rfl
    · exact hkill3 ck3_97_101_107 rfl rfl rfl
    · exact hkill3 ck3_97_101_109 rfl rfl rfl
    · exact hkill3 ck3_97_101_113 rfl rfl rfl
    · exact hkill3 ck3_97_101_127 rfl rfl rfl
    · exact hkill3 ck3_97_101_131 rfl rfl rfl
    · exact hkill3 ck3_97_101_137 rfl rfl rfl
    · exact hkill3 ck3_97_101_139 rfl rfl rfl
    · exact hkill3 ck3_97_101_149 rfl rfl rfl
    · exact hkill3 ck3_97_101_151 rfl rfl rfl
    · exact hkill3 ck3_97_101_157 rfl rfl rfl
    · exact hkill3 ck3_97_101_163 rfl rfl rfl
    · exact hkill3 ck3_97_101_167 rfl rfl rfl
    · exact hkill3 ck3_97_101_173 rfl rfl rfl
    · exact hkill3 ck3_97_101_179 rfl rfl rfl
    · exact hkill3 ck3_97_101_181 rfl rfl rfl
  · have hp3_le : p3 ≤ 181 := by
      by_contra hgt
      have hb3 : 191 ≤ p3 := by
        have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3945037824 * ((191 + 1) * (191 + 3) * (191 + 5) * (191 + 7)) ≤
          4029879841 * (191 * (191 + 2) * (191 + 4) * (191 + 6)) := by norm_num
      have hb4 : 191 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 191 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 191 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3945037824) (B := 4029879841)
        (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 387072 * ((97 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          403351 * (97 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 3945037824 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 4029879841 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 181 ≤ 1231))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 181) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 181) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_103_107 rfl rfl rfl
    · exact hkill3 ck3_97_103_109 rfl rfl rfl
    · exact hkill3 ck3_97_103_113 rfl rfl rfl
    · exact hkill3 ck3_97_103_127 rfl rfl rfl
    · exact hkill3 ck3_97_103_131 rfl rfl rfl
    · exact hkill3 ck3_97_103_137 rfl rfl rfl
    · exact hkill3 ck3_97_103_139 rfl rfl rfl
    · exact hkill3 ck3_97_103_149 rfl rfl rfl
    · exact hkill3 ck3_97_103_151 rfl rfl rfl
    · exact hkill3 ck3_97_103_157 rfl rfl rfl
    · exact hkill3 ck3_97_103_163 rfl rfl rfl
    · exact hkill3 ck3_97_103_167 rfl rfl rfl
    · exact hkill3 ck3_97_103_173 rfl rfl rfl
    · exact hkill3 ck3_97_103_179 rfl rfl rfl
    · exact hkill3 ck3_97_103_181 rfl rfl rfl
  · exact hkill2 ck_97_107 rfl rfl rfl
  · exact hkill2 ck_97_109 rfl rfl rfl
  · exact hkill2 ck_97_113 rfl rfl rfl
  · exact hkill2 ck_97_127 rfl rfl rfl
  · exact hkill2 ck_97_131 rfl rfl rfl
  · exact hkill2 ck_97_137 rfl rfl rfl
  · exact hkill2 ck_97_139 rfl rfl rfl
  · exact hkill2 ck_97_149 rfl rfl rfl
  · exact hkill2 ck_97_151 rfl rfl rfl
  · exact hkill2 ck_97_157 rfl rfl rfl

private lemma kill_p1_101 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 101 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 101 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (101 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (101 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 101 * p2 → A2 = 387072 * ((101 + 1) * (p2 + 1)) → B2 = 403351 * (101 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((101 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (101 * p2) * p3 * p4 * p5 * p6) = 6050265 * (101 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((101 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (101 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (101 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 151 := by
    by_contra hgt
    have hb2 : 157 ≤ p2 := by
      have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (102 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) ≤
        403351 * (101 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := by norm_num
    have hb3 : 157 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 157 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 157 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 157 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 39481344) (B := 40738451)
      (x1 := 157) (x2 := 157 + 2) (x3 := 157 + 4) (x4 := 157 + 6) (x5 := 157 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (102 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) := by ring
            _ ≤ 403351 * (101 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (101 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 39481344 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 40738451 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 151 ≤ 1231))
    have hlt12 : 101 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 151) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 151) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_101_103 rfl rfl rfl
  · exact hkill2 ck_101_107 rfl rfl rfl
  · exact hkill2 ck_101_109 rfl rfl rfl
  · exact hkill2 ck_101_113 rfl rfl rfl
  · exact hkill2 ck_101_127 rfl rfl rfl
  · exact hkill2 ck_101_131 rfl rfl rfl
  · exact hkill2 ck_101_137 rfl rfl rfl
  · exact hkill2 ck_101_139 rfl rfl rfl
  · exact hkill2 ck_101_149 rfl rfl rfl
  · exact hkill2 ck_101_151 rfl rfl rfl

private lemma kill_p1_103 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 103 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 103 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (103 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (103 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 103 * p2 → A2 = 387072 * ((103 + 1) * (p2 + 1)) → B2 = 403351 * (103 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((103 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (103 * p2) * p3 * p4 * p5 * p6) = 6050265 * (103 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((103 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (103 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (103 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 151 := by
    by_contra hgt
    have hb2 : 157 ≤ p2 := by
      have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (104 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) ≤
        403351 * (103 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := by norm_num
    have hb3 : 157 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 157 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 157 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 157 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 40255488) (B := 41545153)
      (x1 := 157) (x2 := 157 + 2) (x3 := 157 + 4) (x4 := 157 + 6) (x5 := 157 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (104 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) := by ring
            _ ≤ 403351 * (103 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (103 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 40255488 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 41545153 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 151 ≤ 1231))
    have hlt12 : 103 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 151) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 151) = [107, 109, 113, 127, 131, 137, 139, 149, 151] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_103_107 rfl rfl rfl
  · exact hkill2 ck_103_109 rfl rfl rfl
  · exact hkill2 ck_103_113 rfl rfl rfl
  · exact hkill2 ck_103_127 rfl rfl rfl
  · exact hkill2 ck_103_131 rfl rfl rfl
  · exact hkill2 ck_103_137 rfl rfl rfl
  · exact hkill2 ck_103_139 rfl rfl rfl
  · exact hkill2 ck_103_149 rfl rfl rfl
  · exact hkill2 ck_103_151 rfl rfl rfl

private lemma kill_p1_107 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 107 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 107 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (107 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (107 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 107 * p2 → A2 = 387072 * ((107 + 1) * (p2 + 1)) → B2 = 403351 * (107 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((107 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (107 * p2) * p3 * p4 * p5 * p6) = 6050265 * (107 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((107 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (107 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (107 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 151 := by
    by_contra hgt
    have hb2 : 157 ≤ p2 := by
      have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (108 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) ≤
        403351 * (107 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := by norm_num
    have hb3 : 157 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 157 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 157 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 157 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 41803776) (B := 43158557)
      (x1 := 157) (x2 := 157 + 2) (x3 := 157 + 4) (x4 := 157 + 6) (x5 := 157 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (108 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) := by ring
            _ ≤ 403351 * (107 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (107 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 41803776 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 43158557 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [109, 113, 127, 131, 137, 139, 149, 151] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 151 ≤ 1231))
    have hlt12 : 107 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 151) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 151) = [109, 113, 127, 131, 137, 139, 149, 151] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_107_109 rfl rfl rfl
  · exact hkill2 ck_107_113 rfl rfl rfl
  · exact hkill2 ck_107_127 rfl rfl rfl
  · exact hkill2 ck_107_131 rfl rfl rfl
  · exact hkill2 ck_107_137 rfl rfl rfl
  · exact hkill2 ck_107_139 rfl rfl rfl
  · exact hkill2 ck_107_149 rfl rfl rfl
  · exact hkill2 ck_107_151 rfl rfl rfl

private lemma kill_p1_109 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 109 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 109 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (109 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (109 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 109 * p2 → A2 = 387072 * ((109 + 1) * (p2 + 1)) → B2 = 403351 * (109 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((109 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (109 * p2) * p3 * p4 * p5 * p6) = 6050265 * (109 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((109 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (109 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (109 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 151 := by
    by_contra hgt
    have hb2 : 157 ≤ p2 := by
      have hnot : ∀ x, 152 ≤ x → x ≤ 156 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (110 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) ≤
        403351 * (109 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := by norm_num
    have hb3 : 157 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 157 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 157 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 157 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 42577920) (B := 43965259)
      (x1 := 157) (x2 := 157 + 2) (x3 := 157 + 4) (x4 := 157 + 6) (x5 := 157 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (110 * (157 + 1) * (157 + 3) * (157 + 5) * (157 + 7) * (157 + 9)) := by ring
            _ ≤ 403351 * (109 * 157 * (157 + 2) * (157 + 4) * (157 + 6) * (157 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (109 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 42577920 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 43965259 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [113, 127, 131, 137, 139, 149, 151] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 151 ≤ 1231))
    have hlt12 : 109 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 151) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 151) = [113, 127, 131, 137, 139, 149, 151] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_109_113 rfl rfl rfl
  · exact hkill2 ck_109_127 rfl rfl rfl
  · exact hkill2 ck_109_131 rfl rfl rfl
  · exact hkill2 ck_109_137 rfl rfl rfl
  · exact hkill2 ck_109_139 rfl rfl rfl
  · exact hkill2 ck_109_149 rfl rfl rfl
  · exact hkill2 ck_109_151 rfl rfl rfl

private lemma kill_p1_113 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 113 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 113 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (113 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (113 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 113 * p2 → A2 = 387072 * ((113 + 1) * (p2 + 1)) → B2 = 403351 * (113 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((113 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (113 * p2) * p3 * p4 * p5 * p6) = 6050265 * (113 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((113 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (113 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (113 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 149 := by
    by_contra hgt
    have hb2 : 151 ≤ p2 := by
      have hne : p2 ≠ 150 := fun h => by subst h; norm_num at hp2_p
      exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
    have hac : 387072 * (114 * (151 + 1) * (151 + 3) * (151 + 5) * (151 + 7) * (151 + 9)) ≤
        403351 * (113 * 151 * (151 + 2) * (151 + 4) * (151 + 6) * (151 + 8)) := by norm_num
    have hb3 : 151 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 151 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 151 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 151 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 44126208) (B := 45578663)
      (x1 := 151) (x2 := 151 + 2) (x3 := 151 + 4) (x4 := 151 + 6) (x5 := 151 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (114 * (151 + 1) * (151 + 3) * (151 + 5) * (151 + 7) * (151 + 9)) := by ring
            _ ≤ 403351 * (113 * 151 * (151 + 2) * (151 + 4) * (151 + 6) * (151 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (113 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 44126208 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 45578663 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [127, 131, 137, 139, 149] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 149 ≤ 1231))
    have hlt12 : 113 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 149) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 149) = [127, 131, 137, 139, 149] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_113_127 rfl rfl rfl
  · exact hkill2 ck_113_131 rfl rfl rfl
  · exact hkill2 ck_113_137 rfl rfl rfl
  · exact hkill2 ck_113_139 rfl rfl rfl
  · exact hkill2 ck_113_149 rfl rfl rfl

private lemma kill_p1_127 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 127 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 127 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (127 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (127 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 127 * p2 → A2 = 387072 * ((127 + 1) * (p2 + 1)) → B2 = 403351 * (127 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((127 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (127 * p2) * p3 * p4 * p5 * p6) = 6050265 * (127 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((127 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (127 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (127 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 139 := by
    by_contra hgt
    have hb2 : 149 ≤ p2 := by
      have hnot : ∀ x, 140 ≤ x → x ≤ 148 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (128 * (149 + 1) * (149 + 3) * (149 + 5) * (149 + 7) * (149 + 9)) ≤
        403351 * (127 * 149 * (149 + 2) * (149 + 4) * (149 + 6) * (149 + 8)) := by norm_num
    have hb3 : 149 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 149 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 149 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 149 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 49545216) (B := 51225577)
      (x1 := 149) (x2 := 149 + 2) (x3 := 149 + 4) (x4 := 149 + 6) (x5 := 149 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (128 * (149 + 1) * (149 + 3) * (149 + 5) * (149 + 7) * (149 + 9)) := by ring
            _ ≤ 403351 * (127 * 149 * (149 + 2) * (149 + 4) * (149 + 6) * (149 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (127 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 49545216 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 51225577 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [131, 137, 139] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 139 ≤ 1231))
    have hlt12 : 127 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 139) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 139) = [131, 137, 139] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 131 ∨ p2 = 137 ∨ p2 = 139 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl
  · exact hkill2 ck_127_131 rfl rfl rfl
  · exact hkill2 ck_127_137 rfl rfl rfl
  · exact hkill2 ck_127_139 rfl rfl rfl

private lemma kill_p1_131 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 131 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 73 ≤ p2) (hp3_lo : 73 ≤ p3) (hp3_hi : p3 ≤ 1231)
    (hp4_lo : 73 ≤ p4) (hp4_hi : p4 ≤ 1231) (hp5_lo : 73 ≤ p5)
    (hvol : 131 * p2 * p3 * p4 * p5 * p6 < 165282016572828)
    (hnvol : 6050265 * (131 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 387072 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (131 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 131 * p2 → A2 = 387072 * ((131 + 1) * (p2 + 1)) → B2 = 403351 * (131 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 387072 * ((131 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 387072) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (403351 * (131 * p2) * p3 * p4 * p5 * p6) = 6050265 * (131 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 387072 * ((131 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 387072 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 403351 * (131 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 403351 * (131 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 139 := by
    by_contra hgt
    have hb2 : 149 ≤ p2 := by
      have hnot : ∀ x, 140 ≤ x → x ≤ 148 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 387072 * (132 * (149 + 1) * (149 + 3) * (149 + 5) * (149 + 7) * (149 + 9)) ≤
        403351 * (131 * 149 * (149 + 2) * (149 + 4) * (149 + 6) * (149 + 8)) := by norm_num
    have hb3 : 149 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 149 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 149 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 149 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 51093504) (B := 52838981)
      (x1 := 149) (x2 := 149 + 2) (x3 := 149 + 4) (x4 := 149 + 6) (x5 := 149 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 387072 * (132 * (149 + 1) * (149 + 3) * (149 + 5) * (149 + 7) * (149 + 9)) := by ring
            _ ≤ 403351 * (131 * 149 * (149 + 2) * (149 + 4) * (149 + 6) * (149 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 387072 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        403351 * (131 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 51093504 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 52838981 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [137, 139] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 139 ≤ 1231))
    have hlt12 : 131 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 139) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 139) = [137, 139] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 137 ∨ p2 = 139 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl
  · exact hkill2 ck_131_137 rfl rfl rfl
  · exact hkill2 ck_131_139 rfl rfl rfl

end OMA.P_E470_Full_k6_71

open Finset ArithmeticFunction OMA.P_E470_Full_k6_71 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  rcases hx6 with ⟨_, h6p, he6, _⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p h5e h6p he6
  have hx1p : x1p = 3 := h1p.symm; have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm; have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm; have hx6p : x6p = 71 := h6p.symm
  have he1 : e1 = 1 := (h1e rfl).symm; have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm; have he4 : e4 = 1 := (h4e rfl).symm
  have he5 : e5 = 1 := (h5e rfl).symm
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
  set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (71, e6)] ++
    [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]).map
    fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    have hab : n.Abundant := hweird.1
    rw [h0, Nat.Abundant] at hab; simp at hab)
  have hn_eq : n = 85215 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp1_min : 73 ≤ p1 := by
    omega
  have hp2_min : 79 ≤ p2 := by
    have hnot : ∀ x, 75 ≤ x → x ≤ 78 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2_p
  have hp3_min : 83 ≤ p3 := by
    have hnot : ∀ x, 81 ≤ x → x ≤ 82 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p3 (by omega) (by omega) hp3_p
  have hp4_min : 89 ≤ p4 := by
    have hnot : ∀ x, 85 ≤ x → x ≤ 88 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
  have hp5_min : 97 ≤ p5 := by
    have hnot : ∀ x, 91 ≤ x → x ≤ 96 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5_p
  have hp_last_p : Nat.Prime 71 := by norm_num
  have hcp := @coprime_primes
  have hc_p1 : Nat.Coprime (85215 * 71 ^ e6) p1 :=
    (coprime_pref5 p1 hp1_p (by omega)).mul_left ((hcp hp_last_p hp1_p (by omega)).pow_left e6)
  have hc_p2 : Nat.Coprime (85215 * 71 ^ e6 * p1 ^ a1) p2 :=
    ((coprime_pref5 p2 hp2_p (by omega)).mul_left ((hcp hp_last_p hp2_p (by omega)).pow_left e6)).mul_left
      ((hcp hp1_p hp2_p (by omega)).pow_left a1)
  have hc_p3 : Nat.Coprime (85215 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2) p3 :=
    (((coprime_pref5 p3 hp3_p (by omega)).mul_left ((hcp hp_last_p hp3_p (by omega)).pow_left e6)).mul_left
      ((hcp hp1_p hp3_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp3_p (by omega)).pow_left a2)
  have hc_p4 : Nat.Coprime (85215 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) p4 :=
    ((((coprime_pref5 p4 hp4_p (by omega)).mul_left ((hcp hp_last_p hp4_p (by omega)).pow_left e6)).mul_left
      ((hcp hp1_p hp4_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp4_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp4_p (by omega)).pow_left a3)
  have hc_p5 : Nat.Coprime (85215 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) p5 :=
    (((((coprime_pref5 p5 hp5_p (by omega)).mul_left ((hcp hp_last_p hp5_p (by omega)).pow_left e6)).mul_left
      ((hcp hp1_p hp5_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp5_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp5_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp5_p (by omega)).pow_left a4)
  have hc_p6 : Nat.Coprime (85215 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) p6 :=
    ((((((coprime_pref5 p6 hp6_p (by omega)).mul_left ((hcp hp_last_p hp6_p (by omega)).pow_left e6)).mul_left
      ((hcp hp1_p hp6_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp6_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp6_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp6_p (by omega)).pow_left a4)).mul_left
      ((hcp hp5_p hp6_p (by omega)).pow_left a5)
  have hsig_n : sigma 1 n =
      161280 * sigma 1 (71 ^ e6) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
    rw [hn_eq,
      sigma_mul_cop (hc_p6.pow_right a6),
      sigma_mul_cop (hc_p5.pow_right a5),
      sigma_mul_cop (hc_p4.pow_right a4),
      sigma_mul_cop (hc_p3.pow_right a3),
      sigma_mul_cop (hc_p2.pow_right a2),
      sigma_mul_cop (hc_p1.pow_right a1),
      sigma_mul_cop ((coprime_pref5 71 hp_last_p (by norm_num)).pow_right e6),
      sigma_pref5]
  have habund : 2 * n < sigma 1 n := by
    have h1 := sigma_one_eq_sum_proper_add n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have he30 : sigma 1 n = 2 * n + 30 := by
    have hodd_pow : ∀ p a, Odd p → (p ^ a) % 2 = 1 := fun p a ho => by
      rw [← Nat.odd_iff]; exact ho.pow
    have h15 : 15 ∣ n := by
      rw [hn_eq]; exact ⟨5681 * 71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6, by ring⟩
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h1 : (85215 * 71 ^ e6) % 2 = 1 := by
        have ha : (85215 : ℕ) % 2 = 1 := by norm_num
        have hb := hodd_pow 71 e6 (by decide)
        rw [Nat.mul_mod, ha, hb]
      have h3 := hodd_pow p1 a1 hp1_odd; have h4 := hodd_pow p2 a2 hp2_odd
      have h5 := hodd_pow p3 a3 hp3_odd; have h6 := hodd_pow p4 a4 hp4_odd
      have h7 := hodd_pow p5 a5 hp5_odd; have h8 := hodd_pow p6 a6 hp6_odd
      simp [Nat.mul_mod, h1, h3, h4, h5, h6, h7, h8]
    have h60 : 60 ∣ sigma 1 n := by
      rw [hsig_n]; exact ⟨2688 * sigma 1 (71 ^ e6) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6), by ring⟩
    have h2n_mod : (2 * n) % 60 = 30 := by obtain ⟨k, hk⟩ := h15; omega
    have hsig_mod : (sigma 1 n) % 60 = 0 := Nat.mod_eq_zero_of_dvd h60
    by_contra hne30
    have hex_ge : 50 ≤ sigma 1 n - 2 * n := by omega
    have hpow_ge : ∀ p a : ℕ, p.Prime → 1 ≤ a → p ≤ p ^ a := fun p a hp ha => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hprod_le_n : 85215 * 71 * p1 * p2 * p3 * p4 * p5 * p6 ≤ n := by
      rw [hn_eq]
      have hl := hpow_ge 71 e6 hp_last_p he6
      have h1 := hpow_ge p1 a1 hp1_p ha1; have h2 := hpow_ge p2 a2 hp2_p ha2
      have h3 := hpow_ge p3 a3 hp3_p ha3; have h4 := hpow_ge p4 a4 hp4_p ha4
      have h5 := hpow_ge p5 a5 hp5_p ha5; have h6 := hpow_ge p6 a6 hp6_p ha6
      gcongr
    have hQ_le : p1 * p2 * p3 * p4 * p5 * p6 ≤ 165282016572827 := by
      have : 6050265 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        calc 6050265 * (p1 * p2 * p3 * p4 * p5 * p6) = 85215 * 71 * p1 * p2 * p3 * p4 * p5 * p6 := by norm_num; ring
          _ ≤ n := hprod_le_n
      omega
    have hsig_ub : 85265 * sigma 1 n ≤ 322560 * n := by
      have rl := sigma_prime_pow_lt_q 71 71 e6 hp_last_p (by norm_num) le_rfl
      have r1 := sigma_prime_pow_lt_q p1 73 a1 hp1_p (by norm_num) hp1_min
      have r2 := sigma_prime_pow_lt_q p2 73 a2 hp2_p (by norm_num) (by omega)
      have r3 := sigma_prime_pow_lt_q p3 73 a3 hp3_p (by norm_num) (by omega)
      have r4 := sigma_prime_pow_lt_q p4 73 a4 hp4_p (by norm_num) (by omega)
      have r5 := sigma_prime_pow_lt_q p5 73 a5 hp5_p (by norm_num) (by omega)
      have r6 := sigma_prime_pow_lt_q p6 73 a6 hp6_p (by norm_num) (by omega)
      have hmul_r : (70 * 72 ^ 6) *
          (sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
            sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) ≤
          (71 * 73 ^ 6) *
          (71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by
        have hABC := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul rl.le r1.le) (Nat.mul_le_mul r2.le r3.le))
          (Nat.mul_le_mul (Nat.mul_le_mul r4.le r5.le) r6.le)
        calc _ = (70 * sigma 1 (71 ^ e6) * (72 * sigma 1 (p1 ^ a1))) *
                 ((72 * sigma 1 (p2 ^ a2)) * (72 * sigma 1 (p3 ^ a3))) *
                 (((72 * sigma 1 (p4 ^ a4)) * (72 * sigma 1 (p5 ^ a5))) *
                   (72 * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ _ := hABC
          _ = _ := by ring
      have hcoef : 85265 * 161280 * (71 * 73 ^ 6) ≤
          322560 * 85215 * (70 * 72 ^ 6) := by norm_num
      have hfin : (70 * 72 ^ 6) * (85265 * sigma 1 n) ≤
          (70 * 72 ^ 6) * (322560 * n) := by
        rw [hsig_n, hn_eq]
        calc _ = (85265 * 161280) * ((70 * 72 ^ 6) *
                   (sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
                     sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ (85265 * 161280) * ((71 * 73 ^ 6) *
                (71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6)) :=
              Nat.mul_le_mul_left _ hmul_r
          _ = (85265 * 161280 * (71 * 73 ^ 6)) *
                (71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
          _ ≤ (322560 * 85215 * (70 * 72 ^ 6)) *
                (71 ^ e6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) :=
              Nat.mul_le_mul_right _ hcoef
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hex_le : sigma 1 n - 2 * n ≤ 76015 * sigma 1 (71 ^ e6) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
      have hfin : 161280 * (sigma 1 n - 2 * n) ≤ 76015 * sigma 1 n := by omega
      have hsig_eq : 76015 * sigma 1 n = 161280 * (76015 * sigma 1 (71 ^ e6) *
          sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
          sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) := by
        rw [hsig_n]; ring
      rw [hsig_eq] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_pref5_covers
    obtain ⟨Da, hDa_sub, hDa_cov⟩ := covers_mul_prime_pow e6 hD0_sub hD0_cov (by omega)
      hp_last_p (coprime_pref5 71 hp_last_p (by norm_num)) (by norm_num)
    have hU0_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) := by
      have h1 : 1 ≤ sigma 1 (71 ^ e6) :=
        Nat.le_trans (Nat.one_le_pow _ _ hp_last_p.pos) (sigma_prime_pow_ge_self 71 _ hp_last_p)
      calc 50 ≤ 76015 := by norm_num
        _ = 76015 * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hU0_lb : 5473080 ≤ 76015 * sigma 1 (71 ^ e6) := by
      have hl : 72 ≤ sigma 1 (71 ^ e6) := by
        calc 72 = 71 ^ 0 * (71 + 1) := by ring
          _ ≤ 71 ^ ((e6) - 1) * (71 + 1) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp_last_p.pos)
          _ ≤ sigma 1 (71 ^ e6) :=
              sigma_prime_pow_ge_mul_add_one 71 _ hp_last_p he6
      calc 5473080 = 76015 * 72 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hs_ge : ∀ p a, p.Prime → p ≤ p ^ a → p ≤ sigma 1 (p ^ a) := fun p a hp hl =>
      hl.trans (sigma_prime_pow_ge_self p a hp)
    have hg1 : 50 * p1 + 50 ≤ 76015 * sigma 1 (71 ^ e6) := by
      have h6' : p1 ^ 6 ≤ 165282016572827 := by
        have h12 : p1 ≤ p2 := le_trans (Nat.le_add_right p1 2) hp2_ge
        have h13 : p1 ≤ p3 := le_trans h12 (le_trans (Nat.le_add_right p2 2) hp3_ge)
        have h14 : p1 ≤ p4 := le_trans h13 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h15 : p1 ≤ p5 := le_trans h14 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h16 : p1 ≤ p6 := le_trans h15 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc p1 ^ 6 = p1 * p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl h12) h13) h14) h15) h16
          _ ≤ 165282016572827 := hQ_le
      have hb : p1 ≤ 236 := by
        by_contra hc
        have hpow := Nat.pow_le_pow_left (show 237 ≤ p1 by omega) 6
        have hbig : 165282016572827 < 237 ^ 6 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h6') hbig) (Nat.lt_irrefl _)
      exact (show 50 * p1 + 50 ≤ 5473080 by omega).trans hU0_lb
    obtain ⟨D1, hD1_sub, hD1_cov⟩ := covers_mul_prime_pow a1 hDa_sub hDa_cov hU0_ge hp1_p hc_p1 hg1
    have hU1_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) := by
      have h1 : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 ≤ 76015 * sigma 1 (71 ^ e6) := hU0_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg2 : 50 * p2 + 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) := by
      have h5' : 73 * p2 ^ 5 ≤ 165282016572827 := by
        have h23 : p2 ≤ p3 := le_trans (Nat.le_add_right p2 2) hp3_ge
        have h24 : p2 ≤ p4 := le_trans h23 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h25 : p2 ≤ p5 := le_trans h24 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h26 : p2 ≤ p6 := le_trans h25 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 73 * p2 ^ 5 = 73 * (p2 * p2 * p2 * p2 * p2) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul hp1_min (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23) h24) h25) h26)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 165282016572827 := hQ_le
      have hb : p2 ≤ 297 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 73 (Nat.pow_le_pow_left (show 298 ≤ p2 by omega) 5)
        have hbig : 165282016572827 < 73 * 298 ^ 5 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h5') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 * p2 + 50 ≤ 5473080 := by omega
        _ ≤ 76015 * sigma 1 (71 ^ e6) := hU0_lb
        _ = 76015 * sigma 1 (71 ^ e6) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1_le
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow a2 hD1_sub hD1_cov hU1_ge hp2_p hc_p2 hg2
    have hU2_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h1 : 1 ≤ sigma 1 (p2 ^ a2) := le_trans (Nat.one_le_pow _ _ hp2_p.pos) (sigma_prime_pow_ge_self p2 a2 hp2_p)
      calc 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) := hU1_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg3 : 50 * p3 + 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h4' : (73 * 79) * p3 ^ 4 ≤ 165282016572827 := by
        have h34 : p3 ≤ p4 := le_trans (Nat.le_add_right p3 2) hp4_ge
        have h35 : p3 ≤ p5 := le_trans h34 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h36 : p3 ≤ p6 := le_trans h35 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc (73 * 79) * p3 ^ 4 = (73 * 79) * (p3 * p3 * p3 * p3) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) h35) h36)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 165282016572827 := hQ_le
      have hb : p3 ≤ 413 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left (73 * 79) (Nat.pow_le_pow_left (show 414 ≤ p3 by omega) 4)
        have hbig : 165282016572827 < (73 * 79) * 414 ^ 4 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h4') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
        Nat.mul_pos (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p))
      calc 50 * p3 + 50 ≤ 5473080 := by omega
        _ ≤ 76015 * sigma 1 (71 ^ e6) := hU0_lb
        _ = 76015 * sigma 1 (71 ^ e6) * 1 := by ring
        _ ≤ 76015 * sigma 1 (71 ^ e6) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow a3 hD2_sub hD2_cov hU2_ge hp3_p hc_p3 hg3
    have hU3_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h1 : 1 ≤ sigma 1 (p3 ^ a3) := le_trans (Nat.one_le_pow _ _ hp3_p.pos) (sigma_prime_pow_ge_self p3 a3 hp3_p)
      calc 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := hU2_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg4 : 50 * p4 + 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h3' : 478661 * p4 ^ 3 ≤ 165282016572827 := by
        have h45 : p4 ≤ p5 := le_trans (Nat.le_add_right p4 2) hp5_ge
        have h46 : p4 ≤ p6 := le_trans h45 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 478661 * p4 ^ 3 = (73 * 79 * 83) * (p4 * p4 * p4) := by norm_num; ring
          _ ≤ (p1 * p2 * p3) * (p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min)
                (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h45) h46)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 165282016572827 := hQ_le
      have hb : p4 ≤ 703 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 478661 (Nat.pow_le_pow_left (show 704 ≤ p4 by omega) 3)
        have hbig : 165282016572827 < 478661 * 704 ^ 3 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h3') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
        Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p))
      calc 50 * p4 + 50 ≤ 5473080 := by omega
        _ ≤ 76015 * sigma 1 (71 ^ e6) := hU0_lb
        _ = 76015 * sigma 1 (71 ^ e6) * 1 := by ring
        _ ≤ 76015 * sigma 1 (71 ^ e6) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow a4 hD3_sub hD3_cov hU3_ge hp4_p hc_p4 hg4
    have hU4_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h1 : 1 ≤ sigma 1 (p4 ^ a4) := le_trans (Nat.one_le_pow _ _ hp4_p.pos) (sigma_prime_pow_ge_self p4 a4 hp4_p)
      calc 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := hU3_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg5 : 50 * p5 + 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h2' : 42600829 * p5 ^ 2 ≤ 165282016572827 := by
        have h56 : p5 ≤ p6 := le_trans (Nat.le_add_right p5 2) hp6_ge
        calc 42600829 * p5 ^ 2 = (73 * 79 * 83 * 89) * (p5 * p5) := by norm_num; ring
          _ ≤ (p1 * p2 * p3 * p4) * (p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min)
                (Nat.mul_le_mul le_rfl h56)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 165282016572827 := hQ_le
      have hb : p5 ≤ 1971 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 42600829 (Nat.pow_le_pow_left (show 1972 ≤ p5 by omega) 2)
        have hbig : 165282016572827 < 42600829 * 1972 ^ 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h2') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p)))
          (lt_of_lt_of_le (pow_pos hp4_p.pos a4) (sigma_prime_pow_ge_self p4 a4 hp4_p))
      calc 50 * p5 + 50 ≤ 5473080 := by omega
        _ ≤ 76015 * sigma 1 (71 ^ e6) := hU0_lb
        _ = 76015 * sigma 1 (71 ^ e6) * 1 := by ring
        _ ≤ 76015 * sigma 1 (71 ^ e6) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D5, hD5_sub, hD5_cov⟩ := covers_mul_prime_pow a5 hD4_sub hD4_cov hU4_ge hp5_p hc_p5 hg5
    have hU5_ge : 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have h1 : 1 ≤ sigma 1 (p5 ^ a5) := le_trans (Nat.one_le_pow _ _ hp5_p.pos) (sigma_prime_pow_ge_self p5 a5 hp5_p)
      calc 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := hU4_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg6 : 50 * p6 + 50 ≤ 76015 * sigma 1 (71 ^ e6) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have hP5 : 4132280413 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 4132280413 = 73 * 79 * 83 * 89 * 97 := by norm_num
          _ ≤ p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min) hp5_min
      have hs5 : p1 * p2 * p3 * p4 * p5 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
        have s1 := hs_ge p1 a1 hp1_p (hpow_ge p1 a1 hp1_p ha1)
        have s2 := hs_ge p2 a2 hp2_p (hpow_ge p2 a2 hp2_p ha2)
        have s3 := hs_ge p3 a3 hp3_p (hpow_ge p3 a3 hp3_p ha3)
        have s4 := hs_ge p4 a4 hp4_p (hpow_ge p4 a4 hp4_p ha4)
        have s5 := hs_ge p5 a5 hp5_p (hpow_ge p5 a5 hp5_p ha5)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4) s5
      have hmul_b : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤ 5473080 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
        have h1' : 50 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ 50 * 165282016572827 := Nat.mul_le_mul_left 50 hQ_le
        have h2' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) * (p1 * p2 * p3 * p4 * p5) :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num) hP5)
            _ = _ := by ring
        have h3' : 50 * 165282016572827 ≤ 5473079 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          have hnum : 50 * 165282016572827 ≤ 5473079 * 4132280413 ^ 2 := by norm_num
          exact hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP5 2))
        calc (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50)
            = 50 * (p1 * p2 * p3 * p4 * p5 * p6) + 50 * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ 5473079 * (p1 * p2 * p3 * p4 * p5) ^ 2 + (p1 * p2 * p3 * p4 * p5) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 5473080 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤
          (p1 * p2 * p3 * p4 * p5) * (76015 * sigma 1 (71 ^ e6) *
            sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) := by
        calc _ ≤ 5473080 * (p1 * p2 * p3 * p4 * p5) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4 * p5) * (5473080 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ (p1 * p2 * p3 * p4 * p5) * ((76015 * sigma 1 (71 ^ e6)) *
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
  by_cases he6_ge2 : 2 ≤ e6
  · let Qrem := 71 ^ (e6 - 2) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
    have hQrem_pos : 1 ≤ Qrem := by
      dsimp only [Qrem]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos hp_last_p.pos (e6 - 2)) (pow_pos hp1_p.pos (a1 - 1)))
        (pow_pos hp2_p.pos (a2 - 1))) (pow_pos hp3_p.pos (a3 - 1)))
        (pow_pos hp4_p.pos (a4 - 1))) (pow_pos hp5_p.pos (a5 - 1)))
        (pow_pos hp6_p.pos (a6 - 1))
    have hn_fac : n = Qrem * (429568815 * (p1 * p2 * p3 * p4 * p5 * p6)) := by
      rw [hn_eq]
      have hl : 71 ^ e6 = 71 ^ (e6 - 2) * 71 ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel he6_ge2]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      have h6 : p6 ^ a6 = p6 ^ (a6 - 1) * p6 := by conv_lhs => rw [← Nat.sub_add_cancel ha6, pow_succ]
      rw [hl, h1, h2, h3, h4, h5, h6]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (824624640 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have sl := sigma_prime_pow_ge_mul_sq 71 e6 hp_last_p he6_ge2
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have s6 := sigma_prime_pow_ge_mul_add_one p6 a6 hp6_p ha6
      have hS2_eq : 824624640 = 161280 * (1 + 71 + 71 * 71) := by norm_num
      calc Qrem * (824624640 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)))
          = 161280 * (71 ^ (e6 - 2) * (1 + 71 + 71 * 71)) *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) *
              (p5 ^ (a5 - 1) * (p5 + 1)) * (p6 ^ (a6 - 1) * (p6 + 1)) := by
            rw [hS2_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 429568815 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
      have : 429568815 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        rw [hn_fac]; exact Nat.le_mul_of_pos_left _ hQrem_pos
      omega
    have hle : 824624640 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        (2 * 429568815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos; exact hp6_p.pos
      have h1 : Qrem * (824624640 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤
          Qrem * ((2 * 429568815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 429568815 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_6_gen (M_vol := 429568815) (M_sig := 429568815) (S_M := 824624640) (B := 116)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have he6_eq1 : e6 = 1 := by omega
  subst he6_eq1
  by_cases ha_ge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5 ∨ 2 ≤ a6
  · let Qrem := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1) * p6 ^ (a6 - 1)
    have hQrem_lb : 73 ≤ Qrem := by
      rcases ha_ge2 with h | h | h | h | h | h
      · have hp' : 73 ≤ p1 ^ (a1 - 1) :=
          (show 73 ≤ p1 ^ 1 by simpa using hp1_min).trans (Nat.pow_le_pow_right hp1_p.pos (by omega))
        calc 73 = 73 * 1 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hp' (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 73 ≤ p2 ^ (a2 - 1) :=
          (show 73 ≤ p2 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp2_p.pos (by omega))
        calc 73 = 1 * 73 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) hp') (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 73 ≤ p3 ^ (a3 - 1) :=
          (show 73 ≤ p3 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp3_p.pos (by omega))
        calc 73 = 1 * 1 * 73 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) hp')
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 73 ≤ p4 ^ (a4 - 1) :=
          (show 73 ≤ p4 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp4_p.pos (by omega))
        calc 73 = 1 * 1 * 1 * 73 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              hp') (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 73 ≤ p5 ^ (a5 - 1) :=
          (show 73 ≤ p5 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp5_p.pos (by omega))
        calc 73 = 1 * 1 * 1 * 1 * 73 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) hp') (pow_pos hp6_p.pos _)
      · have hp' : 73 ≤ p6 ^ (a6 - 1) :=
          (show 73 ≤ p6 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp6_p.pos (by omega))
        calc 73 = 1 * 1 * 1 * 1 * 1 * 73 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) hp'
    have hQrem_pos : 1 ≤ Qrem := by omega
    have hn_fac : n = Qrem * (6050265 * (p1 * p2 * p3 * p4 * p5 * p6)) := by
      rw [hn_eq, pow_one]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      have h6 : p6 ^ a6 = p6 ^ (a6 - 1) * p6 := by conv_lhs => rw [← Nat.sub_add_cancel ha6, pow_succ]
      rw [h1, h2, h3, h4, h5, h6]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have hsp_last : sigma 1 (71 ^ 1) = 72 := by
        have := sigma_prime_pow_eq 71 1 hp_last_p; simpa [Finset.sum_range_succ, add_comm] using this
      rw [hsp_last]
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have s6 := sigma_prime_pow_ge_mul_add_one p6 a6 hp6_p ha6
      have hS1_eq : 11612160 = 161280 * 72 := by norm_num
      calc Qrem * (11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)))
          = 161280 * 72 *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) *
              (p5 ^ (a5 - 1) * (p5 + 1)) * (p6 ^ (a6 - 1) * (p6 + 1)) := by
            rw [hS1_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 441669345 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
      have : 441669345 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        rw [hn_fac]
        calc 441669345 * (p1 * p2 * p3 * p4 * p5 * p6) = 73 * (6050265 * (p1 * p2 * p3 * p4 * p5 * p6)) := by ring
          _ ≤ Qrem * (6050265 * (p1 * p2 * p3 * p4 * p5 * p6)) := Nat.mul_le_mul_right _ hQrem_lb
      omega
    have hle : 11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        (2 * 6050265 + 1) * (p1 * p2 * p3 * p4 * p5 * p6) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos; exact hp6_p.pos
      have h1 : Qrem * (11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤
          Qrem * ((2 * 6050265 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 6050265 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_6_gen (M_vol := 441669345) (M_sig := 6050265) (S_M := 11612160) (B := 115)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have ha1_1 : a1 = 1 := by omega
  have ha2_1 : a2 = 1 := by omega
  have ha3_1 : a3 = 1 := by omega
  have ha4_1 : a4 = 1 := by omega
  have ha5_1 : a5 = 1 := by omega
  have ha6_1 : a6 = 1 := by omega
  subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1; subst ha5_1; subst ha6_1
  have hn_a1 : n = 6050265 * (p1 * p2 * p3 * p4 * p5 * p6) := by
    rw [hn_eq]; simp only [pow_one]; ring
  have hsig_a1 : sigma 1 n = 11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
    rw [hsig_n]
    have sp : ∀ p, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
      have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
    rw [sp 71 hp_last_p, sp p1 hp1_p, sp p2 hp2_p, sp p3 hp3_p, sp p4 hp4_p, sp p5 hp5_p, sp p6 hp6_p]
    ring
  have hdio : 387072 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      403351 * (p1 * p2 * p3 * p4 * p5 * p6) + 1 := by
    rw [hsig_a1, hn_a1] at he30
    have hmul : 30 * (387072 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
        30 * (403351 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) := by
      have hL : 30 * (387072 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
          11612160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
      have hR : 30 * (403351 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) =
          2 * (6050265 * (p1 * p2 * p3 * p4 * p5 * p6)) + 30 := by ring
      rw [hL, hR]; exact he30
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  have hp1_hi : 73 ≤ p1 := by
    omega
  have hnvol : 6050265 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by rwa [← hn_a1]
  have hvol : p1 * p2 * p3 * p4 * p5 * p6 < 165282016572828 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hnvol (by norm_num : 10 ^ 21 ≤ 6050265 * 165282016572828))
  have hp1_le : p1 ≤ 131 :=
    p1_le_max hp1_p hp2_p hp3_p hp4_p hp5_p hp6_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hdio
  have hp2_hi : p2 ≤ 1231 := by
    by_contra hgt
    have hp2_cut : 1237 ≤ p2 := by
      have hnot : ∀ x, 1232 ≤ x → x ≤ 1236 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have h3c : 1237 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge
    have h4c : 1237 + 4 ≤ p4 := le_trans (Nat.add_le_add_right h3c 2) hp4_ge
    have h5c : 1237 + 6 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 1237 + 8 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 73 * 1237 * (1237 + 2) * (1237 + 4) * (1237 + 6) * (1237 + 8) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_cut) h3c) h4c) h5c) h6c
    have hbig : 165282016572828 ≤ 73 * 1237 * (1237 + 2) * (1237 + 4) * (1237 + 6) * (1237 + 8) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp2_next : 79 ≤ p2 := by
    have hnot : ∀ x, 75 ≤ x → x ≤ 78 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p2 (le_trans (Nat.add_le_add_right hp1_hi 2) hp2_ge) hle hp2_p)
  have hp3_hi : p3 ≤ 1231 := by
    by_contra hgt
    have hp3_cut : 1237 ≤ p3 := by
      have hnot : ∀ x, 1232 ≤ x → x ≤ 1236 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
    have h4c : 1237 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge
    have h5c : 1237 + 4 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 1237 + 6 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 73 * 79 * 1237 * (1237 + 2) * (1237 + 4) * (1237 + 6) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_cut) h4c) h5c) h6c
    have hbig : 165282016572828 ≤ 73 * 79 * 1237 * (1237 + 2) * (1237 + 4) * (1237 + 6) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp3_next : 83 ≤ p3 := by
    have hnot : ∀ x, 81 ≤ x → x ≤ 82 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p3 (le_trans (Nat.add_le_add_right hp2_next 2) hp3_ge) hle hp3_p)
  have hp4_hi : p4 ≤ 1231 := by
    by_contra hgt
    have hp4_cut : 1237 ≤ p4 := by
      have hnot : ∀ x, 1232 ≤ x → x ≤ 1236 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p4 (Nat.lt_of_not_ge hgt) hle hp4_p)
    have h5c : 1237 + 2 ≤ p5 := le_trans (Nat.add_le_add_right hp4_cut 2) hp5_ge
    have h6c : 1237 + 4 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 73 * 79 * 83 * 1237 * (1237 + 2) * (1237 + 4) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_next) hp4_cut) h5c) h6c
    have hbig : 165282016572828 ≤ 73 * 79 * 83 * 1237 * (1237 + 2) * (1237 + 4) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp1_in : p1 ∈ [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by
    have hm := mem_primesAll hp1_p hp1_hi (le_trans hp1_le (by norm_num : 131 ≤ 1231))
    have hf : p1 ∈ primesAll.filter (fun x => Nat.ble x 131) :=
      List.mem_filter.mpr ⟨hm, Nat.ble_eq.mpr hp1_le⟩
    have heq : primesAll.filter (fun x => Nat.ble x 131) = [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] := by rfl
    rwa [heq] at hf
  have hp2_lo : 73 ≤ p2 := le_trans hp1_hi (le_trans (Nat.le_add_right p1 2) hp2_ge)
  have hp3_lo : 73 ≤ p3 := le_trans hp2_lo (le_trans (Nat.le_add_right p2 2) hp3_ge)
  have hp4_lo : 73 ≤ p4 := le_trans hp3_lo (le_trans (Nat.le_add_right p3 2) hp4_ge)
  have hp5_lo : 73 ≤ p5 := le_trans hp4_lo (le_trans (Nat.le_add_right p4 2) hp5_ge)
  have hp1_eqs : p1 = 73 ∨ p1 = 79 ∨ p1 = 83 ∨ p1 = 89 ∨ p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 ∨ p1 = 113 ∨ p1 = 127 ∨ p1 = 131 := by simpa using hp1_in
  rcases hp1_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_p1_73 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_79 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_83 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_89 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_97 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_101 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_103 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_107 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_109 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_113 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_127 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_131 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
