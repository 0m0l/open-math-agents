import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-!
# Proof of `H2` under `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1`

Closed box `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(47,1,true)], 91, 6`.
1. Since `15 ∣ n` with `n` odd and `60 ∣ σ(n)`, `σ(n) - 2n ≡ 30 (mod 60)`.
   Proper divisors of `85215 = 3·5·13·19·23` cover `[50, 76015]` via kernel-`rfl`
   `checkSubTbl` (`l0TblA/B/C`) + `covers_greedy`; iterating
   `covers_mul_prime_pow` forces `σ(n) = 2n + 30`.
2. Pure `ℕ` 6-variable AM-GM (`contra_6_gen`) rules out all `e ≥ 2` (if unfixed) and all
   `e = 1` with any exponent `a_i ≥ 2`.
3. Kernel-`rfl` short-circuiting `checkP2_body`/`checkP3_body`/`checkP4_body`/`ok5_tail`
   checks (`contra_4`/`contra_3`/`contra_2`/`d ∣ (A - 1)`) over `144` primes
   `[97, 997]` eliminate every remaining tuple (`p5_cut = 1009`,
   `121` `(p1,p2)` + `758` `(p1,p2,p3)` lemmas, `378186` active `ok5` checks).
-/

namespace OMA.P_E470_Full_k6_47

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

private def primesAll : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private lemma primesAll_cb_0 :
    (List.range 60).all (fun i =>
      let x := 97 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_1 :
    (List.range 60).all (fun i =>
      let x := 157 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_2 :
    (List.range 60).all (fun i =>
      let x := 217 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_3 :
    (List.range 60).all (fun i =>
      let x := 277 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_4 :
    (List.range 60).all (fun i =>
      let x := 337 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_5 :
    (List.range 60).all (fun i =>
      let x := 397 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_6 :
    (List.range 60).all (fun i =>
      let x := 457 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_7 :
    (List.range 60).all (fun i =>
      let x := 517 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_8 :
    (List.range 60).all (fun i =>
      let x := 577 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_9 :
    (List.range 60).all (fun i =>
      let x := 637 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_10 :
    (List.range 60).all (fun i =>
      let x := 697 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_11 :
    (List.range 60).all (fun i =>
      let x := 757 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_12 :
    (List.range 60).all (fun i =>
      let x := 817 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_13 :
    (List.range 60).all (fun i =>
      let x := 877 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_14 :
    (List.range 60).all (fun i =>
      let x := 937 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_15 :
    (List.range 1).all (fun i =>
      let x := 997 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl

private lemma mem_primesAll {x : ℕ} (hx : x.Prime) (hlo : 97 ≤ x) (hhi : x ≤ 997) :
    x ∈ primesAll := by
  have hb : (Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by
    by_cases hc0 : x ≤ 156
    · have hb := List.all_eq_true.mp primesAll_cb_0 (x - 97) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 97 + (x - 97) = x by omega] at hb
    by_cases hc1 : x ≤ 216
    · have hb := List.all_eq_true.mp primesAll_cb_1 (x - 157) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 157 + (x - 157) = x by omega] at hb
    by_cases hc2 : x ≤ 276
    · have hb := List.all_eq_true.mp primesAll_cb_2 (x - 217) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 217 + (x - 217) = x by omega] at hb
    by_cases hc3 : x ≤ 336
    · have hb := List.all_eq_true.mp primesAll_cb_3 (x - 277) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 277 + (x - 277) = x by omega] at hb
    by_cases hc4 : x ≤ 396
    · have hb := List.all_eq_true.mp primesAll_cb_4 (x - 337) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 337 + (x - 337) = x by omega] at hb
    by_cases hc5 : x ≤ 456
    · have hb := List.all_eq_true.mp primesAll_cb_5 (x - 397) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 397 + (x - 397) = x by omega] at hb
    by_cases hc6 : x ≤ 516
    · have hb := List.all_eq_true.mp primesAll_cb_6 (x - 457) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 457 + (x - 457) = x by omega] at hb
    by_cases hc7 : x ≤ 576
    · have hb := List.all_eq_true.mp primesAll_cb_7 (x - 517) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 517 + (x - 517) = x by omega] at hb
    by_cases hc8 : x ≤ 636
    · have hb := List.all_eq_true.mp primesAll_cb_8 (x - 577) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 577 + (x - 577) = x by omega] at hb
    by_cases hc9 : x ≤ 696
    · have hb := List.all_eq_true.mp primesAll_cb_9 (x - 637) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 637 + (x - 637) = x by omega] at hb
    by_cases hc10 : x ≤ 756
    · have hb := List.all_eq_true.mp primesAll_cb_10 (x - 697) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 697 + (x - 697) = x by omega] at hb
    by_cases hc11 : x ≤ 816
    · have hb := List.all_eq_true.mp primesAll_cb_11 (x - 757) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 757 + (x - 757) = x by omega] at hb
    by_cases hc12 : x ≤ 876
    · have hb := List.all_eq_true.mp primesAll_cb_12 (x - 817) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 817 + (x - 817) = x by omega] at hb
    by_cases hc13 : x ≤ 936
    · have hb := List.all_eq_true.mp primesAll_cb_13 (x - 877) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 877 + (x - 877) = x by omega] at hb
    by_cases hc14 : x ≤ 996
    · have hb := List.all_eq_true.mp primesAll_cb_14 (x - 937) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 937 + (x - 937) = x by omega] at hb
    have hb := List.all_eq_true.mp primesAll_cb_15 (x - 997) (List.mem_range.mpr (by omega))
    dsimp only at hb; rwa [show 997 + (x - 997) = x by omega] at hb
  simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
  have hnotd : ∀ q : ℕ, q.Prime → q ≤ 31 → x % q ≠ 0 := fun q hq hqle hmod => by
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
      Nat.ble 249681344184485 (pp5 * (p5 + 2)) ||
      Nat.ble (A * (p5 + 3)) (B * (p5 + 2)) ||
      (ok5_tail 249681344184484 pp5 A B p5 && checkP4_go pp4 A4 B4 rest)

private def checkP4_body (pp4 A4 B4 : ℕ) (ps : List ℕ) : Bool :=
  let Mp4 := 15 * B4
  let Sp4 := 30 * A4
  let c2 :=
    if Nat.blt Sp4 (2 * Mp4 + 1) then
      let B2 := (2 * Sp4) / (2 * Mp4 + 1 - Sp4)
      Nat.ble 1000000000000000000000 (Mp4 * B2 * B2)
    else true
  c2 ||
  ((Nat.ble 249681344184485 (pp4 * 1009 * (1009 + 2)) ||
    Nat.ble (A4 * (1009 + 1) * (1009 + 3)) (B4 * 1009 * (1009 + 2))) &&
   checkP4_go pp4 A4 B4 ps)

private def checkP3_go (pp3 A3 B3 : ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
      let pp4 := pp3 * p4
      let A4 := A3 * (p4 + 1)
      let B4 := B3 * p4
      Nat.ble 249681344184485 (pp4 * (p4 + 2) * (p4 + 4)) ||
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
      Nat.ble 249681344184485 (pp3 * (p3 + 2) * (p3 + 4) * (p3 + 6)) ||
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
    (hvol : pp4 * p5 * p6 < 249681344184485)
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
        exact ok5_core (lim := 249681344184484) (by norm_num) (Nat.mul_pos hpp4_pos hp5_pos) hA5 h56 hvol hdio hok5
      · exact ih hrest hmem hpw

private lemma checkP4_body_sound {pp4 A4 B4 p5 p6 : ℕ} {ps : List ℕ}
    (hok : checkP4_body pp4 A4 B4 ps = true)
    (hpp4_pos : 0 < pp4)
    (hA4 : 2 ≤ A4)
    (hsort : ps.Pairwise (· < ·))
    (hp5_in : p5 ≤ 997 → p5 ∈ ps)
    (hp5_p : p5.Prime)
    (hp5_lo : 97 ≤ p5)
    (h56 : p5 + 2 ≤ p6)
    (hvol : pp4 * p5 * p6 < 249681344184485)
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
  · have hp5_le : p5 ≤ 997 := by
      by_contra hgt
      have hp5_cut : 1009 ≤ p5 := by
        have hnot : ∀ x, 998 ≤ x → x ≤ 1008 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p5 (by omega) (by omega) hp5_p
      rcases hcut with hv5 | ha5
      · have hle_v : pp4 * 1009 * (1009 + 2) ≤ pp4 * p5 * p6 := by
          have := Nat.mul_le_mul hp5_cut (show 1009 + 2 ≤ p6 by omega)
          calc _ = pp4 * (1009 * (1009 + 2)) := by ring
            _ ≤ pp4 * (p5 * p6) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        exact absurd (lt_of_le_of_lt (le_trans hv5 hle_v) hvol) (Nat.lt_irrefl _)
      · have hm := abund_mono_2 (A := A4) (B := B4) (x := 1009) (u := 1009 + 2) (y := p5) (v := p6)
          (by norm_num) (by norm_num) hp5_cut (le_trans (Nat.add_le_add_right hp5_cut 2) h56)
          (by
            calc _ = A4 * (1009 + 1) * (1009 + 3) := by ring
              _ ≤ B4 * 1009 * (1009 + 2) := ha5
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
    (hp5_p : p5.Prime) (hp5_lo : 97 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 249681344184485)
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
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997)
    (hp5_lo : 97 ≤ p5)
    (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp3 * p4 * p5 * p6 < 249681344184485)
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
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997)
    (hp5_lo : 97 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 249681344184485)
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
    (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997)
    (hp5_lo : 97 ≤ p5)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hvol : pp2 * p3 * p4 * p5 * p6 < 249681344184485)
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

set_option maxRecDepth 2000 in private lemma ck3_97_101_103 : checkP3_body 1009091 268262572032 269434360637 (primesAll.filter (fun y => Nat.blt 103 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_107 : checkP3_body 1048279 278580363264 279897830953 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_109 : checkP3_body 1067873 283739258880 285129566111 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_113 : checkP3_body 1107061 294057050112 295593036427 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_127 : checkP3_body 1244219 330169319424 332215182533 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_131 : checkP3_body 1283407 340487110656 342678652849 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_137 : checkP3_body 1342189 355963797504 358373858323 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_139 : checkP3_body 1361783 361122693120 363605593481 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_149 : checkP3_body 1459753 386917171200 389764269271 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_151 : checkP3_body 1479347 392076066816 394996004429 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_157 : checkP3_body 1538129 407552753664 410691209903 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_163 : checkP3_body 1596911 423029440512 426386415377 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_167 : checkP3_body 1636099 433347231744 436849885693 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_173 : checkP3_body 1694881 448823918592 452545091167 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_179 : checkP3_body 1753663 464300605440 468240296641 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_181 : checkP3_body 1773257 469459501056 473472031799 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_191 : checkP3_body 1871227 495253979136 499630707589 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_193 : checkP3_body 1890821 500412874752 504862442747 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_197 : checkP3_body 1930009 510730665984 515325913063 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_199 : checkP3_body 1949603 515889561600 520557648221 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_211 : checkP3_body 2067167 546842935296 551948059169 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_223 : checkP3_body 2184731 577796308992 583338470117 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_227 : checkP3_body 2223919 588114100224 593801940433 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_229 : checkP3_body 2243513 593272995840 599033675591 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_233 : checkP3_body 2282701 603590787072 609497145907 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_239 : checkP3_body 2341483 619067473920 625192351381 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_241 : checkP3_body 2361077 624226369536 630424086539 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_251 : checkP3_body 2459047 650020847616 656582762329 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_257 : checkP3_body 2517829 665497534464 672277967803 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_263 : checkP3_body 2576611 680974221312 687973173277 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_269 : checkP3_body 2635393 696450908160 703668378751 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_271 : checkP3_body 2654987 701609803776 708900113909 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_277 : checkP3_body 2713769 717086490624 724595319383 (primesAll.filter (fun y => Nat.blt 277 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_101_281 : checkP3_body 2752957 727404281856 735058789699 (primesAll.filter (fun y => Nat.blt 281 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_107 : checkP3_body 1069037 284042723328 285440362259 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_109 : checkP3_body 1089019 289302773760 290775696133 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_113 : checkP3_body 1128983 299822874624 301446363881 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_127 : checkP3_body 1268857 336643227648 338793700999 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_131 : checkP3_body 1308821 347163328512 349464368747 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_137 : checkP3_body 1368767 362943479808 365470370369 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_139 : checkP3_body 1388749 368203530240 370805704243 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_149 : checkP3_body 1488659 394503782400 397482373613 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_151 : checkP3_body 1508641 399763832832 402817707487 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_157 : checkP3_body 1568587 415543984128 418823709109 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_163 : checkP3_body 1628533 431324135424 434829710731 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_167 : checkP3_body 1668497 441844236288 445500378479 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_173 : checkP3_body 1728443 457624387584 461506380101 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_179 : checkP3_body 1788389 473404538880 477512381723 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_181 : checkP3_body 1808371 478664589312 482847715597 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_191 : checkP3_body 1908281 504964841472 509524384967 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_193 : checkP3_body 1928263 510224891904 514859718841 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_197 : checkP3_body 1968227 520744992768 525530386589 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_199 : checkP3_body 1988209 526005043200 530865720463 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_211 : checkP3_body 2108101 557565345792 562877723707 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_223 : checkP3_body 2227993 589125648384 594889726951 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_227 : checkP3_body 2267957 599645749248 605560394699 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_229 : checkP3_body 2287939 604905799680 610895728573 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_233 : checkP3_body 2327903 615425900544 621566396321 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_239 : checkP3_body 2387849 631206051840 637572397943 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_241 : checkP3_body 2407831 636466102272 642907731817 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_251 : checkP3_body 2507741 662766354432 669584401187 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_257 : checkP3_body 2567687 678546505728 685590402809 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_263 : checkP3_body 2627633 694326657024 701596404431 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_269 : checkP3_body 2687579 710106808320 717602406053 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_271 : checkP3_body 2707561 715366858752 722937739927 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_103_277 : checkP3_body 2767507 731147010048 738943741549 (primesAll.filter (fun y => Nat.blt 277 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_109 : checkP3_body 1131311 300429803520 302067956177 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_113 : checkP3_body 1172827 311354523648 313153018789 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_127 : checkP3_body 1318133 349591044096 351950737931 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_131 : checkP3_body 1359649 360515764224 363035800543 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_137 : checkP3_body 1421923 376902844416 379663394461 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_139 : checkP3_body 1442681 382365204480 385205925767 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_149 : checkP3_body 1546471 409677004800 412918582297 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_151 : checkP3_body 1567229 415139364864 418461113603 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_157 : checkP3_body 1629503 431526445056 435088707521 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_163 : checkP3_body 1691777 447913525248 451716301439 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_167 : checkP3_body 1733293 458838245376 462801364051 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_173 : checkP3_body 1795567 475225325568 479428957969 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_179 : checkP3_body 1857841 491612405760 496056551887 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_181 : checkP3_body 1878599 497074765824 501599083193 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_191 : checkP3_body 1982389 524386566144 529311739723 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_193 : checkP3_body 2003147 529848926208 534854271029 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_197 : checkP3_body 2044663 540773646336 545939333641 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_199 : checkP3_body 2065421 546236006400 551481864947 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_211 : checkP3_body 2189969 579010166784 584737052783 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_223 : checkP3_body 2314517 611784327168 617992240619 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_227 : checkP3_body 2356033 622709047296 629077303231 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_229 : checkP3_body 2376791 628171407360 634619834537 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_233 : checkP3_body 2418307 639096127488 645704897149 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_239 : checkP3_body 2480581 655483207680 662332491067 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_241 : checkP3_body 2501339 660945567744 667875022373 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_251 : checkP3_body 2605129 688257368064 695587678903 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_257 : checkP3_body 2667403 704644448256 712215272821 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_263 : checkP3_body 2729677 721031528448 728842866739 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_269 : checkP3_body 2791951 737418608640 745470460657 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_107_271 : checkP3_body 2812709 742880968704 751012991963 (primesAll.filter (fun y => Nat.blt 271 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_113 : checkP3_body 1194749 317120348160 319006346243 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_127 : checkP3_body 1342771 356064952320 358529256397 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_131 : checkP3_body 1385063 367191982080 369821516441 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_137 : checkP3_body 1448501 383882526720 386759906507 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_139 : checkP3_body 1469647 389446041600 392406036529 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_149 : checkP3_body 1575377 417263616000 420636686639 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_151 : checkP3_body 1596523 422827130880 426282816661 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_157 : checkP3_body 1659961 439517675520 443221206727 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_163 : checkP3_body 1723399 456208220160 460159596793 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_167 : checkP3_body 1765691 467335249920 471451856837 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_173 : checkP3_body 1829129 484025794560 488390246903 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_179 : checkP3_body 1892567 500716339200 505328636969 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_181 : checkP3_body 1913713 506279854080 510974766991 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_191 : checkP3_body 2019443 534097428480 539205417101 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_193 : checkP3_body 2040589 539660943360 544851547123 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_197 : checkP3_body 2082881 550787973120 556143807167 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_199 : checkP3_body 2104027 556351488000 561789937189 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_211 : checkP3_body 2230903 589732577280 595666717321 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_223 : checkP3_body 2357779 623113666560 629543497453 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_227 : checkP3_body 2400071 634240696320 640835757497 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_229 : checkP3_body 2421217 639804211200 646481887519 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_233 : checkP3_body 2463509 650931240960 657774147563 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_239 : checkP3_body 2526947 667621785600 674712537629 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_241 : checkP3_body 2548093 673185300480 680358667651 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_251 : checkP3_body 2653823 701002874880 708589317761 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_257 : checkP3_body 2717261 717693419520 725527707827 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_109_263 : checkP3_body 2780699 734383964160 742466097893 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_127 : checkP3_body 1392047 369012768768 371686293329 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_131 : checkP3_body 1435891 380544417792 383392948237 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_137 : checkP3_body 1501657 397841891328 400952930599 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_139 : checkP3_body 1523579 403607715840 406806258053 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_149 : checkP3_body 1633189 432436838400 436072895323 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_151 : checkP3_body 1655111 438202662912 441926222777 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_157 : checkP3_body 1720877 455500136448 459486205139 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_163 : checkP3_body 1786643 472797609984 477046187501 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_167 : checkP3_body 1830487 484329259008 488752842409 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_173 : checkP3_body 1896253 501626732544 506312824771 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_179 : checkP3_body 1962019 518924206080 523872807133 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_181 : checkP3_body 1983941 524690030592 529726134587 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_191 : checkP3_body 2093551 553519153152 558992771857 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_193 : checkP3_body 2115473 559284977664 564846099311 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_197 : checkP3_body 2159317 570816626688 576552754219 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_199 : checkP3_body 2181239 576582451200 582406081673 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_211 : checkP3_body 2312771 611177398272 617526046397 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_223 : checkP3_body 2444303 645772345344 652646011121 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_227 : checkP3_body 2488147 657303994368 664352666029 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_229 : checkP3_body 2510069 663069818880 670205993483 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_233 : checkP3_body 2553913 674601467904 681912648391 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_239 : checkP3_body 2619679 691898941440 699472630753 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_241 : checkP3_body 2641601 697664765952 705325958207 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_251 : checkP3_body 2751211 726493888512 734592595477 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_113_257 : checkP3_body 2816977 743791362048 752152577839 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_131 : checkP3_body 1613789 427277942784 430892959523 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_137 : checkP3_body 1687703 446699667456 450628514921 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_139 : checkP3_body 1712341 453173575680 457207033387 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_149 : checkP3_body 1835531 485543116800 490099625717 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_151 : checkP3_body 1860169 492017025024 496678144183 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_157 : checkP3_body 1934083 511438749696 516413699581 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_163 : checkP3_body 2007997 530860474368 536149254979 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_167 : checkP3_body 2057273 543808290816 549306291911 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_173 : checkP3_body 2131187 563230015488 569041847309 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_179 : checkP3_body 2205101 582651740160 588777402707 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_181 : checkP3_body 2229739 589125648384 595355921173 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_191 : checkP3_body 2352929 621495189504 628248513503 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_193 : checkP3_body 2377567 627969097728 634827031969 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_197 : checkP3_body 2426843 640916914176 647984068901 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_199 : checkP3_body 2451481 647390822400 654562587367 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_211 : checkP3_body 2599309 686234271744 694033698163 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_223 : checkP3_body 2747137 725077721088 733504808959 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_227 : checkP3_body 2796413 738025537536 746661845891 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_229 : checkP3_body 2821051 744499445760 753240364357 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_233 : checkP3_body 2870327 757447262208 766397401289 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_239 : checkP3_body 2944241 776868986880 786132956687 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_127_241 : checkP3_body 2968879 783342895104 792711475153 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_137 : checkP3_body 1740859 460659032064 464821539013 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_139 : checkP3_body 1766273 467335249920 471607254911 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_149 : checkP3_body 1893343 500716339200 505535834401 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_151 : checkP3_body 1918757 507392557056 512321550299 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_157 : checkP3_body 1994999 527421210624 532678697993 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_163 : checkP3_body 2071241 547449864192 553035845687 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_167 : checkP3_body 2122069 560802299904 566607277483 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_173 : checkP3_body 2198311 580830953472 586964425177 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_179 : checkP3_body 2274553 600859607040 607321572871 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_181 : checkP3_body 2299967 607535824896 614107288769 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_191 : checkP3_body 2427037 640916914176 648035868259 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_193 : checkP3_body 2452451 647593132032 654821584157 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_197 : checkP3_body 2503279 660945567744 668393015953 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_199 : checkP3_body 2528693 667621785600 675178731851 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_211 : checkP3_body 2681177 707679092736 715893027239 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_223 : checkP3_body 2833661 747736399872 756607322627 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_227 : checkP3_body 2884489 761088835584 770178754423 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_229 : checkP3_body 2909903 767765053440 776964470321 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_233 : checkP3_body 2960731 781117489152 790535902117 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_239 : checkP3_body 3036973 801146142720 810893049811 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_131_241 : checkP3_body 3062387 807822360576 817678765709 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_139 : checkP3_body 1847171 488577761280 493207587197 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_149 : checkP3_body 1980061 523476172800 528690147427 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_151 : checkP3_body 2006639 530455855104 535786659473 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_157 : checkP3_body 2086373 551394902016 557076195611 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_163 : checkP3_body 2166107 572333948928 578365731749 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_167 : checkP3_body 2219263 586293313536 592558755841 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_173 : checkP3_body 2298997 607232360448 613848291979 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_179 : checkP3_body 2378731 628171407360 635137828117 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_181 : checkP3_body 2405309 635151089664 642234340163 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_191 : checkP3_body 2538199 670049501184 677716900393 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_193 : checkP3_body 2564777 677029183488 684813412439 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_197 : checkP3_body 2617933 690988548096 699006436531 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_199 : checkP3_body 2644511 697968230400 706102948577 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_211 : checkP3_body 2803979 739846324224 748682020853 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_223 : checkP3_body 2963447 781724418048 791261093129 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_227 : checkP3_body 3016603 795683782656 805454117221 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_229 : checkP3_body 3043181 802663464960 812550629267 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_137_233 : checkP3_body 3096337 816622829568 826743653359 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_149 : checkP3_body 2008967 531062784000 536408251769 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_151 : checkP3_body 2035933 538143621120 543608362531 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_157 : checkP3_body 2116831 559386132480 565208694817 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_163 : checkP3_body 2197729 580628643840 586809027103 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_167 : checkP3_body 2251661 594790318080 601209248627 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_173 : checkP3_body 2332559 616032829440 622809580913 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_179 : checkP3_body 2413457 637275340800 644409913199 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_181 : checkP3_body 2440423 644356177920 651610023961 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_191 : checkP3_body 2575253 679760363520 687610577771 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_193 : checkP3_body 2602219 686841200640 694810688533 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_197 : checkP3_body 2656151 701002874880 709210910057 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_199 : checkP3_body 2683117 708083712000 716411020819 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_211 : checkP3_body 2844913 750568734720 759611685391 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_223 : checkP3_body 3006709 793053757440 802812349963 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_227 : checkP3_body 3060641 807215431680 817212571487 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_229 : checkP3_body 3087607 814296268800 824412682249 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_97_139_233 : checkP3_body 3141539 828457943040 838812903773 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_149 : checkP2_body 14453 3793305600 3859052171 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_151 : checkP2_body 14647 3843883008 3910851529 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_157 : checkP2_body 15229 3995615232 4066249603 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_163 : checkP2_body 15811 4147347456 4221647677 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_167 : checkP2_body 16199 4248502272 4325246393 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_173 : checkP2_body 16781 4400234496 4480644467 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_179 : checkP2_body 17363 4551966720 4636042541 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_181 : checkP2_body 17557 4602544128 4687841899 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_191 : checkP2_body 18527 4855431168 4946838689 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_193 : checkP2_body 18721 4906008576 4998638047 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_197 : checkP2_body 19109 5007163392 5102236763 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_97_199 : checkP2_body 19303 5057740800 5154036121 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_107 : checkP3_body 1113121 295636303872 297211098847 (primesAll.filter (fun y => Nat.blt 107 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_109 : checkP3_body 1133927 301111050240 302766446489 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_113 : checkP3_body 1175539 312060542976 313877141773 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_127 : checkP3_body 1321181 350383767552 352764575267 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_131 : checkP3_body 1362793 361333260288 363875270551 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_137 : checkP3_body 1425211 377757499392 380541313477 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_139 : checkP3_body 1446017 383232245760 386096661119 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_149 : checkP3_body 1550047 410605977600 413873399329 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_151 : checkP3_body 1570853 416080723968 419428746971 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_157 : checkP3_body 1633271 432504963072 436094789897 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_163 : checkP3_body 1695689 448929202176 452760832823 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_167 : checkP3_body 1737301 459878694912 463871528107 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_173 : checkP3_body 1799719 476302934016 480537571033 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_179 : checkP3_body 1862137 492727173120 497203613959 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_181 : checkP3_body 1882943 498201919488 502758961601 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_191 : checkP3_body 1986973 525575651328 530535699811 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_193 : checkP3_body 2007779 531050397696 536091047453 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_197 : checkP3_body 2049391 541999890432 547201742737 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_199 : checkP3_body 2070197 547474636800 552757090379 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_211 : checkP3_body 2195033 580323115008 586089176231 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_223 : checkP3_body 2319869 613171593216 619421262083 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_227 : checkP3_body 2361481 624121085952 630531957367 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_229 : checkP3_body 2382287 629595832320 636087305009 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_233 : checkP3_body 2423899 640545325056 647198000293 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_239 : checkP3_body 2486317 656969564160 663864043219 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_241 : checkP3_body 2507123 662444310528 669419390861 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_251 : checkP3_body 2611153 689818042368 697196129071 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_257 : checkP3_body 2673571 706242281472 713862171997 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_263 : checkP3_body 2735989 722666520576 730528214923 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_103_269 : checkP3_body 2798407 739090759680 747194257849 (primesAll.filter (fun y => Nat.blt 269 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_109 : checkP3_body 1177963 312692244480 314524366741 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_113 : checkP3_body 1221191 324062871552 326066545337 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_127 : checkP3_body 1372489 363860066304 366464170423 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_131 : checkP3_body 1415717 375230693376 378006349019 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_137 : checkP3_body 1480559 392286633984 395319616913 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_139 : checkP3_body 1502173 397971947520 401090706211 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_149 : checkP3_body 1610243 426398515200 429946152701 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_151 : checkP3_body 1631857 432083828736 435717241999 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_157 : checkP3_body 1696699 449139769344 453030509893 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_163 : checkP3_body 1761541 466195709952 470343777787 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_167 : checkP3_body 1804769 477566337024 481885956383 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_173 : checkP3_body 1869611 494622277632 499199224277 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_179 : checkP3_body 1934453 511678218240 516512492171 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_181 : checkP3_body 1956067 517363531776 522283581469 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_191 : checkP3_body 2064137 545790099456 551139027959 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_193 : checkP3_body 2085751 551475412992 556910117257 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_197 : checkP3_body 2128979 562846040064 568452295853 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_199 : checkP3_body 2150593 568531353600 574223385151 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_211 : checkP3_body 2280277 602643234816 608849920939 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_223 : checkP3_body 2409961 636755116032 643476456727 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_227 : checkP3_body 2453189 648125743104 655018635323 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_229 : checkP3_body 2474803 653811056640 660789724621 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_233 : checkP3_body 2518031 665181683712 672331903217 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_239 : checkP3_body 2582873 682237624320 689645171111 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_241 : checkP3_body 2604487 687922937856 695416260409 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_251 : checkP3_body 2712557 716349505536 724271706899 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_257 : checkP3_body 2777399 733405446144 741584974793 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_107_263 : checkP3_body 2842241 750461386752 758898242687 (primesAll.filter (fun y => Nat.blt 263 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_113 : checkP3_body 1244017 330064035840 332161247119 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_127 : checkP3_body 1398143 370598215680 373313968001 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_131 : checkP3_body 1442179 382179409920 385071888253 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_137 : checkP3_body 1508233 399551201280 402708768631 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_139 : checkP3_body 1530251 405341798400 408587728757 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_149 : checkP3_body 1640341 434294784000 437982529387 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_151 : checkP3_body 1662359 440085381120 443861489513 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_157 : checkP3_body 1728413 457457172480 461498369891 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_163 : checkP3_body 1794467 474828963840 479135250269 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_167 : checkP3_body 1838503 486410158080 490893170521 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_173 : checkP3_body 1904557 503781949440 508530050899 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_179 : checkP3_body 1970611 521153740800 526166931277 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_181 : checkP3_body 1992629 526944337920 532045891403 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_191 : checkP3_body 2102719 555897323520 561440692033 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_193 : checkP3_body 2124737 561687920640 567319652159 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_197 : checkP3_body 2168773 573269114880 579077572411 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_199 : checkP3_body 2190791 579059712000 584956532537 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_211 : checkP3_body 2322899 613803294720 620230293293 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_223 : checkP3_body 2455007 648546877440 655504054049 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_227 : checkP3_body 2499043 660128071680 667261974301 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_229 : checkP3_body 2521061 665918668800 673140934427 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_233 : checkP3_body 2565097 677499863040 684898854679 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_239 : checkP3_body 2631151 694871654400 702535735057 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_241 : checkP3_body 2653169 700662251520 708414695183 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_251 : checkP3_body 2763259 729615237120 737809495813 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_109_257 : checkP3_body 2829313 746987028480 755446376191 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_127 : checkP3_body 1449451 384074514432 387013563157 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_131 : checkP3_body 1495103 396076843008 399202966721 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_137 : checkP3_body 1563581 414080335872 417487072067 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_139 : checkP3_body 1586407 420081500160 423581773849 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_149 : checkP3_body 1700537 450087321600 454055282759 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_151 : checkP3_body 1723363 456088485888 460149984541 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_157 : checkP3_body 1791841 474091978752 478434089887 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_163 : checkP3_body 1860319 492095471616 496718195233 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_167 : checkP3_body 1905971 504097800192 508907598797 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_173 : checkP3_body 1974449 522101293056 527191704143 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_179 : checkP3_body 2042927 540104785920 545475809489 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_181 : checkP3_body 2065753 546105950208 551570511271 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_191 : checkP3_body 2179883 576111771648 582044020181 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_193 : checkP3_body 2202709 582112935936 588138721963 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_197 : checkP3_body 2248361 594115264512 600328125527 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_199 : checkP3_body 2271187 600116428800 606422827309 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_211 : checkP3_body 2408143 636123414528 642991038001 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_223 : checkP3_body 2545099 672130400256 679559248693 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_227 : checkP3_body 2590751 684132728832 691748652257 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_229 : checkP3_body 2613577 690133893120 697843354039 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_233 : checkP3_body 2659229 702136221696 710032757603 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_239 : checkP3_body 2727707 720139714560 728316862949 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_241 : checkP3_body 2750533 726140878848 734411564731 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_113_251 : checkP3_body 2864663 756146700288 764885073641 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_131 : checkP3_body 1680337 444717858816 448661741359 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_137 : checkP3_body 1757299 464932306944 469211134093 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_139 : checkP3_body 1782953 471670456320 476060931671 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_149 : checkP3_body 1911223 505361203200 510309919561 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_151 : checkP3_body 1936877 512099352576 517159717139 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_157 : checkP3_body 2013839 532313800704 537709109873 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_163 : checkP3_body 2090801 552528248832 558258502607 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_167 : checkP3_body 2142109 566004547584 571958097763 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_173 : checkP3_body 2219071 586218995712 592507490497 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_179 : checkP3_body 2296033 606433443840 613056883231 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_181 : checkP3_body 2321687 613171593216 619906680809 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_191 : checkP3_body 2449957 646862340096 654155668699 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_193 : checkP3_body 2475611 653600489472 661005466277 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_197 : checkP3_body 2526919 667076788224 674705061433 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_199 : checkP3_body 2552573 673814937600 681554859011 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_211 : checkP3_body 2706497 714243833856 722653644479 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_223 : checkP3_body 2860421 754672730112 763752429947 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_227 : checkP3_body 2911729 768149028864 777452025103 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_229 : checkP3_body 2937383 774887178240 784301822681 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_233 : checkP3_body 2988691 788363476992 798001417837 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_127_239 : checkP3_body 3065653 808577925120 818550810571 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_137 : checkP3_body 1812647 479461441536 483989437529 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_139 : checkP3_body 1839109 486410158080 491054976763 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_149 : checkP3_body 1971419 521153740800 526382672933 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_151 : checkP3_body 1997881 528102457344 533448212167 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_157 : checkP3_body 2077267 548948606976 554644829869 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_163 : checkP3_body 2156653 569794756608 575841447571 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_167 : checkP3_body 2209577 583692189696 589972526039 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_173 : checkP3_body 2288963 604538339328 611169143741 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_179 : checkP3_body 2368349 625384488960 632365761443 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_181 : checkP3_body 2394811 632333205504 639431300677 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_191 : checkP3_body 2527121 667076788224 674758996847 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_193 : checkP3_body 2553583 674025504768 681824536081 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_197 : checkP3_body 2606507 687922937856 695955614549 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_199 : checkP3_body 2632969 694871654400 703021153783 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_211 : checkP3_body 2791741 736563953664 745414389187 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_223 : checkP3_body 2950513 778256252928 787807624591 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_227 : checkP3_body 3003437 792153686016 801938703059 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_229 : checkP3_body 3029899 799102402560 809004242293 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_131_233 : checkP3_body 3082823 812999835648 823135320761 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_139 : checkP3_body 1923343 508519710720 513546044401 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_149 : checkP3_body 2061713 544842547200 550491802991 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_151 : checkP3_body 2089387 552107114496 557880954709 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_157 : checkP3_body 2172409 573900816384 580048409863 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_163 : checkP3_body 2255431 595694518272 602215865017 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_167 : checkP3_body 2310779 610223652864 616994168453 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_173 : checkP3_body 2393801 632017354752 639161623607 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_179 : checkP3_body 2476823 653811056640 661329078761 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_181 : checkP3_body 2504497 661075623936 668718230479 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_191 : checkP3_body 2642867 697398460416 705663989069 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_193 : checkP3_body 2670541 704663027712 713053140787 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_197 : checkP3_body 2725889 719192162304 727831444223 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_199 : checkP3_body 2753563 726456729600 735220595941 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_211 : checkP3_body 2919607 770044133376 779555506249 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_223 : checkP3_body 3085651 813631537152 823890416557 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_227 : checkP3_body 3140999 828160671744 838668719993 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_137_229 : checkP3_body 3168673 835425239040 846057871711 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_149 : checkP3_body 2091811 552738816000 558528179677 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_151 : checkP3_body 2119889 560108666880 566025202223 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_157 : checkP3_body 2204123 582218219520 588516269861 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_163 : checkP3_body 2288357 604327772160 611007337499 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_167 : checkP3_body 2344513 619067473920 626001382591 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_173 : checkP3_body 2428747 641177026560 648492450229 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_179 : checkP3_body 2512981 663286579200 670983517867 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_181 : checkP3_body 2541059 670656430080 678480540413 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_191 : checkP3_body 2681449 707505684480 715965653143 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_193 : checkP3_body 2709527 714875535360 723462675689 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_197 : checkP3_body 2765683 729615237120 738456720781 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_199 : checkP3_body 2793761 736985088000 745953743327 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_211 : checkP3_body 2962229 781204193280 790935878603 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_223 : checkP3_body 3130697 825423298560 835918013879 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_227 : checkP3_body 3186853 840163000320 850912058971 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_101_139_229 : checkP3_body 3214931 847532851200 858409081517 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_149 : checkP2_body 15049 3948134400 4018188343 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_151 : checkP2_body 15251 4000776192 4072123757 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_157 : checkP2_body 15857 4158701568 4233929999 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_163 : checkP2_body 16463 4316626944 4395736241 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_167 : checkP2_body 16867 4421910528 4503607069 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_173 : checkP2_body 17473 4579835904 4665413311 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_179 : checkP2_body 18079 4737761280 4827219553 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_181 : checkP2_body 18281 4790403072 4881154967 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_191 : checkP2_body 19291 5053612032 5150832037 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_193 : checkP2_body 19493 5106253824 5204767451 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_197 : checkP2_body 19897 5211537408 5312638279 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_101_199 : checkP2_body 20099 5264179200 5366573693 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_109 : checkP3_body 1201289 318823464960 320752572023 (primesAll.filter (fun y => Nat.blt 109 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_113 : checkP3_body 1245373 330417045504 332523308611 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_127 : checkP3_body 1399667 370994577408 373720886669 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_131 : checkP3_body 1443751 382588157952 385491623257 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_137 : checkP3_body 1509877 399978528768 403147728139 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_139 : checkP3_body 1531919 405775319040 409033096433 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_149 : checkP3_body 1642129 434759270400 438459937903 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_151 : checkP3_body 1664171 440556060672 444345306197 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_157 : checkP3_body 1730297 457946431488 462001411079 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_163 : checkP3_body 1796423 475336802304 479657515961 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_167 : checkP3_body 1840507 486930382848 491428252549 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_173 : checkP3_body 1906633 504320753664 509084357431 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_179 : checkP3_body 1972759 521711124480 526740462313 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_181 : checkP3_body 1994801 527507914752 532625830607 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_191 : checkP3_body 2105011 556491866112 562052672077 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_193 : checkP3_body 2127053 562288656384 567938040371 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_197 : checkP3_body 2171137 573882236928 579708776959 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_199 : checkP3_body 2193179 579679027200 585594145253 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_211 : checkP3_body 2325431 614459768832 620906355017 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_223 : checkP3_body 2457683 649240510464 656218564781 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_227 : checkP3_body 2501767 660834091008 667989301369 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_229 : checkP3_body 2523809 666630881280 673874669663 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_233 : checkP3_body 2567893 678224461824 685645406251 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_239 : checkP3_body 2634019 695614832640 703301511133 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_241 : checkP3_body 2656061 701411622912 709186879427 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_251 : checkP3_body 2766271 730395574272 738613720897 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_107_257 : checkP3_body 2832397 747785945088 756269825779 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_113 : checkP3_body 1268651 336535879680 338738697557 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_127 : checkP3_body 1425829 377864847360 380706323803 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_131 : checkP3_body 1470737 389673123840 392697074159 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_137 : checkP3_body 1538099 407385538560 410683199693 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_139 : checkP3_body 1560553 413289676800 416678574871 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_149 : checkP3_body 1672823 442810368000 446655450761 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_151 : checkP3_body 1695277 448714506240 452650825939 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_157 : checkP3_body 1762639 466426920960 470636951473 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_163 : checkP3_body 1830001 484139335680 488623077007 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_167 : checkP3_body 1874909 495947612160 500613827363 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_173 : checkP3_body 1942271 513660026880 518599952897 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_179 : checkP3_body 2009633 531372441600 536586078431 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_181 : checkP3_body 2032087 537276579840 542581453609 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_191 : checkP3_body 2144357 566797271040 572558329499 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_193 : checkP3_body 2166811 572701409280 578553704677 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_197 : checkP3_body 2211719 584509685760 590544455033 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_199 : checkP3_body 2234173 590413824000 596539830211 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_211 : checkP3_body 2368897 625838653440 632512081279 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_223 : checkP3_body 2503621 661263482880 668484332347 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_227 : checkP3_body 2548529 673071759360 680475082703 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_229 : checkP3_body 2570983 678975897600 686470457881 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_233 : checkP3_body 2615891 690784174080 698461208237 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_239 : checkP3_body 2683253 708496588800 716447333771 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_241 : checkP3_body 2705707 714400727040 722442708949 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_251 : checkP3_body 2817977 743921418240 752419584839 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_109_257 : checkP3_body 2885339 761633832960 770405710373 (primesAll.filter (fun y => Nat.blt 257 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_127 : checkP3_body 1478153 391605387264 394677198071 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_131 : checkP3_body 1524709 403843055616 407107975963 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_137 : checkP3_body 1594543 422199558144 425754142801 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_139 : checkP3_body 1617821 428318392320 431969531747 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_149 : checkP3_body 1734211 458912563200 463046476477 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_151 : checkP3_body 1757489 465031397376 469261865423 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_157 : checkP3_body 1827323 483387899904 487908032261 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_163 : checkP3_body 1897157 501744402432 506554199099 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_167 : checkP3_body 1943713 513982070784 518984976991 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_173 : checkP3_body 2013547 532338573312 537631143829 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_179 : checkP3_body 2083381 550695075840 556277310667 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_181 : checkP3_body 2106659 556813910016 562492699613 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_191 : checkP3_body 2223049 587408080896 593569644343 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_193 : checkP3_body 2246327 593526915072 599785033289 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_197 : checkP3_body 2292883 605764583424 612215811181 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_199 : checkP3_body 2316161 611883417600 618431200127 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_211 : checkP3_body 2455829 648596422656 655723533803 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_223 : checkP3_body 2595497 685309427712 693015867479 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_227 : checkP3_body 2642053 697547096064 705446645371 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_229 : checkP3_body 2665331 703665930240 711662034317 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_233 : checkP3_body 2711887 715903598592 724092812209 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_239 : checkP3_body 2781721 734260101120 742738979047 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_241 : checkP3_body 2804999 740378935296 748954367993 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_113_251 : checkP3_body 2921389 770973106176 780031312723 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_131 : checkP3_body 1713611 453437816832 457546132277 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_137 : checkP3_body 1792097 474048626688 478502443679 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_139 : checkP3_body 1818259 480918896640 485487880813 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_149 : checkP3_body 1949069 515270246400 520415066483 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_151 : checkP3_body 1975231 522140516352 527400503617 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_157 : checkP3_body 2053717 542751326208 548356815019 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_163 : checkP3_body 2132203 563362136064 569313126421 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_167 : checkP3_body 2184527 577102675968 583284000689 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_173 : checkP3_body 2263013 597713485824 604240312091 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_179 : checkP3_body 2341499 618324295680 625196623493 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_181 : checkP3_body 2367661 625194565632 632182060627 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_191 : checkP3_body 2498471 659545915392 667109246297 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_193 : checkP3_body 2524633 666416185344 674094683431 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_197 : checkP3_body 2576957 680156725248 688065557699 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_199 : checkP3_body 2603119 687026995200 695050994833 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_211 : checkP3_body 2760091 728248614912 736963617637 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_223 : checkP3_body 2917063 769470234624 778876240441 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_227 : checkP3_body 2969387 783210774528 792847114709 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_229 : checkP3_body 2995549 790081044480 799832551843 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_127_233 : checkP3_body 3047873 803821584384 813803426111 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_137 : checkP3_body 1848541 488862646272 493573386787 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_139 : checkP3_body 1875527 495947612160 500778837689 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_149 : checkP3_body 2010457 531372441600 536806092199 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_151 : checkP3_body 2037443 538457407488 544011543101 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_157 : checkP3_body 2118401 559712305152 565627895807 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_163 : checkP3_body 2199359 580967202816 587244248513 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_167 : checkP3_body 2253331 595137134592 601655150317 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_173 : checkP3_body 2334289 616392032256 623271503023 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_179 : checkP3_body 2415247 637646929920 644887855729 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_181 : checkP3_body 2442233 644731895808 652093306631 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_191 : checkP3_body 2577163 680156725248 688120561141 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_193 : checkP3_body 2604149 687241691136 695326012043 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_197 : checkP3_body 2658121 701411622912 709736913847 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_199 : checkP3_body 2685107 708496588800 716942364749 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_211 : checkP3_body 2847023 751006384128 760175070161 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_223 : checkP3_body 3008939 793516179456 803407775573 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_227 : checkP3_body 3062911 807686111232 817818677377 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_229 : checkP3_body 3089897 814771077120 825024128279 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_131_233 : checkP3_body 3143869 828941008896 839435030083 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_139 : checkP3_body 1961429 518490685440 523715273003 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_149 : checkP3_body 2102539 555525734400 561392630773 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_151 : checkP3_body 2130761 562932744192 568928102327 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_157 : checkP3_body 2215427 585153773568 591534516989 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_163 : checkP3_body 2300093 607374802944 614140931651 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_167 : checkP3_body 2356537 622188822528 629211874759 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_173 : checkP3_body 2441203 644409851904 651818289421 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_179 : checkP3_body 2525869 666630881280 674424704083 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_181 : checkP3_body 2554091 674037891072 681960175637 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_191 : checkP3_body 2695201 711072940032 719637533407 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_193 : checkP3_body 2723423 718479949824 727173004961 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_197 : checkP3_body 2779867 733293969408 742243948069 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_199 : checkP3_body 2808089 740700979200 749779419623 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_211 : checkP3_body 2977421 785143037952 794992248947 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_223 : checkP3_body 3146753 829585096704 840205078271 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_227 : checkP3_body 3203197 844399116288 855276021379 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_137_229 : checkP3_body 3231419 851806126080 862811492933 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_149 : checkP3_body 2133233 563576832000 569588143631 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_151 : checkP3_body 2161867 571091189760 577233622069 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_157 : checkP3_body 2247769 593634263040 600170057383 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_163 : checkP3_body 2333671 616177336320 623106492697 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_167 : checkP3_body 2390939 631206051840 638397449573 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_173 : checkP3_body 2476841 653749125120 661333884887 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_179 : checkP3_body 2562743 676292198400 684270320201 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_181 : checkP3_body 2591377 683806556160 691915798639 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_191 : checkP3_body 2734547 721378344960 730143190829 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_193 : checkP3_body 2763181 728892702720 737788669267 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_197 : checkP3_body 2820449 743921418240 753079626143 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_199 : checkP3_body 2849083 751435776000 760725104581 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_211 : checkP3_body 3020887 796521922560 806597975209 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_223 : checkP3_body 3192691 841608069120 852470845837 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_103_139_227 : checkP3_body 3249959 856636784640 867761802713 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_149 : checkP2_body 15347 4025548800 4097756429 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_151 : checkP2_body 15553 4079222784 4152759871 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_157 : checkP2_body 16171 4240244736 4317770197 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_163 : checkP2_body 16789 4401266688 4482780523 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_167 : checkP2_body 17201 4508614656 4592787407 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_173 : checkP2_body 17819 4669636608 4757797733 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_179 : checkP2_body 18437 4830658560 4922808059 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_181 : checkP2_body 18643 4884332544 4977811501 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_191 : checkP2_body 19673 5152702464 5252828711 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_193 : checkP2_body 19879 5206376448 5307832153 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_197 : checkP2_body 20291 5313724416 5417839037 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_103_199 : checkP2_body 20497 5367398400 5472842479 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_113 : checkP3_body 1317919 349479567360 351893598433 (primesAll.filter (fun y => Nat.blt 113 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_127 : checkP3_body 1481201 392398110720 395491035407 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_131 : checkP3_body 1527853 404660551680 407947445971 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_137 : checkP3_body 1597831 423054213120 426632061817 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_139 : checkP3_body 1621157 429185433600 432860267099 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_149 : checkP3_body 1737787 459841536000 464001293509 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_151 : checkP3_body 1761113 465972756480 470229498791 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_157 : checkP3_body 1831091 484366417920 488914114637 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_163 : checkP3_body 1901069 502760079360 507598730483 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_167 : checkP3_body 1947721 515022520320 520055141047 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_173 : checkP3_body 2017699 533416181760 538739756893 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_179 : checkP3_body 2087677 551809843200 557424372739 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_181 : checkP3_body 2111003 557941063680 563652578021 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_191 : checkP3_body 2227633 588597166080 594793604431 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_193 : checkP3_body 2250959 594728386560 601021809713 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_197 : checkP3_body 2297611 606990827520 613478220277 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_199 : checkP3_body 2320937 613122048000 619706425559 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_211 : checkP3_body 2460893 649909370880 657075657251 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_223 : checkP3_body 2600849 686696693760 694444888943 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_227 : checkP3_body 2647501 698959134720 706901299507 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_229 : checkP3_body 2670827 705090355200 713129504789 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_233 : checkP3_body 2717479 717352796160 725585915353 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_239 : checkP3_body 2787457 735746457600 744270531199 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_241 : checkP3_body 2810783 741877678080 750498736481 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_109_251 : checkP3_body 2927413 772533780480 781639762891 (primesAll.filter (fun y => Nat.blt 251 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_127 : checkP3_body 1535557 406667132928 410004467899 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_131 : checkP3_body 1583921 419375480832 422917994447 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_137 : checkP3_body 1656467 438438002688 442288284269 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_139 : checkP3_body 1680649 444792176640 448745047543 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_149 : checkP3_body 1801559 476563046400 481028863913 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_151 : checkP3_body 1825741 482917220352 487485627187 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_157 : checkP3_body 1898287 501979742208 506855917009 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_163 : checkP3_body 1970833 521042264064 526226206831 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_167 : checkP3_body 2019197 533750611968 539139733379 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_173 : checkP3_body 2091743 552813133824 558510023201 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_179 : checkP3_body 2164289 571875655680 577880313023 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_181 : checkP3_body 2188471 578229829632 584337076297 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_191 : checkP3_body 2309381 610000699392 616620892667 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_193 : checkP3_body 2333563 616354873344 623077655941 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_197 : checkP3_body 2381927 629063221248 635991182489 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_199 : checkP3_body 2406109 635417395200 642447945763 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_211 : checkP3_body 2551201 673542438912 681188525407 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_223 : checkP3_body 2696293 711667482624 719929105051 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_227 : checkP3_body 2744657 724375830528 732842631599 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_229 : checkP3_body 2768839 730730004480 739299394873 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_233 : checkP3_body 2817203 743438352384 752212921421 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_239 : checkP3_body 2889749 762500874240 771583211243 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_113_241 : checkP3_body 2913931 768855048192 778039974517 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_131 : checkP3_body 1780159 470877732864 475314914113 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_137 : checkP3_body 1861693 492281266176 497085062851 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_139 : checkP3_body 1888871 499415777280 504341779097 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_149 : checkP3_body 2024761 535088332800 540625360327 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_151 : checkP3_body 2051939 542222843904 547882076573 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_157 : checkP3_body 2133473 563626377216 569652225311 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_163 : checkP3_body 2215007 585029910528 591422374049 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_167 : checkP3_body 2269363 599298932736 605935806541 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_173 : checkP3_body 2350897 620702466048 627705955279 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_179 : checkP3_body 2432431 642105999360 649476104017 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_181 : checkP3_body 2459609 649240510464 656732820263 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_191 : checkP3_body 2595499 684913065984 693016401493 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_193 : checkP3_body 2622677 692047577088 700273117739 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_197 : checkP3_body 2677033 706316599296 714786550231 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_199 : checkP3_body 2704211 713451110400 722043266477 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_211 : checkP3_body 2867279 756258177024 765583563953 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_223 : checkP3_body 3030347 799065243648 809123861429 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_227 : checkP3_body 3084703 813334265856 823637293921 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_127_229 : checkP3_body 3111881 820468776960 830894010167 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_137 : checkP3_body 1920329 507665055744 512741285303 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_139 : checkP3_body 1948363 515022520320 520226559541 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_149 : checkP3_body 2088533 551809843200 557652930731 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_151 : checkP3_body 2116567 559167307776 565138204969 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_157 : checkP3_body 2200669 581239701504 587594027683 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_163 : checkP3_body 2284771 603312095232 610049850397 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_167 : checkP3_body 2340839 618027024384 625020398873 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_173 : checkP3_body 2424941 640099418112 647476221587 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_179 : checkP3_body 2509043 662171811840 669932044301 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_181 : checkP3_body 2537077 669529276416 677417318539 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_191 : checkP3_body 2677247 706316599296 714843689729 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_193 : checkP3_body 2705281 713674063872 722328963967 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_197 : checkP3_body 2761349 728388993024 737299512443 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_199 : checkP3_body 2789383 735746457600 744784786681 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_211 : checkP3_body 2957587 779891245056 789696432109 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_223 : checkP3_body 3125791 824036032512 834608077537 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_131_227 : checkP3_body 3181859 838750961664 849578626013 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_139 : checkP3_body 2037601 538432634880 544053730207 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_149 : checkP3_body 2184191 576892108800 583194286337 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_151 : checkP3_body 2213509 584584003584 591022397563 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_157 : checkP3_body 2301463 607659687936 614506731241 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_163 : checkP3_body 2389417 630735372288 637991064919 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_167 : checkP3_body 2448053 646119161856 653647287371 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_173 : checkP3_body 2536007 669194846208 677131621049 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_179 : checkP3_body 2623961 692270530560 700615954727 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_181 : checkP3_body 2653279 699962425344 708444065953 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_191 : checkP3_body 2799869 738421899264 747584622083 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_193 : checkP3_body 2829187 746113794048 755412733309 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_197 : checkP3_body 2887823 761497583616 771068955761 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_199 : checkP3_body 2917141 769189478400 778897066987 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_211 : checkP3_body 3093049 815340847104 825865734343 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_107_137_223 : checkP3_body 3268957 861492215808 872834401699 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_139 : checkP2_body 14873 3901685760 3971195111 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_149 : checkP2_body 15943 4180377600 4256892601 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_151 : checkP2_body 16157 4236115968 4314032099 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_157 : checkP2_body 16799 4403331072 4485450593 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_163 : checkP2_body 17441 4570546176 4656869087 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_167 : checkP2_body 17869 4682022912 4771148083 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_173 : checkP2_body 18511 4849238016 4942566577 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_179 : checkP2_body 19153 5016453120 5113985071 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_181 : checkP2_body 19367 5072191488 5171124569 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_191 : checkP2_body 20437 5350883328 5456822059 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_107_193 : checkP2_body 20651 5406621696 5513961557 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_127 : checkP3_body 1564259 414198005760 417668102813 (primesAll.filter (fun y => Nat.blt 127 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_131 : checkP3_body 1613527 427141693440 430823003689 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_137 : checkP3_body 1687429 446557224960 450555355003 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_139 : checkP3_body 1712063 453029068800 457132805441 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_149 : checkP3_body 1835233 485388288000 490020057631 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_151 : checkP3_body 1859867 491860131840 496597508069 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_157 : checkP3_body 1933769 511275663360 516329859383 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_163 : checkP3_body 2007671 530691194880 536062210697 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_167 : checkP3_body 2056939 543634882560 549217111573 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_173 : checkP3_body 2130841 563050414080 568949462887 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_179 : checkP3_body 2204743 582465945600 588681814201 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_181 : checkP3_body 2229377 588937789440 595259264639 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_191 : checkP3_body 2352547 621297008640 628146516829 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_193 : checkP3_body 2377181 627768852480 634723967267 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_197 : checkP3_body 2426449 640712540160 647878868143 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_199 : checkP3_body 2451083 647184384000 654456318581 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_211 : checkP3_body 2598887 686015447040 693921021209 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_223 : checkP3_body 2746691 724846510080 733385723837 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_227 : checkP3_body 2795959 737790197760 746540624713 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_229 : checkP3_body 2820593 744262041600 753118075151 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_233 : checkP3_body 2869861 757205729280 766272976027 (primesAll.filter (fun y => Nat.blt 233 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_239 : checkP3_body 2943763 776621260800 786005327341 (primesAll.filter (fun y => Nat.blt 239 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_113_241 : checkP3_body 2968397 783093104640 792582777779 (primesAll.filter (fun y => Nat.blt 241 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_131 : checkP3_body 1813433 479597690880 484199305031 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_137 : checkP3_body 1896491 501397585920 506376372437 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_139 : checkP3_body 1924177 508664217600 513768728239 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_149 : checkP3_body 2062607 544997376000 550730507249 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_151 : checkP3_body 2090293 552264007680 558122863051 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_157 : checkP3_body 2173351 574063902720 580299930457 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_163 : checkP3_body 2256409 595863797760 602476997863 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_167 : checkP3_body 2311781 610397061120 617261709467 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_173 : checkP3_body 2394839 632196956160 639438776873 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_179 : checkP3_body 2477897 653996851200 661615844279 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_181 : checkP3_body 2505583 661263482880 669008200081 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_191 : checkP3_body 2644013 697596641280 705969979091 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_193 : checkP3_body 2671699 704863272960 713362334893 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_197 : checkP3_body 2727071 719396536320 728147046497 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_199 : checkP3_body 2754757 726663168000 735539402299 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_211 : checkP3_body 2920873 770262958080 779893537111 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_223 : checkP3_body 3086989 813862748160 824247671923 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_227 : checkP3_body 3142361 828396011520 839032383527 (primesAll.filter (fun y => Nat.blt 227 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_127_229 : checkP3_body 3170047 835662643200 846424739329 (primesAll.filter (fun y => Nat.blt 229 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_137 : checkP3_body 1956223 517066260480 522325234561 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_139 : checkP3_body 1984781 524559974400 529950420467 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_149 : checkP3_body 2127571 562028544000 568076349997 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_151 : checkP3_body 2156129 569522257920 575701535903 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_157 : checkP3_body 2241803 592003399680 598577093621 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_163 : checkP3_body 2327477 614484541440 621452651339 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_167 : checkP3_body 2384593 629471969280 636703023151 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_173 : checkP3_body 2470267 651953111040 659578580869 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_179 : checkP3_body 2555941 674434252800 682454138587 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_181 : checkP3_body 2584499 681927966720 690079324493 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_191 : checkP3_body 2727289 719396536320 728205254023 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_193 : checkP3_body 2755847 726890250240 735830439929 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_197 : checkP3_body 2812963 741877678080 751080811741 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_199 : checkP3_body 2841521 749371392000 758705997647 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_211 : checkP3_body 3012869 794333675520 804457113083 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_131_223 : checkP3_body 3184217 839295959040 850208228519 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_139 : checkP3_body 2075687 548403609600 554222958809 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_149 : checkP3_body 2225017 587575296000 594095114119 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_151 : checkP3_body 2254883 595409633280 602069545181 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_157 : checkP3_body 2344481 618912645120 625992838367 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_163 : checkP3_body 2434079 642415656960 649916131553 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_167 : checkP3_body 2493811 658084331520 665864993677 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_173 : checkP3_body 2583409 681587343360 689788286863 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_179 : checkP3_body 2673007 705090355200 713711580049 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_181 : checkP3_body 2702873 712924692480 721686011111 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_191 : checkP3_body 2852203 752096378880 761558166421 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_193 : checkP3_body 2882069 759930716160 769532597483 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_197 : checkP3_body 2941801 775599390720 785481459607 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_199 : checkP3_body 2971667 783433728000 793455890669 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_109_137_211 : checkP3_body 3150863 830439751680 841302477041 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_139 : checkP2_body 15151 3973939200 4045423057 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_149 : checkP2_body 16241 4257792000 4336460687 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_151 : checkP2_body 16459 4314562560 4394668213 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_157 : checkP2_body 17113 4484874240 4569290791 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_163 : checkP2_body 17767 4655185920 4743913369 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_167 : checkP2_body 18203 4768727040 4860328421 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_173 : checkP2_body 18857 4939038720 5034950999 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_179 : checkP2_body 19511 5109350400 5209573577 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_181 : checkP2_body 19729 5166120960 5267781103 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_191 : checkP2_body 20819 5449973760 5558818733 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_109_193 : checkP2_body 21037 5506744320 5617026259 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_131 : checkP3_body 1879981 497037606912 501968086867 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_137 : checkP3_body 1966087 519630225408 524958991609 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_139 : checkP3_body 1994789 527161098240 532622626523 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_149 : checkP3_body 2138299 564815462400 570940801093 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_151 : checkP3_body 2167001 572346335232 578604436007 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_157 : checkP3_body 2253107 594938953728 601595340749 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_163 : checkP3_body 2339213 617531572224 624586245491 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_167 : checkP3_body 2396617 632593317888 639913515319 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_173 : checkP3_body 2482723 655185936384 662904420061 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_179 : checkP3_body 2568829 677778554880 685895324803 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_181 : checkP3_body 2597531 685309427712 693558959717 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_191 : checkP3_body 2741041 722963791872 731877134287 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_193 : checkP3_body 2769743 730494664704 739540769201 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_197 : checkP3_body 2827147 745556410368 754868039029 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_199 : checkP3_body 2855849 753087283200 762531673943 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_211 : checkP3_body 3028061 798272520192 808513483427 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_127_223 : checkP3_body 3200273 843457757184 854495292911 (primesAll.filter (fun y => Nat.blt 223 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_137 : checkP3_body 2028011 535868669952 541493133077 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_139 : checkP3_body 2057617 543634882560 549398142319 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_149 : checkP3_body 2205647 582465945600 588923188529 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_151 : checkP3_body 2235253 590232158208 596828197771 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_157 : checkP3_body 2324071 613530796032 620543225497 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_163 : checkP3_body 2412889 636829433856 644258253223 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_167 : checkP3_body 2472101 652361859072 660068271707 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_173 : checkP3_body 2560919 675660496896 683783299433 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_179 : checkP3_body 2649737 698959134720 707498327159 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_181 : checkP3_body 2679343 706725347328 715403336401 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_191 : checkP3_body 2827373 745556410368 754928382611 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_193 : checkP3_body 2856979 753322622976 762833391853 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_197 : checkP3_body 2916191 768855048192 778643410337 (primesAll.filter (fun y => Nat.blt 197 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_199 : checkP3_body 2945797 776621260800 786548419579 (primesAll.filter (fun y => Nat.blt 199 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck3_113_131_211 : checkP3_body 3123433 823218536448 833978475031 (primesAll.filter (fun y => Nat.blt 211 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_137 : checkP2_body 15481 4059611136 4133535367 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_139 : checkP2_body 15707 4118446080 4193878949 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_149 : checkP2_body 16837 4412620800 4495596859 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_151 : checkP2_body 17063 4471455744 4555940441 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_157 : checkP2_body 17741 4647960576 4736971187 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_163 : checkP2_body 18419 4824465408 4918001933 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_167 : checkP2_body 18871 4942135296 5038689097 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_173 : checkP2_body 19549 5118640128 5219719843 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_179 : checkP2_body 20227 5295144960 5400750589 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_181 : checkP2_body 20453 5353979904 5461094171 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_191 : checkP2_body 21583 5648154624 5762812081 (primesAll.filter (fun y => Nat.blt 191 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_113_193 : checkP2_body 21809 5706989568 5823155663 (primesAll.filter (fun y => Nat.blt 193 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_131 : checkP2_body 16637 4359979008 4442195459 (primesAll.filter (fun y => Nat.blt 131 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_137 : checkP2_body 17399 4558159872 4645654793 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_139 : checkP2_body 17653 4624220160 4713474571 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_149 : checkP2_body 18923 4954521600 5052573461 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_151 : checkP2_body 19177 5020581888 5120393239 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_157 : checkP2_body 19939 5218762752 5323852573 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_163 : checkP2_body 20701 5416943616 5527311907 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_167 : checkP2_body 21209 5549064192 5662951463 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_173 : checkP2_body 21971 5747245056 5866410797 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_179 : checkP2_body 22733 5945425920 6069870131 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_127_181 : checkP2_body 22987 6011486208 6137689909 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_137 : checkP2_body 17947 4700602368 4791974629 (primesAll.filter (fun y => Nat.blt 137 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_139 : checkP2_body 18209 4768727040 4861930463 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_149 : checkP2_body 19519 5109350400 5211709633 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_151 : checkP2_body 19781 5177475072 5281665467 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_157 : checkP2_body 20567 5381849088 5491532969 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_163 : checkP2_body 21353 5586223104 5701400471 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_167 : checkP2_body 21877 5722472448 5841312139 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_173 : checkP2_body 22663 5926846464 6051179641 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_179 : checkP2_body 23449 6131220480 6261047143 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_131_181 : checkP2_body 23711 6199345152 6331002977 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_139 : checkP2_body 19043 4985487360 5084614301 (primesAll.filter (fun y => Nat.blt 139 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_149 : checkP2_body 20413 5341593600 5450413891 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_151 : checkP2_body 20687 5412814848 5523573809 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_157 : checkP2_body 21509 5626478592 5743053563 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_163 : checkP2_body 22331 5840142336 5962533317 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_167 : checkP2_body 22879 5982584832 6108853153 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_173 : checkP2_body 23701 6196248576 6328332907 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_179 : checkP2_body 24523 6409912320 6547812661 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_137_181 : checkP2_body 24797 6481133568 6620972579 (primesAll.filter (fun y => Nat.blt 181 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_149 : checkP2_body 20711 5419008000 5529981977 (primesAll.filter (fun y => Nat.blt 149 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_151 : checkP2_body 20989 5491261440 5604209923 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_157 : checkP2_body 21823 5708021760 5826893761 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_163 : checkP2_body 22657 5924782080 6049577599 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_167 : checkP2_body 23213 6069288960 6198033491 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_173 : checkP2_body 24047 6286049280 6420717329 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_139_179 : checkP2_body 24881 6502809600 6643401167 (primesAll.filter (fun y => Nat.blt 179 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_149_151 : checkP2_body 22499 5883494400 6007390493 (primesAll.filter (fun y => Nat.blt 151 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_149_157 : checkP2_body 23393 6115737600 6246094751 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_149_163 : checkP2_body 24287 6347980800 6484799009 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_149_167 : checkP2_body 24883 6502809600 6643935181 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_149_173 : checkP2_body 25777 6735052800 6882639439 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_151_157 : checkP2_body 23707 6197280768 6329934949 (primesAll.filter (fun y => Nat.blt 157 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_151_163 : checkP2_body 24613 6432620544 6571843291 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_151_167 : checkP2_body 25217 6589513728 6733115519 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_151_173 : checkP2_body 26123 6824853504 6975023861 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_157_163 : checkP2_body 25591 6686539776 6832976137 (primesAll.filter (fun y => Nat.blt 163 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_157_167 : checkP2_body 26219 6849626112 7000656533 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_157_173 : checkP2_body 27161 7094255616 7252177127 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_163_167 : checkP2_body 27221 7109738496 7268197547 (primesAll.filter (fun y => Nat.blt 167 y)) = true := by rfl
set_option maxRecDepth 2000 in private lemma ck_163_173 : checkP2_body 28199 7363657728 7529330393 (primesAll.filter (fun y => Nat.blt 173 y)) = true := by rfl

private lemma p1_le_max {p1 p2 p3 p4 p5 p6 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5) (h56 : p5 + 2 ≤ p6)
    (hdio : 258048 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) :
    p1 ≤ 163 := by
  by_contra hgt
  have hb1 : 167 ≤ p1 := by
    have hnot : ∀ x, 164 ≤ x → x ≤ 166 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1
  have hb2 : 173 ≤ p2 := by
    have hnot : ∀ x, 168 ≤ x → x ≤ 172 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2
  have hb3 : 179 ≤ p3 := by
    have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p3 (by omega) (by omega) hp3
  have hb4 : 181 ≤ p4 := by
    have : p4 ≠ 180 := fun h => by subst h; norm_num at hp4
    omega
  have hb5 : 191 ≤ p5 := by
    have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5
  have hb6 : 193 ≤ p6 := by
    have : p6 ≠ 192 := fun h => by subst h; norm_num at hp6
    omega
  have hcoef : 258048 * (35670186639360) ≤ 267007 * (34505224420267) := by norm_num
  have hm := abund_mono_6 (A := 258048) (B := 267007)
    (x1 := 167) (x2 := 173) (x3 := 179) (x4 := 181) (x5 := 191) (x6 := 193)
    (y1 := p1) (y2 := p2) (y3 := p3) (y4 := p4) (y5 := p5) (y6 := p6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb1 hb2 hb3 hb4 hb5 hb6 (by convert hcoef using 1)
  rw [hdio] at hm
  exact Nat.not_succ_le_self _ hm

private lemma kill_p1_97 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 97 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 97 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (97 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (97 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 97 * p2 → A2 = 258048 * ((97 + 1) * (p2 + 1)) → B2 = 267007 * (97 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((97 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (97 * p2) * p3 * p4 * p5 * p6) = 4005105 * (97 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((97 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (97 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (97 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 97 * p2 * p3 → A3 = 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (97 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (97 * p2 * p3) * p4 * p5 * p6) = 4005105 * (97 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (97 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (97 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (98 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        267007 * (97 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 25288704) (B := 25899679)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (98 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 267007 * (97 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((97 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (97 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 25288704 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 25899679 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 997))
    have hlt12 : 97 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 97 x && Nat.ble x 199) = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 101 ∨ p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 281 := by
      by_contra hgt
      have hb3 : 283 ≤ p3 := by
        have hne : p3 ≠ 282 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 2579447808 * ((283 + 1) * (283 + 3) * (283 + 5) * (283 + 7)) ≤
          2615867579 * (283 * (283 + 2) * (283 + 4) * (283 + 6)) := by norm_num
      have hb4 : 283 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 283 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 283 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2579447808) (B := 2615867579)
        (x1 := 283) (x2 := 283 + 2) (x3 := 283 + 4) (x4 := 283 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (101 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 101 * p3 * p4 * p5 * p6) := by
        calc _ = 2579447808 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2615867579 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 281 ≤ 997))
      have hlt23 : 101 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 281) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 281) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 103 ∨ p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 ∨ p3 = 277 ∨ p3 = 281 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hkill3 ck3_97_101_191 rfl rfl rfl
    · exact hkill3 ck3_97_101_193 rfl rfl rfl
    · exact hkill3 ck3_97_101_197 rfl rfl rfl
    · exact hkill3 ck3_97_101_199 rfl rfl rfl
    · exact hkill3 ck3_97_101_211 rfl rfl rfl
    · exact hkill3 ck3_97_101_223 rfl rfl rfl
    · exact hkill3 ck3_97_101_227 rfl rfl rfl
    · exact hkill3 ck3_97_101_229 rfl rfl rfl
    · exact hkill3 ck3_97_101_233 rfl rfl rfl
    · exact hkill3 ck3_97_101_239 rfl rfl rfl
    · exact hkill3 ck3_97_101_241 rfl rfl rfl
    · exact hkill3 ck3_97_101_251 rfl rfl rfl
    · exact hkill3 ck3_97_101_257 rfl rfl rfl
    · exact hkill3 ck3_97_101_263 rfl rfl rfl
    · exact hkill3 ck3_97_101_269 rfl rfl rfl
    · exact hkill3 ck3_97_101_271 rfl rfl rfl
    · exact hkill3 ck3_97_101_277 rfl rfl rfl
    · exact hkill3 ck3_97_101_281 rfl rfl rfl
  · have hp3_le : p3 ≤ 277 := by
      by_contra hgt
      have hb3 : 281 ≤ p3 := by
        have hnot : ∀ x, 278 ≤ x → x ≤ 280 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2630025216 * ((281 + 1) * (281 + 3) * (281 + 5) * (281 + 7)) ≤
          2667666937 * (281 * (281 + 2) * (281 + 4) * (281 + 6)) := by norm_num
      have hb4 : 281 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 281 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 281 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2630025216) (B := 2667666937)
        (x1 := 281) (x2 := 281 + 2) (x3 := 281 + 4) (x4 := 281 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 2630025216 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2667666937 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 277 ≤ 997))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 277) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 277) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 ∨ p3 = 277 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hkill3 ck3_97_103_191 rfl rfl rfl
    · exact hkill3 ck3_97_103_193 rfl rfl rfl
    · exact hkill3 ck3_97_103_197 rfl rfl rfl
    · exact hkill3 ck3_97_103_199 rfl rfl rfl
    · exact hkill3 ck3_97_103_211 rfl rfl rfl
    · exact hkill3 ck3_97_103_223 rfl rfl rfl
    · exact hkill3 ck3_97_103_227 rfl rfl rfl
    · exact hkill3 ck3_97_103_229 rfl rfl rfl
    · exact hkill3 ck3_97_103_233 rfl rfl rfl
    · exact hkill3 ck3_97_103_239 rfl rfl rfl
    · exact hkill3 ck3_97_103_241 rfl rfl rfl
    · exact hkill3 ck3_97_103_251 rfl rfl rfl
    · exact hkill3 ck3_97_103_257 rfl rfl rfl
    · exact hkill3 ck3_97_103_263 rfl rfl rfl
    · exact hkill3 ck3_97_103_269 rfl rfl rfl
    · exact hkill3 ck3_97_103_271 rfl rfl rfl
    · exact hkill3 ck3_97_103_277 rfl rfl rfl
  · have hp3_le : p3 ≤ 271 := by
      by_contra hgt
      have hb3 : 277 ≤ p3 := by
        have hnot : ∀ x, 272 ≤ x → x ≤ 276 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2731180032 * ((277 + 1) * (277 + 3) * (277 + 5) * (277 + 7)) ≤
          2771265653 * (277 * (277 + 2) * (277 + 4) * (277 + 6)) := by norm_num
      have hb4 : 277 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 277 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 277 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2731180032) (B := 2771265653)
        (x1 := 277) (x2 := 277 + 2) (x3 := 277 + 4) (x4 := 277 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 2731180032 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2771265653 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 271 ≤ 997))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 271) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 271) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 ∨ p3 = 271 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_107_109 rfl rfl rfl
    · exact hkill3 ck3_97_107_113 rfl rfl rfl
    · exact hkill3 ck3_97_107_127 rfl rfl rfl
    · exact hkill3 ck3_97_107_131 rfl rfl rfl
    · exact hkill3 ck3_97_107_137 rfl rfl rfl
    · exact hkill3 ck3_97_107_139 rfl rfl rfl
    · exact hkill3 ck3_97_107_149 rfl rfl rfl
    · exact hkill3 ck3_97_107_151 rfl rfl rfl
    · exact hkill3 ck3_97_107_157 rfl rfl rfl
    · exact hkill3 ck3_97_107_163 rfl rfl rfl
    · exact hkill3 ck3_97_107_167 rfl rfl rfl
    · exact hkill3 ck3_97_107_173 rfl rfl rfl
    · exact hkill3 ck3_97_107_179 rfl rfl rfl
    · exact hkill3 ck3_97_107_181 rfl rfl rfl
    · exact hkill3 ck3_97_107_191 rfl rfl rfl
    · exact hkill3 ck3_97_107_193 rfl rfl rfl
    · exact hkill3 ck3_97_107_197 rfl rfl rfl
    · exact hkill3 ck3_97_107_199 rfl rfl rfl
    · exact hkill3 ck3_97_107_211 rfl rfl rfl
    · exact hkill3 ck3_97_107_223 rfl rfl rfl
    · exact hkill3 ck3_97_107_227 rfl rfl rfl
    · exact hkill3 ck3_97_107_229 rfl rfl rfl
    · exact hkill3 ck3_97_107_233 rfl rfl rfl
    · exact hkill3 ck3_97_107_239 rfl rfl rfl
    · exact hkill3 ck3_97_107_241 rfl rfl rfl
    · exact hkill3 ck3_97_107_251 rfl rfl rfl
    · exact hkill3 ck3_97_107_257 rfl rfl rfl
    · exact hkill3 ck3_97_107_263 rfl rfl rfl
    · exact hkill3 ck3_97_107_269 rfl rfl rfl
    · exact hkill3 ck3_97_107_271 rfl rfl rfl
  · have hp3_le : p3 ≤ 263 := by
      by_contra hgt
      have hb3 : 269 ≤ p3 := by
        have hnot : ∀ x, 264 ≤ x → x ≤ 268 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2781757440 * ((269 + 1) * (269 + 3) * (269 + 5) * (269 + 7)) ≤
          2823065011 * (269 * (269 + 2) * (269 + 4) * (269 + 6)) := by norm_num
      have hb4 : 269 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 269 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 269 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2781757440) (B := 2823065011)
        (x1 := 269) (x2 := 269 + 2) (x3 := 269 + 4) (x4 := 269 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 2781757440 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2823065011 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 263 ≤ 997))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 263) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 263) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_109_113 rfl rfl rfl
    · exact hkill3 ck3_97_109_127 rfl rfl rfl
    · exact hkill3 ck3_97_109_131 rfl rfl rfl
    · exact hkill3 ck3_97_109_137 rfl rfl rfl
    · exact hkill3 ck3_97_109_139 rfl rfl rfl
    · exact hkill3 ck3_97_109_149 rfl rfl rfl
    · exact hkill3 ck3_97_109_151 rfl rfl rfl
    · exact hkill3 ck3_97_109_157 rfl rfl rfl
    · exact hkill3 ck3_97_109_163 rfl rfl rfl
    · exact hkill3 ck3_97_109_167 rfl rfl rfl
    · exact hkill3 ck3_97_109_173 rfl rfl rfl
    · exact hkill3 ck3_97_109_179 rfl rfl rfl
    · exact hkill3 ck3_97_109_181 rfl rfl rfl
    · exact hkill3 ck3_97_109_191 rfl rfl rfl
    · exact hkill3 ck3_97_109_193 rfl rfl rfl
    · exact hkill3 ck3_97_109_197 rfl rfl rfl
    · exact hkill3 ck3_97_109_199 rfl rfl rfl
    · exact hkill3 ck3_97_109_211 rfl rfl rfl
    · exact hkill3 ck3_97_109_223 rfl rfl rfl
    · exact hkill3 ck3_97_109_227 rfl rfl rfl
    · exact hkill3 ck3_97_109_229 rfl rfl rfl
    · exact hkill3 ck3_97_109_233 rfl rfl rfl
    · exact hkill3 ck3_97_109_239 rfl rfl rfl
    · exact hkill3 ck3_97_109_241 rfl rfl rfl
    · exact hkill3 ck3_97_109_251 rfl rfl rfl
    · exact hkill3 ck3_97_109_257 rfl rfl rfl
    · exact hkill3 ck3_97_109_263 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2882912256 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          2926663727 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2882912256) (B := 2926663727)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 2882912256 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2926663727 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 997))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 257) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_113_127 rfl rfl rfl
    · exact hkill3 ck3_97_113_131 rfl rfl rfl
    · exact hkill3 ck3_97_113_137 rfl rfl rfl
    · exact hkill3 ck3_97_113_139 rfl rfl rfl
    · exact hkill3 ck3_97_113_149 rfl rfl rfl
    · exact hkill3 ck3_97_113_151 rfl rfl rfl
    · exact hkill3 ck3_97_113_157 rfl rfl rfl
    · exact hkill3 ck3_97_113_163 rfl rfl rfl
    · exact hkill3 ck3_97_113_167 rfl rfl rfl
    · exact hkill3 ck3_97_113_173 rfl rfl rfl
    · exact hkill3 ck3_97_113_179 rfl rfl rfl
    · exact hkill3 ck3_97_113_181 rfl rfl rfl
    · exact hkill3 ck3_97_113_191 rfl rfl rfl
    · exact hkill3 ck3_97_113_193 rfl rfl rfl
    · exact hkill3 ck3_97_113_197 rfl rfl rfl
    · exact hkill3 ck3_97_113_199 rfl rfl rfl
    · exact hkill3 ck3_97_113_211 rfl rfl rfl
    · exact hkill3 ck3_97_113_223 rfl rfl rfl
    · exact hkill3 ck3_97_113_227 rfl rfl rfl
    · exact hkill3 ck3_97_113_229 rfl rfl rfl
    · exact hkill3 ck3_97_113_233 rfl rfl rfl
    · exact hkill3 ck3_97_113_239 rfl rfl rfl
    · exact hkill3 ck3_97_113_241 rfl rfl rfl
    · exact hkill3 ck3_97_113_251 rfl rfl rfl
    · exact hkill3 ck3_97_113_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3236954112 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          3289259233 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3236954112) (B := 3289259233)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3236954112 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3289259233 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 241) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_127_131 rfl rfl rfl
    · exact hkill3 ck3_97_127_137 rfl rfl rfl
    · exact hkill3 ck3_97_127_139 rfl rfl rfl
    · exact hkill3 ck3_97_127_149 rfl rfl rfl
    · exact hkill3 ck3_97_127_151 rfl rfl rfl
    · exact hkill3 ck3_97_127_157 rfl rfl rfl
    · exact hkill3 ck3_97_127_163 rfl rfl rfl
    · exact hkill3 ck3_97_127_167 rfl rfl rfl
    · exact hkill3 ck3_97_127_173 rfl rfl rfl
    · exact hkill3 ck3_97_127_179 rfl rfl rfl
    · exact hkill3 ck3_97_127_181 rfl rfl rfl
    · exact hkill3 ck3_97_127_191 rfl rfl rfl
    · exact hkill3 ck3_97_127_193 rfl rfl rfl
    · exact hkill3 ck3_97_127_197 rfl rfl rfl
    · exact hkill3 ck3_97_127_199 rfl rfl rfl
    · exact hkill3 ck3_97_127_211 rfl rfl rfl
    · exact hkill3 ck3_97_127_223 rfl rfl rfl
    · exact hkill3 ck3_97_127_227 rfl rfl rfl
    · exact hkill3 ck3_97_127_229 rfl rfl rfl
    · exact hkill3 ck3_97_127_233 rfl rfl rfl
    · exact hkill3 ck3_97_127_239 rfl rfl rfl
    · exact hkill3 ck3_97_127_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3338108928 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          3392857949 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3338108928) (B := 3392857949)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3338108928 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3392857949 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 241) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_131_137 rfl rfl rfl
    · exact hkill3 ck3_97_131_139 rfl rfl rfl
    · exact hkill3 ck3_97_131_149 rfl rfl rfl
    · exact hkill3 ck3_97_131_151 rfl rfl rfl
    · exact hkill3 ck3_97_131_157 rfl rfl rfl
    · exact hkill3 ck3_97_131_163 rfl rfl rfl
    · exact hkill3 ck3_97_131_167 rfl rfl rfl
    · exact hkill3 ck3_97_131_173 rfl rfl rfl
    · exact hkill3 ck3_97_131_179 rfl rfl rfl
    · exact hkill3 ck3_97_131_181 rfl rfl rfl
    · exact hkill3 ck3_97_131_191 rfl rfl rfl
    · exact hkill3 ck3_97_131_193 rfl rfl rfl
    · exact hkill3 ck3_97_131_197 rfl rfl rfl
    · exact hkill3 ck3_97_131_199 rfl rfl rfl
    · exact hkill3 ck3_97_131_211 rfl rfl rfl
    · exact hkill3 ck3_97_131_223 rfl rfl rfl
    · exact hkill3 ck3_97_131_227 rfl rfl rfl
    · exact hkill3 ck3_97_131_229 rfl rfl rfl
    · exact hkill3 ck3_97_131_233 rfl rfl rfl
    · exact hkill3 ck3_97_131_239 rfl rfl rfl
    · exact hkill3 ck3_97_131_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3489841152 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          3548256023 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3489841152) (B := 3548256023)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3489841152 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3548256023 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 997))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 233) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_137_139 rfl rfl rfl
    · exact hkill3 ck3_97_137_149 rfl rfl rfl
    · exact hkill3 ck3_97_137_151 rfl rfl rfl
    · exact hkill3 ck3_97_137_157 rfl rfl rfl
    · exact hkill3 ck3_97_137_163 rfl rfl rfl
    · exact hkill3 ck3_97_137_167 rfl rfl rfl
    · exact hkill3 ck3_97_137_173 rfl rfl rfl
    · exact hkill3 ck3_97_137_179 rfl rfl rfl
    · exact hkill3 ck3_97_137_181 rfl rfl rfl
    · exact hkill3 ck3_97_137_191 rfl rfl rfl
    · exact hkill3 ck3_97_137_193 rfl rfl rfl
    · exact hkill3 ck3_97_137_197 rfl rfl rfl
    · exact hkill3 ck3_97_137_199 rfl rfl rfl
    · exact hkill3 ck3_97_137_211 rfl rfl rfl
    · exact hkill3 ck3_97_137_223 rfl rfl rfl
    · exact hkill3 ck3_97_137_227 rfl rfl rfl
    · exact hkill3 ck3_97_137_229 rfl rfl rfl
    · exact hkill3 ck3_97_137_233 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3540418560 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          3600055381 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3540418560) (B := 3600055381)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((97 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (97 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 3540418560 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3600055381 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 997))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 233) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_97_139_149 rfl rfl rfl
    · exact hkill3 ck3_97_139_151 rfl rfl rfl
    · exact hkill3 ck3_97_139_157 rfl rfl rfl
    · exact hkill3 ck3_97_139_163 rfl rfl rfl
    · exact hkill3 ck3_97_139_167 rfl rfl rfl
    · exact hkill3 ck3_97_139_173 rfl rfl rfl
    · exact hkill3 ck3_97_139_179 rfl rfl rfl
    · exact hkill3 ck3_97_139_181 rfl rfl rfl
    · exact hkill3 ck3_97_139_191 rfl rfl rfl
    · exact hkill3 ck3_97_139_193 rfl rfl rfl
    · exact hkill3 ck3_97_139_197 rfl rfl rfl
    · exact hkill3 ck3_97_139_199 rfl rfl rfl
    · exact hkill3 ck3_97_139_211 rfl rfl rfl
    · exact hkill3 ck3_97_139_223 rfl rfl rfl
    · exact hkill3 ck3_97_139_227 rfl rfl rfl
    · exact hkill3 ck3_97_139_229 rfl rfl rfl
    · exact hkill3 ck3_97_139_233 rfl rfl rfl
  · exact hkill2 ck_97_149 rfl rfl rfl
  · exact hkill2 ck_97_151 rfl rfl rfl
  · exact hkill2 ck_97_157 rfl rfl rfl
  · exact hkill2 ck_97_163 rfl rfl rfl
  · exact hkill2 ck_97_167 rfl rfl rfl
  · exact hkill2 ck_97_173 rfl rfl rfl
  · exact hkill2 ck_97_179 rfl rfl rfl
  · exact hkill2 ck_97_181 rfl rfl rfl
  · exact hkill2 ck_97_191 rfl rfl rfl
  · exact hkill2 ck_97_193 rfl rfl rfl
  · exact hkill2 ck_97_197 rfl rfl rfl
  · exact hkill2 ck_97_199 rfl rfl rfl

private lemma kill_p1_101 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 101 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 101 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (101 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (101 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 101 * p2 → A2 = 258048 * ((101 + 1) * (p2 + 1)) → B2 = 267007 * (101 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((101 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (101 * p2) * p3 * p4 * p5 * p6) = 4005105 * (101 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((101 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (101 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (101 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 101 * p2 * p3 → A3 = 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (101 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (101 * p2 * p3) * p4 * p5 * p6) = 4005105 * (101 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (101 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (101 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (102 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        267007 * (101 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 26320896) (B := 26967707)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (102 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 267007 * (101 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((101 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (101 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 26320896 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 26967707 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 997))
    have hlt12 : 101 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 101 x && Nat.ble x 199) = [103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 103 ∨ p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 269 := by
      by_contra hgt
      have hb3 : 271 ≤ p3 := by
        have hne : p3 ≠ 270 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 2737373184 * ((271 + 1) * (271 + 3) * (271 + 5) * (271 + 7)) ≤
          2777673821 * (271 * (271 + 2) * (271 + 4) * (271 + 6)) := by norm_num
      have hb4 : 271 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 271 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 271 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2737373184) (B := 2777673821)
        (x1 := 271) (x2 := 271 + 2) (x3 := 271 + 4) (x4 := 271 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (103 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 103 * p3 * p4 * p5 * p6) := by
        calc _ = 2737373184 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2777673821 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 269 ≤ 997))
      have hlt23 : 103 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 269) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 269) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 107 ∨ p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 ∨ p3 = 269 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_103_107 rfl rfl rfl
    · exact hkill3 ck3_101_103_109 rfl rfl rfl
    · exact hkill3 ck3_101_103_113 rfl rfl rfl
    · exact hkill3 ck3_101_103_127 rfl rfl rfl
    · exact hkill3 ck3_101_103_131 rfl rfl rfl
    · exact hkill3 ck3_101_103_137 rfl rfl rfl
    · exact hkill3 ck3_101_103_139 rfl rfl rfl
    · exact hkill3 ck3_101_103_149 rfl rfl rfl
    · exact hkill3 ck3_101_103_151 rfl rfl rfl
    · exact hkill3 ck3_101_103_157 rfl rfl rfl
    · exact hkill3 ck3_101_103_163 rfl rfl rfl
    · exact hkill3 ck3_101_103_167 rfl rfl rfl
    · exact hkill3 ck3_101_103_173 rfl rfl rfl
    · exact hkill3 ck3_101_103_179 rfl rfl rfl
    · exact hkill3 ck3_101_103_181 rfl rfl rfl
    · exact hkill3 ck3_101_103_191 rfl rfl rfl
    · exact hkill3 ck3_101_103_193 rfl rfl rfl
    · exact hkill3 ck3_101_103_197 rfl rfl rfl
    · exact hkill3 ck3_101_103_199 rfl rfl rfl
    · exact hkill3 ck3_101_103_211 rfl rfl rfl
    · exact hkill3 ck3_101_103_223 rfl rfl rfl
    · exact hkill3 ck3_101_103_227 rfl rfl rfl
    · exact hkill3 ck3_101_103_229 rfl rfl rfl
    · exact hkill3 ck3_101_103_233 rfl rfl rfl
    · exact hkill3 ck3_101_103_239 rfl rfl rfl
    · exact hkill3 ck3_101_103_241 rfl rfl rfl
    · exact hkill3 ck3_101_103_251 rfl rfl rfl
    · exact hkill3 ck3_101_103_257 rfl rfl rfl
    · exact hkill3 ck3_101_103_263 rfl rfl rfl
    · exact hkill3 ck3_101_103_269 rfl rfl rfl
  · have hp3_le : p3 ≤ 263 := by
      by_contra hgt
      have hb3 : 269 ≤ p3 := by
        have hnot : ∀ x, 264 ≤ x → x ≤ 268 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2842656768 * ((269 + 1) * (269 + 3) * (269 + 5) * (269 + 7)) ≤
          2885544649 * (269 * (269 + 2) * (269 + 4) * (269 + 6)) := by norm_num
      have hb4 : 269 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 269 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 269 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2842656768) (B := 2885544649)
        (x1 := 269) (x2 := 269 + 2) (x3 := 269 + 4) (x4 := 269 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 2842656768 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2885544649 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 263 ≤ 997))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 263) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 263) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 ∨ p3 = 263 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_107_109 rfl rfl rfl
    · exact hkill3 ck3_101_107_113 rfl rfl rfl
    · exact hkill3 ck3_101_107_127 rfl rfl rfl
    · exact hkill3 ck3_101_107_131 rfl rfl rfl
    · exact hkill3 ck3_101_107_137 rfl rfl rfl
    · exact hkill3 ck3_101_107_139 rfl rfl rfl
    · exact hkill3 ck3_101_107_149 rfl rfl rfl
    · exact hkill3 ck3_101_107_151 rfl rfl rfl
    · exact hkill3 ck3_101_107_157 rfl rfl rfl
    · exact hkill3 ck3_101_107_163 rfl rfl rfl
    · exact hkill3 ck3_101_107_167 rfl rfl rfl
    · exact hkill3 ck3_101_107_173 rfl rfl rfl
    · exact hkill3 ck3_101_107_179 rfl rfl rfl
    · exact hkill3 ck3_101_107_181 rfl rfl rfl
    · exact hkill3 ck3_101_107_191 rfl rfl rfl
    · exact hkill3 ck3_101_107_193 rfl rfl rfl
    · exact hkill3 ck3_101_107_197 rfl rfl rfl
    · exact hkill3 ck3_101_107_199 rfl rfl rfl
    · exact hkill3 ck3_101_107_211 rfl rfl rfl
    · exact hkill3 ck3_101_107_223 rfl rfl rfl
    · exact hkill3 ck3_101_107_227 rfl rfl rfl
    · exact hkill3 ck3_101_107_229 rfl rfl rfl
    · exact hkill3 ck3_101_107_233 rfl rfl rfl
    · exact hkill3 ck3_101_107_239 rfl rfl rfl
    · exact hkill3 ck3_101_107_241 rfl rfl rfl
    · exact hkill3 ck3_101_107_251 rfl rfl rfl
    · exact hkill3 ck3_101_107_257 rfl rfl rfl
    · exact hkill3 ck3_101_107_263 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2895298560 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          2939480063 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2895298560) (B := 2939480063)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 2895298560 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2939480063 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 997))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 257) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_109_113 rfl rfl rfl
    · exact hkill3 ck3_101_109_127 rfl rfl rfl
    · exact hkill3 ck3_101_109_131 rfl rfl rfl
    · exact hkill3 ck3_101_109_137 rfl rfl rfl
    · exact hkill3 ck3_101_109_139 rfl rfl rfl
    · exact hkill3 ck3_101_109_149 rfl rfl rfl
    · exact hkill3 ck3_101_109_151 rfl rfl rfl
    · exact hkill3 ck3_101_109_157 rfl rfl rfl
    · exact hkill3 ck3_101_109_163 rfl rfl rfl
    · exact hkill3 ck3_101_109_167 rfl rfl rfl
    · exact hkill3 ck3_101_109_173 rfl rfl rfl
    · exact hkill3 ck3_101_109_179 rfl rfl rfl
    · exact hkill3 ck3_101_109_181 rfl rfl rfl
    · exact hkill3 ck3_101_109_191 rfl rfl rfl
    · exact hkill3 ck3_101_109_193 rfl rfl rfl
    · exact hkill3 ck3_101_109_197 rfl rfl rfl
    · exact hkill3 ck3_101_109_199 rfl rfl rfl
    · exact hkill3 ck3_101_109_211 rfl rfl rfl
    · exact hkill3 ck3_101_109_223 rfl rfl rfl
    · exact hkill3 ck3_101_109_227 rfl rfl rfl
    · exact hkill3 ck3_101_109_229 rfl rfl rfl
    · exact hkill3 ck3_101_109_233 rfl rfl rfl
    · exact hkill3 ck3_101_109_239 rfl rfl rfl
    · exact hkill3 ck3_101_109_241 rfl rfl rfl
    · exact hkill3 ck3_101_109_251 rfl rfl rfl
    · exact hkill3 ck3_101_109_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3000582144 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3047350891 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3000582144) (B := 3047350891)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 3000582144 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3047350891 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 997))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 251) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_113_127 rfl rfl rfl
    · exact hkill3 ck3_101_113_131 rfl rfl rfl
    · exact hkill3 ck3_101_113_137 rfl rfl rfl
    · exact hkill3 ck3_101_113_139 rfl rfl rfl
    · exact hkill3 ck3_101_113_149 rfl rfl rfl
    · exact hkill3 ck3_101_113_151 rfl rfl rfl
    · exact hkill3 ck3_101_113_157 rfl rfl rfl
    · exact hkill3 ck3_101_113_163 rfl rfl rfl
    · exact hkill3 ck3_101_113_167 rfl rfl rfl
    · exact hkill3 ck3_101_113_173 rfl rfl rfl
    · exact hkill3 ck3_101_113_179 rfl rfl rfl
    · exact hkill3 ck3_101_113_181 rfl rfl rfl
    · exact hkill3 ck3_101_113_191 rfl rfl rfl
    · exact hkill3 ck3_101_113_193 rfl rfl rfl
    · exact hkill3 ck3_101_113_197 rfl rfl rfl
    · exact hkill3 ck3_101_113_199 rfl rfl rfl
    · exact hkill3 ck3_101_113_211 rfl rfl rfl
    · exact hkill3 ck3_101_113_223 rfl rfl rfl
    · exact hkill3 ck3_101_113_227 rfl rfl rfl
    · exact hkill3 ck3_101_113_229 rfl rfl rfl
    · exact hkill3 ck3_101_113_233 rfl rfl rfl
    · exact hkill3 ck3_101_113_239 rfl rfl rfl
    · exact hkill3 ck3_101_113_241 rfl rfl rfl
    · exact hkill3 ck3_101_113_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 239 := by
      by_contra hgt
      have hb3 : 241 ≤ p3 := by
        have hne : p3 ≠ 240 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3369074688 * ((241 + 1) * (241 + 3) * (241 + 5) * (241 + 7)) ≤
          3424898789 * (241 * (241 + 2) * (241 + 4) * (241 + 6)) := by norm_num
      have hb4 : 241 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 241 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 241 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3369074688) (B := 3424898789)
        (x1 := 241) (x2 := 241 + 2) (x3 := 241 + 4) (x4 := 241 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3369074688 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3424898789 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 239 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 239) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 239) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_127_131 rfl rfl rfl
    · exact hkill3 ck3_101_127_137 rfl rfl rfl
    · exact hkill3 ck3_101_127_139 rfl rfl rfl
    · exact hkill3 ck3_101_127_149 rfl rfl rfl
    · exact hkill3 ck3_101_127_151 rfl rfl rfl
    · exact hkill3 ck3_101_127_157 rfl rfl rfl
    · exact hkill3 ck3_101_127_163 rfl rfl rfl
    · exact hkill3 ck3_101_127_167 rfl rfl rfl
    · exact hkill3 ck3_101_127_173 rfl rfl rfl
    · exact hkill3 ck3_101_127_179 rfl rfl rfl
    · exact hkill3 ck3_101_127_181 rfl rfl rfl
    · exact hkill3 ck3_101_127_191 rfl rfl rfl
    · exact hkill3 ck3_101_127_193 rfl rfl rfl
    · exact hkill3 ck3_101_127_197 rfl rfl rfl
    · exact hkill3 ck3_101_127_199 rfl rfl rfl
    · exact hkill3 ck3_101_127_211 rfl rfl rfl
    · exact hkill3 ck3_101_127_223 rfl rfl rfl
    · exact hkill3 ck3_101_127_227 rfl rfl rfl
    · exact hkill3 ck3_101_127_229 rfl rfl rfl
    · exact hkill3 ck3_101_127_233 rfl rfl rfl
    · exact hkill3 ck3_101_127_239 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3474358272 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          3532769617 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3474358272) (B := 3532769617)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3474358272 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3532769617 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 233) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_131_137 rfl rfl rfl
    · exact hkill3 ck3_101_131_139 rfl rfl rfl
    · exact hkill3 ck3_101_131_149 rfl rfl rfl
    · exact hkill3 ck3_101_131_151 rfl rfl rfl
    · exact hkill3 ck3_101_131_157 rfl rfl rfl
    · exact hkill3 ck3_101_131_163 rfl rfl rfl
    · exact hkill3 ck3_101_131_167 rfl rfl rfl
    · exact hkill3 ck3_101_131_173 rfl rfl rfl
    · exact hkill3 ck3_101_131_179 rfl rfl rfl
    · exact hkill3 ck3_101_131_181 rfl rfl rfl
    · exact hkill3 ck3_101_131_191 rfl rfl rfl
    · exact hkill3 ck3_101_131_193 rfl rfl rfl
    · exact hkill3 ck3_101_131_197 rfl rfl rfl
    · exact hkill3 ck3_101_131_199 rfl rfl rfl
    · exact hkill3 ck3_101_131_211 rfl rfl rfl
    · exact hkill3 ck3_101_131_223 rfl rfl rfl
    · exact hkill3 ck3_101_131_227 rfl rfl rfl
    · exact hkill3 ck3_101_131_229 rfl rfl rfl
    · exact hkill3 ck3_101_131_233 rfl rfl rfl
  · have hp3_le : p3 ≤ 229 := by
      by_contra hgt
      have hb3 : 233 ≤ p3 := by
        have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3632283648 * ((233 + 1) * (233 + 3) * (233 + 5) * (233 + 7)) ≤
          3694575859 * (233 * (233 + 2) * (233 + 4) * (233 + 6)) := by norm_num
      have hb4 : 233 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 233 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 233 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3632283648) (B := 3694575859)
        (x1 := 233) (x2 := 233 + 2) (x3 := 233 + 4) (x4 := 233 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3632283648 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3694575859 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 229 ≤ 997))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 229) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 229) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_137_139 rfl rfl rfl
    · exact hkill3 ck3_101_137_149 rfl rfl rfl
    · exact hkill3 ck3_101_137_151 rfl rfl rfl
    · exact hkill3 ck3_101_137_157 rfl rfl rfl
    · exact hkill3 ck3_101_137_163 rfl rfl rfl
    · exact hkill3 ck3_101_137_167 rfl rfl rfl
    · exact hkill3 ck3_101_137_173 rfl rfl rfl
    · exact hkill3 ck3_101_137_179 rfl rfl rfl
    · exact hkill3 ck3_101_137_181 rfl rfl rfl
    · exact hkill3 ck3_101_137_191 rfl rfl rfl
    · exact hkill3 ck3_101_137_193 rfl rfl rfl
    · exact hkill3 ck3_101_137_197 rfl rfl rfl
    · exact hkill3 ck3_101_137_199 rfl rfl rfl
    · exact hkill3 ck3_101_137_211 rfl rfl rfl
    · exact hkill3 ck3_101_137_223 rfl rfl rfl
    · exact hkill3 ck3_101_137_227 rfl rfl rfl
    · exact hkill3 ck3_101_137_229 rfl rfl rfl
  · have hp3_le : p3 ≤ 229 := by
      by_contra hgt
      have hb3 : 233 ≤ p3 := by
        have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3684925440 * ((233 + 1) * (233 + 3) * (233 + 5) * (233 + 7)) ≤
          3748511273 * (233 * (233 + 2) * (233 + 4) * (233 + 6)) := by norm_num
      have hb4 : 233 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 233 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 233 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3684925440) (B := 3748511273)
        (x1 := 233) (x2 := 233 + 2) (x3 := 233 + 4) (x4 := 233 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((101 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (101 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 3684925440 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3748511273 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 229 ≤ 997))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 229) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 229) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_101_139_149 rfl rfl rfl
    · exact hkill3 ck3_101_139_151 rfl rfl rfl
    · exact hkill3 ck3_101_139_157 rfl rfl rfl
    · exact hkill3 ck3_101_139_163 rfl rfl rfl
    · exact hkill3 ck3_101_139_167 rfl rfl rfl
    · exact hkill3 ck3_101_139_173 rfl rfl rfl
    · exact hkill3 ck3_101_139_179 rfl rfl rfl
    · exact hkill3 ck3_101_139_181 rfl rfl rfl
    · exact hkill3 ck3_101_139_191 rfl rfl rfl
    · exact hkill3 ck3_101_139_193 rfl rfl rfl
    · exact hkill3 ck3_101_139_197 rfl rfl rfl
    · exact hkill3 ck3_101_139_199 rfl rfl rfl
    · exact hkill3 ck3_101_139_211 rfl rfl rfl
    · exact hkill3 ck3_101_139_223 rfl rfl rfl
    · exact hkill3 ck3_101_139_227 rfl rfl rfl
    · exact hkill3 ck3_101_139_229 rfl rfl rfl
  · exact hkill2 ck_101_149 rfl rfl rfl
  · exact hkill2 ck_101_151 rfl rfl rfl
  · exact hkill2 ck_101_157 rfl rfl rfl
  · exact hkill2 ck_101_163 rfl rfl rfl
  · exact hkill2 ck_101_167 rfl rfl rfl
  · exact hkill2 ck_101_173 rfl rfl rfl
  · exact hkill2 ck_101_179 rfl rfl rfl
  · exact hkill2 ck_101_181 rfl rfl rfl
  · exact hkill2 ck_101_191 rfl rfl rfl
  · exact hkill2 ck_101_193 rfl rfl rfl
  · exact hkill2 ck_101_197 rfl rfl rfl
  · exact hkill2 ck_101_199 rfl rfl rfl

private lemma kill_p1_103 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 103 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 103 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (103 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (103 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 103 * p2 → A2 = 258048 * ((103 + 1) * (p2 + 1)) → B2 = 267007 * (103 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((103 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (103 * p2) * p3 * p4 * p5 * p6) = 4005105 * (103 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((103 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (103 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (103 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 103 * p2 * p3 → A3 = 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (103 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (103 * p2 * p3) * p4 * p5 * p6) = 4005105 * (103 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (103 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (103 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 199 := by
    by_contra hgt
    have hb2 : 211 ≤ p2 := by
      have hnot : ∀ x, 200 ≤ x → x ≤ 210 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (104 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) ≤
        267007 * (103 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := by norm_num
    have hb3 : 211 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 211 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 211 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 211 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 26836992) (B := 27501721)
      (x1 := 211) (x2 := 211 + 2) (x3 := 211 + 4) (x4 := 211 + 6) (x5 := 211 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (104 * (211 + 1) * (211 + 3) * (211 + 5) * (211 + 7) * (211 + 9)) := by ring
            _ ≤ 267007 * (103 * 211 * (211 + 2) * (211 + 4) * (211 + 6) * (211 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((103 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (103 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 26836992 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 27501721 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 199 ≤ 997))
    have hlt12 : 103 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 103 x && Nat.ble x 199) = [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 107 ∨ p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2898395136 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          2942684147 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2898395136) (B := 2942684147)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (107 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 107 * p3 * p4 * p5 * p6) := by
        calc _ = 2898395136 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2942684147 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 997))
      have hlt23 : 107 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 257) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 109 ∨ p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_107_109 rfl rfl rfl
    · exact hkill3 ck3_103_107_113 rfl rfl rfl
    · exact hkill3 ck3_103_107_127 rfl rfl rfl
    · exact hkill3 ck3_103_107_131 rfl rfl rfl
    · exact hkill3 ck3_103_107_137 rfl rfl rfl
    · exact hkill3 ck3_103_107_139 rfl rfl rfl
    · exact hkill3 ck3_103_107_149 rfl rfl rfl
    · exact hkill3 ck3_103_107_151 rfl rfl rfl
    · exact hkill3 ck3_103_107_157 rfl rfl rfl
    · exact hkill3 ck3_103_107_163 rfl rfl rfl
    · exact hkill3 ck3_103_107_167 rfl rfl rfl
    · exact hkill3 ck3_103_107_173 rfl rfl rfl
    · exact hkill3 ck3_103_107_179 rfl rfl rfl
    · exact hkill3 ck3_103_107_181 rfl rfl rfl
    · exact hkill3 ck3_103_107_191 rfl rfl rfl
    · exact hkill3 ck3_103_107_193 rfl rfl rfl
    · exact hkill3 ck3_103_107_197 rfl rfl rfl
    · exact hkill3 ck3_103_107_199 rfl rfl rfl
    · exact hkill3 ck3_103_107_211 rfl rfl rfl
    · exact hkill3 ck3_103_107_223 rfl rfl rfl
    · exact hkill3 ck3_103_107_227 rfl rfl rfl
    · exact hkill3 ck3_103_107_229 rfl rfl rfl
    · exact hkill3 ck3_103_107_233 rfl rfl rfl
    · exact hkill3 ck3_103_107_239 rfl rfl rfl
    · exact hkill3 ck3_103_107_241 rfl rfl rfl
    · exact hkill3 ck3_103_107_251 rfl rfl rfl
    · exact hkill3 ck3_103_107_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 257 := by
      by_contra hgt
      have hb3 : 263 ≤ p3 := by
        have hnot : ∀ x, 258 ≤ x → x ≤ 262 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 2952069120 * ((263 + 1) * (263 + 3) * (263 + 5) * (263 + 7)) ≤
          2997687589 * (263 * (263 + 2) * (263 + 4) * (263 + 6)) := by norm_num
      have hb4 : 263 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 263 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 263 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 2952069120) (B := 2997687589)
        (x1 := 263) (x2 := 263 + 2) (x3 := 263 + 4) (x4 := 263 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 2952069120 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 2997687589 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 257 ≤ 997))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 257) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 257) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 ∨ p3 = 257 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_109_113 rfl rfl rfl
    · exact hkill3 ck3_103_109_127 rfl rfl rfl
    · exact hkill3 ck3_103_109_131 rfl rfl rfl
    · exact hkill3 ck3_103_109_137 rfl rfl rfl
    · exact hkill3 ck3_103_109_139 rfl rfl rfl
    · exact hkill3 ck3_103_109_149 rfl rfl rfl
    · exact hkill3 ck3_103_109_151 rfl rfl rfl
    · exact hkill3 ck3_103_109_157 rfl rfl rfl
    · exact hkill3 ck3_103_109_163 rfl rfl rfl
    · exact hkill3 ck3_103_109_167 rfl rfl rfl
    · exact hkill3 ck3_103_109_173 rfl rfl rfl
    · exact hkill3 ck3_103_109_179 rfl rfl rfl
    · exact hkill3 ck3_103_109_181 rfl rfl rfl
    · exact hkill3 ck3_103_109_191 rfl rfl rfl
    · exact hkill3 ck3_103_109_193 rfl rfl rfl
    · exact hkill3 ck3_103_109_197 rfl rfl rfl
    · exact hkill3 ck3_103_109_199 rfl rfl rfl
    · exact hkill3 ck3_103_109_211 rfl rfl rfl
    · exact hkill3 ck3_103_109_223 rfl rfl rfl
    · exact hkill3 ck3_103_109_227 rfl rfl rfl
    · exact hkill3 ck3_103_109_229 rfl rfl rfl
    · exact hkill3 ck3_103_109_233 rfl rfl rfl
    · exact hkill3 ck3_103_109_239 rfl rfl rfl
    · exact hkill3 ck3_103_109_241 rfl rfl rfl
    · exact hkill3 ck3_103_109_251 rfl rfl rfl
    · exact hkill3 ck3_103_109_257 rfl rfl rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3059417088 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3107694473 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3059417088) (B := 3107694473)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 3059417088 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3107694473 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 997))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 251) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_113_127 rfl rfl rfl
    · exact hkill3 ck3_103_113_131 rfl rfl rfl
    · exact hkill3 ck3_103_113_137 rfl rfl rfl
    · exact hkill3 ck3_103_113_139 rfl rfl rfl
    · exact hkill3 ck3_103_113_149 rfl rfl rfl
    · exact hkill3 ck3_103_113_151 rfl rfl rfl
    · exact hkill3 ck3_103_113_157 rfl rfl rfl
    · exact hkill3 ck3_103_113_163 rfl rfl rfl
    · exact hkill3 ck3_103_113_167 rfl rfl rfl
    · exact hkill3 ck3_103_113_173 rfl rfl rfl
    · exact hkill3 ck3_103_113_179 rfl rfl rfl
    · exact hkill3 ck3_103_113_181 rfl rfl rfl
    · exact hkill3 ck3_103_113_191 rfl rfl rfl
    · exact hkill3 ck3_103_113_193 rfl rfl rfl
    · exact hkill3 ck3_103_113_197 rfl rfl rfl
    · exact hkill3 ck3_103_113_199 rfl rfl rfl
    · exact hkill3 ck3_103_113_211 rfl rfl rfl
    · exact hkill3 ck3_103_113_223 rfl rfl rfl
    · exact hkill3 ck3_103_113_227 rfl rfl rfl
    · exact hkill3 ck3_103_113_229 rfl rfl rfl
    · exact hkill3 ck3_103_113_233 rfl rfl rfl
    · exact hkill3 ck3_103_113_239 rfl rfl rfl
    · exact hkill3 ck3_103_113_241 rfl rfl rfl
    · exact hkill3 ck3_103_113_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3435134976 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          3492718567 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3435134976) (B := 3492718567)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3435134976 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3492718567 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 233) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_127_131 rfl rfl rfl
    · exact hkill3 ck3_103_127_137 rfl rfl rfl
    · exact hkill3 ck3_103_127_139 rfl rfl rfl
    · exact hkill3 ck3_103_127_149 rfl rfl rfl
    · exact hkill3 ck3_103_127_151 rfl rfl rfl
    · exact hkill3 ck3_103_127_157 rfl rfl rfl
    · exact hkill3 ck3_103_127_163 rfl rfl rfl
    · exact hkill3 ck3_103_127_167 rfl rfl rfl
    · exact hkill3 ck3_103_127_173 rfl rfl rfl
    · exact hkill3 ck3_103_127_179 rfl rfl rfl
    · exact hkill3 ck3_103_127_181 rfl rfl rfl
    · exact hkill3 ck3_103_127_191 rfl rfl rfl
    · exact hkill3 ck3_103_127_193 rfl rfl rfl
    · exact hkill3 ck3_103_127_197 rfl rfl rfl
    · exact hkill3 ck3_103_127_199 rfl rfl rfl
    · exact hkill3 ck3_103_127_211 rfl rfl rfl
    · exact hkill3 ck3_103_127_223 rfl rfl rfl
    · exact hkill3 ck3_103_127_227 rfl rfl rfl
    · exact hkill3 ck3_103_127_229 rfl rfl rfl
    · exact hkill3 ck3_103_127_233 rfl rfl rfl
  · have hp3_le : p3 ≤ 233 := by
      by_contra hgt
      have hb3 : 239 ≤ p3 := by
        have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3542482944 * ((239 + 1) * (239 + 3) * (239 + 5) * (239 + 7)) ≤
          3602725451 * (239 * (239 + 2) * (239 + 4) * (239 + 6)) := by norm_num
      have hb4 : 239 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 239 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 239 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3542482944) (B := 3602725451)
        (x1 := 239) (x2 := 239 + 2) (x3 := 239 + 4) (x4 := 239 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3542482944 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3602725451 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 233 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 233) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 233) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_131_137 rfl rfl rfl
    · exact hkill3 ck3_103_131_139 rfl rfl rfl
    · exact hkill3 ck3_103_131_149 rfl rfl rfl
    · exact hkill3 ck3_103_131_151 rfl rfl rfl
    · exact hkill3 ck3_103_131_157 rfl rfl rfl
    · exact hkill3 ck3_103_131_163 rfl rfl rfl
    · exact hkill3 ck3_103_131_167 rfl rfl rfl
    · exact hkill3 ck3_103_131_173 rfl rfl rfl
    · exact hkill3 ck3_103_131_179 rfl rfl rfl
    · exact hkill3 ck3_103_131_181 rfl rfl rfl
    · exact hkill3 ck3_103_131_191 rfl rfl rfl
    · exact hkill3 ck3_103_131_193 rfl rfl rfl
    · exact hkill3 ck3_103_131_197 rfl rfl rfl
    · exact hkill3 ck3_103_131_199 rfl rfl rfl
    · exact hkill3 ck3_103_131_211 rfl rfl rfl
    · exact hkill3 ck3_103_131_223 rfl rfl rfl
    · exact hkill3 ck3_103_131_227 rfl rfl rfl
    · exact hkill3 ck3_103_131_229 rfl rfl rfl
    · exact hkill3 ck3_103_131_233 rfl rfl rfl
  · have hp3_le : p3 ≤ 229 := by
      by_contra hgt
      have hb3 : 233 ≤ p3 := by
        have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3703504896 * ((233 + 1) * (233 + 3) * (233 + 5) * (233 + 7)) ≤
          3767735777 * (233 * (233 + 2) * (233 + 4) * (233 + 6)) := by norm_num
      have hb4 : 233 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 233 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 233 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3703504896) (B := 3767735777)
        (x1 := 233) (x2 := 233 + 2) (x3 := 233 + 4) (x4 := 233 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3703504896 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3767735777 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 229 ≤ 997))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 229) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 229) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_137_139 rfl rfl rfl
    · exact hkill3 ck3_103_137_149 rfl rfl rfl
    · exact hkill3 ck3_103_137_151 rfl rfl rfl
    · exact hkill3 ck3_103_137_157 rfl rfl rfl
    · exact hkill3 ck3_103_137_163 rfl rfl rfl
    · exact hkill3 ck3_103_137_167 rfl rfl rfl
    · exact hkill3 ck3_103_137_173 rfl rfl rfl
    · exact hkill3 ck3_103_137_179 rfl rfl rfl
    · exact hkill3 ck3_103_137_181 rfl rfl rfl
    · exact hkill3 ck3_103_137_191 rfl rfl rfl
    · exact hkill3 ck3_103_137_193 rfl rfl rfl
    · exact hkill3 ck3_103_137_197 rfl rfl rfl
    · exact hkill3 ck3_103_137_199 rfl rfl rfl
    · exact hkill3 ck3_103_137_211 rfl rfl rfl
    · exact hkill3 ck3_103_137_223 rfl rfl rfl
    · exact hkill3 ck3_103_137_227 rfl rfl rfl
    · exact hkill3 ck3_103_137_229 rfl rfl rfl
  · have hp3_le : p3 ≤ 227 := by
      by_contra hgt
      have hb3 : 229 ≤ p3 := by
        have hne : p3 ≠ 228 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3757178880 * ((229 + 1) * (229 + 3) * (229 + 5) * (229 + 7)) ≤
          3822739219 * (229 * (229 + 2) * (229 + 4) * (229 + 6)) := by norm_num
      have hb4 : 229 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 229 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 229 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3757178880) (B := 3822739219)
        (x1 := 229) (x2 := 229 + 2) (x3 := 229 + 4) (x4 := 229 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((103 + 1) * (139 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (103 * 139 * p3 * p4 * p5 * p6) := by
        calc _ = 3757178880 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3822739219 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 227 ≤ 997))
      have hlt23 : 139 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 227) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 227) = [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_103_139_149 rfl rfl rfl
    · exact hkill3 ck3_103_139_151 rfl rfl rfl
    · exact hkill3 ck3_103_139_157 rfl rfl rfl
    · exact hkill3 ck3_103_139_163 rfl rfl rfl
    · exact hkill3 ck3_103_139_167 rfl rfl rfl
    · exact hkill3 ck3_103_139_173 rfl rfl rfl
    · exact hkill3 ck3_103_139_179 rfl rfl rfl
    · exact hkill3 ck3_103_139_181 rfl rfl rfl
    · exact hkill3 ck3_103_139_191 rfl rfl rfl
    · exact hkill3 ck3_103_139_193 rfl rfl rfl
    · exact hkill3 ck3_103_139_197 rfl rfl rfl
    · exact hkill3 ck3_103_139_199 rfl rfl rfl
    · exact hkill3 ck3_103_139_211 rfl rfl rfl
    · exact hkill3 ck3_103_139_223 rfl rfl rfl
    · exact hkill3 ck3_103_139_227 rfl rfl rfl
  · exact hkill2 ck_103_149 rfl rfl rfl
  · exact hkill2 ck_103_151 rfl rfl rfl
  · exact hkill2 ck_103_157 rfl rfl rfl
  · exact hkill2 ck_103_163 rfl rfl rfl
  · exact hkill2 ck_103_167 rfl rfl rfl
  · exact hkill2 ck_103_173 rfl rfl rfl
  · exact hkill2 ck_103_179 rfl rfl rfl
  · exact hkill2 ck_103_181 rfl rfl rfl
  · exact hkill2 ck_103_191 rfl rfl rfl
  · exact hkill2 ck_103_193 rfl rfl rfl
  · exact hkill2 ck_103_197 rfl rfl rfl
  · exact hkill2 ck_103_199 rfl rfl rfl

private lemma kill_p1_107 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 107 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 107 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (107 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (107 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 107 * p2 → A2 = 258048 * ((107 + 1) * (p2 + 1)) → B2 = 267007 * (107 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((107 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (107 * p2) * p3 * p4 * p5 * p6) = 4005105 * (107 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((107 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (107 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (107 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 107 * p2 * p3 → A3 = 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (107 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (107 * p2 * p3) * p4 * p5 * p6) = 4005105 * (107 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (107 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (107 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (108 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        267007 * (107 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 27869184) (B := 28569749)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (108 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 267007 * (107 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((107 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (107 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 27869184 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 28569749 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 997))
    have hlt12 : 107 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 107 x && Nat.ble x 193) = [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 109 ∨ p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 251 := by
      by_contra hgt
      have hb3 : 257 ≤ p3 := by
        have hnot : ∀ x, 252 ≤ x → x ≤ 256 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3065610240 * ((257 + 1) * (257 + 3) * (257 + 5) * (257 + 7)) ≤
          3114102641 * (257 * (257 + 2) * (257 + 4) * (257 + 6)) := by norm_num
      have hb4 : 257 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 257 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 257 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3065610240) (B := 3114102641)
        (x1 := 257) (x2 := 257 + 2) (x3 := 257 + 4) (x4 := 257 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((107 + 1) * (109 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (107 * 109 * p3 * p4 * p5 * p6) := by
        calc _ = 3065610240 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3114102641 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 251 ≤ 997))
      have hlt23 : 109 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 251) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 251) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 113 ∨ p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 ∨ p3 = 251 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_107_109_113 rfl rfl rfl
    · exact hkill3 ck3_107_109_127 rfl rfl rfl
    · exact hkill3 ck3_107_109_131 rfl rfl rfl
    · exact hkill3 ck3_107_109_137 rfl rfl rfl
    · exact hkill3 ck3_107_109_139 rfl rfl rfl
    · exact hkill3 ck3_107_109_149 rfl rfl rfl
    · exact hkill3 ck3_107_109_151 rfl rfl rfl
    · exact hkill3 ck3_107_109_157 rfl rfl rfl
    · exact hkill3 ck3_107_109_163 rfl rfl rfl
    · exact hkill3 ck3_107_109_167 rfl rfl rfl
    · exact hkill3 ck3_107_109_173 rfl rfl rfl
    · exact hkill3 ck3_107_109_179 rfl rfl rfl
    · exact hkill3 ck3_107_109_181 rfl rfl rfl
    · exact hkill3 ck3_107_109_191 rfl rfl rfl
    · exact hkill3 ck3_107_109_193 rfl rfl rfl
    · exact hkill3 ck3_107_109_197 rfl rfl rfl
    · exact hkill3 ck3_107_109_199 rfl rfl rfl
    · exact hkill3 ck3_107_109_211 rfl rfl rfl
    · exact hkill3 ck3_107_109_223 rfl rfl rfl
    · exact hkill3 ck3_107_109_227 rfl rfl rfl
    · exact hkill3 ck3_107_109_229 rfl rfl rfl
    · exact hkill3 ck3_107_109_233 rfl rfl rfl
    · exact hkill3 ck3_107_109_239 rfl rfl rfl
    · exact hkill3 ck3_107_109_241 rfl rfl rfl
    · exact hkill3 ck3_107_109_251 rfl rfl rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3177086976 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          3228381637 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3177086976) (B := 3228381637)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((107 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (107 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 3177086976 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3228381637 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 997))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 241) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_107_113_127 rfl rfl rfl
    · exact hkill3 ck3_107_113_131 rfl rfl rfl
    · exact hkill3 ck3_107_113_137 rfl rfl rfl
    · exact hkill3 ck3_107_113_139 rfl rfl rfl
    · exact hkill3 ck3_107_113_149 rfl rfl rfl
    · exact hkill3 ck3_107_113_151 rfl rfl rfl
    · exact hkill3 ck3_107_113_157 rfl rfl rfl
    · exact hkill3 ck3_107_113_163 rfl rfl rfl
    · exact hkill3 ck3_107_113_167 rfl rfl rfl
    · exact hkill3 ck3_107_113_173 rfl rfl rfl
    · exact hkill3 ck3_107_113_179 rfl rfl rfl
    · exact hkill3 ck3_107_113_181 rfl rfl rfl
    · exact hkill3 ck3_107_113_191 rfl rfl rfl
    · exact hkill3 ck3_107_113_193 rfl rfl rfl
    · exact hkill3 ck3_107_113_197 rfl rfl rfl
    · exact hkill3 ck3_107_113_199 rfl rfl rfl
    · exact hkill3 ck3_107_113_211 rfl rfl rfl
    · exact hkill3 ck3_107_113_223 rfl rfl rfl
    · exact hkill3 ck3_107_113_227 rfl rfl rfl
    · exact hkill3 ck3_107_113_229 rfl rfl rfl
    · exact hkill3 ck3_107_113_233 rfl rfl rfl
    · exact hkill3 ck3_107_113_239 rfl rfl rfl
    · exact hkill3 ck3_107_113_241 rfl rfl rfl
  · have hp3_le : p3 ≤ 229 := by
      by_contra hgt
      have hb3 : 233 ≤ p3 := by
        have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3567255552 * ((233 + 1) * (233 + 3) * (233 + 5) * (233 + 7)) ≤
          3628358123 * (233 * (233 + 2) * (233 + 4) * (233 + 6)) := by norm_num
      have hb4 : 233 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 233 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 233 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3567255552) (B := 3628358123)
        (x1 := 233) (x2 := 233 + 2) (x3 := 233 + 4) (x4 := 233 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((107 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (107 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3567255552 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3628358123 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 229 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 229) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 229) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_107_127_131 rfl rfl rfl
    · exact hkill3 ck3_107_127_137 rfl rfl rfl
    · exact hkill3 ck3_107_127_139 rfl rfl rfl
    · exact hkill3 ck3_107_127_149 rfl rfl rfl
    · exact hkill3 ck3_107_127_151 rfl rfl rfl
    · exact hkill3 ck3_107_127_157 rfl rfl rfl
    · exact hkill3 ck3_107_127_163 rfl rfl rfl
    · exact hkill3 ck3_107_127_167 rfl rfl rfl
    · exact hkill3 ck3_107_127_173 rfl rfl rfl
    · exact hkill3 ck3_107_127_179 rfl rfl rfl
    · exact hkill3 ck3_107_127_181 rfl rfl rfl
    · exact hkill3 ck3_107_127_191 rfl rfl rfl
    · exact hkill3 ck3_107_127_193 rfl rfl rfl
    · exact hkill3 ck3_107_127_197 rfl rfl rfl
    · exact hkill3 ck3_107_127_199 rfl rfl rfl
    · exact hkill3 ck3_107_127_211 rfl rfl rfl
    · exact hkill3 ck3_107_127_223 rfl rfl rfl
    · exact hkill3 ck3_107_127_227 rfl rfl rfl
    · exact hkill3 ck3_107_127_229 rfl rfl rfl
  · have hp3_le : p3 ≤ 227 := by
      by_contra hgt
      have hb3 : 229 ≤ p3 := by
        have hne : p3 ≠ 228 := fun h => by subst h; norm_num at hp3_p
        exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
      have hac : 3678732288 * ((229 + 1) * (229 + 3) * (229 + 5) * (229 + 7)) ≤
          3742637119 * (229 * (229 + 2) * (229 + 4) * (229 + 6)) := by norm_num
      have hb4 : 229 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 229 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 229 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3678732288) (B := 3742637119)
        (x1 := 229) (x2 := 229 + 2) (x3 := 229 + 4) (x4 := 229 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((107 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (107 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3678732288 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3742637119 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 227 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 227) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 227) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_107_131_137 rfl rfl rfl
    · exact hkill3 ck3_107_131_139 rfl rfl rfl
    · exact hkill3 ck3_107_131_149 rfl rfl rfl
    · exact hkill3 ck3_107_131_151 rfl rfl rfl
    · exact hkill3 ck3_107_131_157 rfl rfl rfl
    · exact hkill3 ck3_107_131_163 rfl rfl rfl
    · exact hkill3 ck3_107_131_167 rfl rfl rfl
    · exact hkill3 ck3_107_131_173 rfl rfl rfl
    · exact hkill3 ck3_107_131_179 rfl rfl rfl
    · exact hkill3 ck3_107_131_181 rfl rfl rfl
    · exact hkill3 ck3_107_131_191 rfl rfl rfl
    · exact hkill3 ck3_107_131_193 rfl rfl rfl
    · exact hkill3 ck3_107_131_197 rfl rfl rfl
    · exact hkill3 ck3_107_131_199 rfl rfl rfl
    · exact hkill3 ck3_107_131_211 rfl rfl rfl
    · exact hkill3 ck3_107_131_223 rfl rfl rfl
    · exact hkill3 ck3_107_131_227 rfl rfl rfl
  · have hp3_le : p3 ≤ 223 := by
      by_contra hgt
      have hb3 : 227 ≤ p3 := by
        have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3845947392 * ((227 + 1) * (227 + 3) * (227 + 5) * (227 + 7)) ≤
          3914055613 * (227 * (227 + 2) * (227 + 4) * (227 + 6)) := by norm_num
      have hb4 : 227 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 227 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 227 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3845947392) (B := 3914055613)
        (x1 := 227) (x2 := 227 + 2) (x3 := 227 + 4) (x4 := 227 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((107 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (107 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3845947392 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3914055613 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 223 ≤ 997))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 223) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 223) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkill3 ck3_107_137_139 rfl rfl rfl
    · exact hkill3 ck3_107_137_149 rfl rfl rfl
    · exact hkill3 ck3_107_137_151 rfl rfl rfl
    · exact hkill3 ck3_107_137_157 rfl rfl rfl
    · exact hkill3 ck3_107_137_163 rfl rfl rfl
    · exact hkill3 ck3_107_137_167 rfl rfl rfl
    · exact hkill3 ck3_107_137_173 rfl rfl rfl
    · exact hkill3 ck3_107_137_179 rfl rfl rfl
    · exact hkill3 ck3_107_137_181 rfl rfl rfl
    · exact hkill3 ck3_107_137_191 rfl rfl rfl
    · exact hkill3 ck3_107_137_193 rfl rfl rfl
    · exact hkill3 ck3_107_137_197 rfl rfl rfl
    · exact hkill3 ck3_107_137_199 rfl rfl rfl
    · exact hkill3 ck3_107_137_211 rfl rfl rfl
    · exact hkill3 ck3_107_137_223 rfl rfl rfl
  · exact hkill2 ck_107_139 rfl rfl rfl
  · exact hkill2 ck_107_149 rfl rfl rfl
  · exact hkill2 ck_107_151 rfl rfl rfl
  · exact hkill2 ck_107_157 rfl rfl rfl
  · exact hkill2 ck_107_163 rfl rfl rfl
  · exact hkill2 ck_107_167 rfl rfl rfl
  · exact hkill2 ck_107_173 rfl rfl rfl
  · exact hkill2 ck_107_179 rfl rfl rfl
  · exact hkill2 ck_107_181 rfl rfl rfl
  · exact hkill2 ck_107_191 rfl rfl rfl
  · exact hkill2 ck_107_193 rfl rfl rfl

private lemma kill_p1_109 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 109 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 109 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (109 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (109 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 109 * p2 → A2 = 258048 * ((109 + 1) * (p2 + 1)) → B2 = 267007 * (109 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((109 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (109 * p2) * p3 * p4 * p5 * p6) = 4005105 * (109 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((109 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (109 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (109 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 109 * p2 * p3 → A3 = 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (109 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (109 * p2 * p3) * p4 * p5 * p6) = 4005105 * (109 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (109 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (109 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (110 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        267007 * (109 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 28385280) (B := 29103763)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (110 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 267007 * (109 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((109 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (109 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 28385280 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 29103763 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 997))
    have hlt12 : 109 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 109 x && Nat.ble x 193) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 113 ∨ p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 241 := by
      by_contra hgt
      have hb3 : 251 ≤ p3 := by
        have hnot : ∀ x, 242 ≤ x → x ≤ 250 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3235921920 * ((251 + 1) * (251 + 3) * (251 + 5) * (251 + 7)) ≤
          3288725219 * (251 * (251 + 2) * (251 + 4) * (251 + 6)) := by norm_num
      have hb4 : 251 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 251 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 251 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3235921920) (B := 3288725219)
        (x1 := 251) (x2 := 251 + 2) (x3 := 251 + 4) (x4 := 251 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((109 + 1) * (113 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (109 * 113 * p3 * p4 * p5 * p6) := by
        calc _ = 3235921920 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3288725219 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 241 ≤ 997))
      have hlt23 : 113 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 241) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 241) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 127 ∨ p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 ∨ p3 = 233 ∨ p3 = 239 ∨ p3 = 241 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hp3_le : p3 ≤ 229 := by
      by_contra hgt
      have hb3 : 233 ≤ p3 := by
        have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3633315840 * ((233 + 1) * (233 + 3) * (233 + 5) * (233 + 7)) ≤
          3696177901 * (233 * (233 + 2) * (233 + 4) * (233 + 6)) := by norm_num
      have hb4 : 233 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 233 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 233 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3633315840) (B := 3696177901)
        (x1 := 233) (x2 := 233 + 2) (x3 := 233 + 4) (x4 := 233 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((109 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (109 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3633315840 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3696177901 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 229 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 229) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 229) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 ∨ p3 = 227 ∨ p3 = 229 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hp3_le : p3 ≤ 223 := by
      by_contra hgt
      have hb3 : 227 ≤ p3 := by
        have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3746856960 * ((227 + 1) * (227 + 3) * (227 + 5) * (227 + 7)) ≤
          3812592953 * (227 * (227 + 2) * (227 + 4) * (227 + 6)) := by norm_num
      have hb4 : 227 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 227 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 227 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3746856960) (B := 3812592953)
        (x1 := 227) (x2 := 227 + 2) (x3 := 227 + 4) (x4 := 227 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((109 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (109 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3746856960 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3812592953 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 223 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 223) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 223) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3917168640 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3987215531 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3917168640) (B := 3987215531)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((109 + 1) * (137 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (109 * 137 * p3 * p4 * p5 * p6) := by
        calc _ = 3917168640 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3987215531 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 997))
      have hlt23 : 137 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 211) = [139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact hkill2 ck_109_139 rfl rfl rfl
  · exact hkill2 ck_109_149 rfl rfl rfl
  · exact hkill2 ck_109_151 rfl rfl rfl
  · exact hkill2 ck_109_157 rfl rfl rfl
  · exact hkill2 ck_109_163 rfl rfl rfl
  · exact hkill2 ck_109_167 rfl rfl rfl
  · exact hkill2 ck_109_173 rfl rfl rfl
  · exact hkill2 ck_109_179 rfl rfl rfl
  · exact hkill2 ck_109_181 rfl rfl rfl
  · exact hkill2 ck_109_191 rfl rfl rfl
  · exact hkill2 ck_109_193 rfl rfl rfl

private lemma kill_p1_113 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 113 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 113 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (113 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (113 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 113 * p2 → A2 = 258048 * ((113 + 1) * (p2 + 1)) → B2 = 267007 * (113 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((113 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (113 * p2) * p3 * p4 * p5 * p6) = 4005105 * (113 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((113 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (113 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (113 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hkill3 : ∀ {pp3 A3 B3 : ℕ},
      checkP3_body pp3 A3 B3 (primesAll.filter (fun y => Nat.blt p3 y)) = true →
      pp3 = 113 * p2 * p3 → A3 = 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1)) → B3 = 267007 * (113 * p2 * p3) → False := by
    intro pp3 A3 B3 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA3 : 2 ≤ 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    exact checkP3_body_sound hok (Nat.mul_pos (Nat.mul_pos (by norm_num) hp2_p.pos) hp3_p.pos) hA3
      (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp4_p hp5_p hp4_lo hp4_hi hp5_lo hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (113 * p2 * p3) * p4 * p5 * p6) = 4005105 * (113 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1)) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (113 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (113 * p2 * p3) * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 193 := by
    by_contra hgt
    have hb2 : 197 ≤ p2 := by
      have hnot : ∀ x, 194 ≤ x → x ≤ 196 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (114 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) ≤
        267007 * (113 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := by norm_num
    have hb3 : 197 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 197 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 197 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 197 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 29417472) (B := 30171791)
      (x1 := 197) (x2 := 197 + 2) (x3 := 197 + 4) (x4 := 197 + 6) (x5 := 197 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (114 * (197 + 1) * (197 + 3) * (197 + 5) * (197 + 7) * (197 + 9)) := by ring
            _ ≤ 267007 * (113 * 197 * (197 + 2) * (197 + 4) * (197 + 6) * (197 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((113 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (113 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 29417472 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 30171791 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 193 ≤ 997))
    have hlt12 : 113 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 193) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 113 x && Nat.ble x 193) = [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hp3_le : p3 ≤ 223 := by
      by_contra hgt
      have hb3 : 227 ≤ p3 := by
        have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3765436416 * ((227 + 1) * (227 + 3) * (227 + 5) * (227 + 7)) ≤
          3831817457 * (227 * (227 + 2) * (227 + 4) * (227 + 6)) := by norm_num
      have hb4 : 227 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 227 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 227 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3765436416) (B := 3831817457)
        (x1 := 227) (x2 := 227 + 2) (x3 := 227 + 4) (x4 := 227 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((113 + 1) * (127 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (113 * 127 * p3 * p4 * p5 * p6) := by
        calc _ = 3765436416 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3831817457 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 223 ≤ 997))
      have hlt23 : 127 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 223) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 223) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 131 ∨ p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 ∨ p3 = 223 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · have hp3_le : p3 ≤ 211 := by
      by_contra hgt
      have hb3 : 223 ≤ p3 := by
        have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
      have hac : 3883106304 * ((223 + 1) * (223 + 3) * (223 + 5) * (223 + 7)) ≤
          3952504621 * (223 * (223 + 2) * (223 + 4) * (223 + 6)) := by norm_num
      have hb4 : 223 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
      have hb5 : 223 + 4 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
      have hb6 : 223 + 6 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
      have hm := abund_mono_4 (A := 3883106304) (B := 3952504621)
        (x1 := 223) (x2 := 223 + 2) (x3 := 223 + 4) (x4 := 223 + 6)
        (y1 := p3) (y2 := p4) (y3 := p5) (y4 := p6)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb3 hb4 hb5 hb6 hac
      have hle_d : 258048 * ((113 + 1) * (131 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
          267007 * (113 * 131 * p3 * p4 * p5 * p6) := by
        calc _ = 3883106304 * ((p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
          _ ≤ 3952504621 * (p3 * p4 * p5 * p6) := hm
          _ = _ := by ring
      rw [hdio] at hle_d
      exact Nat.not_succ_le_self _ hle_d
    have hp3_in : p3 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
      have hm := mem_primesAll hp3_p hp3_lo (le_trans hp3_le (by norm_num : 211 ≤ 997))
      have hlt23 : 131 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp3_ge
      have hf : p3 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 211) :=
        List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt23, hp3_le⟩⟩
      have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 211) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
      rwa [heq] at hf
    have hp3_eqs : p3 = 137 ∨ p3 = 139 ∨ p3 = 149 ∨ p3 = 151 ∨ p3 = 157 ∨ p3 = 163 ∨ p3 = 167 ∨ p3 = 173 ∨ p3 = 179 ∨ p3 = 181 ∨ p3 = 191 ∨ p3 = 193 ∨ p3 = 197 ∨ p3 = 199 ∨ p3 = 211 := by simpa using hp3_in
    rcases hp3_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact hkill2 ck_113_137 rfl rfl rfl
  · exact hkill2 ck_113_139 rfl rfl rfl
  · exact hkill2 ck_113_149 rfl rfl rfl
  · exact hkill2 ck_113_151 rfl rfl rfl
  · exact hkill2 ck_113_157 rfl rfl rfl
  · exact hkill2 ck_113_163 rfl rfl rfl
  · exact hkill2 ck_113_167 rfl rfl rfl
  · exact hkill2 ck_113_173 rfl rfl rfl
  · exact hkill2 ck_113_179 rfl rfl rfl
  · exact hkill2 ck_113_181 rfl rfl rfl
  · exact hkill2 ck_113_191 rfl rfl rfl
  · exact hkill2 ck_113_193 rfl rfl rfl

private lemma kill_p1_127 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 127 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 127 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (127 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (127 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 127 * p2 → A2 = 258048 * ((127 + 1) * (p2 + 1)) → B2 = 267007 * (127 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((127 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (127 * p2) * p3 * p4 * p5 * p6) = 4005105 * (127 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((127 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (127 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (127 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 181 := by
    by_contra hgt
    have hb2 : 191 ≤ p2 := by
      have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (128 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) ≤
        267007 * (127 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := by norm_num
    have hb3 : 191 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 191 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 191 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 191 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 33030144) (B := 33909889)
      (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6) (x5 := 191 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (128 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) := by ring
            _ ≤ 267007 * (127 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((127 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (127 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 33030144 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 33909889 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 181 ≤ 997))
    have hlt12 : 127 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 181) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 127 x && Nat.ble x 181) = [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_127_131 rfl rfl rfl
  · exact hkill2 ck_127_137 rfl rfl rfl
  · exact hkill2 ck_127_139 rfl rfl rfl
  · exact hkill2 ck_127_149 rfl rfl rfl
  · exact hkill2 ck_127_151 rfl rfl rfl
  · exact hkill2 ck_127_157 rfl rfl rfl
  · exact hkill2 ck_127_163 rfl rfl rfl
  · exact hkill2 ck_127_167 rfl rfl rfl
  · exact hkill2 ck_127_173 rfl rfl rfl
  · exact hkill2 ck_127_179 rfl rfl rfl
  · exact hkill2 ck_127_181 rfl rfl rfl

private lemma kill_p1_131 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 131 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 131 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (131 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (131 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 131 * p2 → A2 = 258048 * ((131 + 1) * (p2 + 1)) → B2 = 267007 * (131 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((131 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (131 * p2) * p3 * p4 * p5 * p6) = 4005105 * (131 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((131 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (131 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (131 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 181 := by
    by_contra hgt
    have hb2 : 191 ≤ p2 := by
      have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (132 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) ≤
        267007 * (131 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := by norm_num
    have hb3 : 191 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 191 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 191 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 191 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 34062336) (B := 34977917)
      (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6) (x5 := 191 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (132 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) := by ring
            _ ≤ 267007 * (131 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((131 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (131 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 34062336 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 34977917 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 181 ≤ 997))
    have hlt12 : 131 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 181) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 131 x && Nat.ble x 181) = [137, 139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_131_137 rfl rfl rfl
  · exact hkill2 ck_131_139 rfl rfl rfl
  · exact hkill2 ck_131_149 rfl rfl rfl
  · exact hkill2 ck_131_151 rfl rfl rfl
  · exact hkill2 ck_131_157 rfl rfl rfl
  · exact hkill2 ck_131_163 rfl rfl rfl
  · exact hkill2 ck_131_167 rfl rfl rfl
  · exact hkill2 ck_131_173 rfl rfl rfl
  · exact hkill2 ck_131_179 rfl rfl rfl
  · exact hkill2 ck_131_181 rfl rfl rfl

private lemma kill_p1_137 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 137 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 137 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (137 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (137 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 137 * p2 → A2 = 258048 * ((137 + 1) * (p2 + 1)) → B2 = 267007 * (137 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((137 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (137 * p2) * p3 * p4 * p5 * p6) = 4005105 * (137 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((137 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (137 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (137 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 181 := by
    by_contra hgt
    have hb2 : 191 ≤ p2 := by
      have hnot : ∀ x, 182 ≤ x → x ≤ 190 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (138 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) ≤
        267007 * (137 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := by norm_num
    have hb3 : 191 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 191 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 191 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 191 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 35610624) (B := 36579959)
      (x1 := 191) (x2 := 191 + 2) (x3 := 191 + 4) (x4 := 191 + 6) (x5 := 191 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (138 * (191 + 1) * (191 + 3) * (191 + 5) * (191 + 7) * (191 + 9)) := by ring
            _ ≤ 267007 * (137 * 191 * (191 + 2) * (191 + 4) * (191 + 6) * (191 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((137 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (137 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 35610624 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 36579959 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [139, 149, 151, 157, 163, 167, 173, 179, 181] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 181 ≤ 997))
    have hlt12 : 137 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 181) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 137 x && Nat.ble x 181) = [139, 149, 151, 157, 163, 167, 173, 179, 181] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_137_139 rfl rfl rfl
  · exact hkill2 ck_137_149 rfl rfl rfl
  · exact hkill2 ck_137_151 rfl rfl rfl
  · exact hkill2 ck_137_157 rfl rfl rfl
  · exact hkill2 ck_137_163 rfl rfl rfl
  · exact hkill2 ck_137_167 rfl rfl rfl
  · exact hkill2 ck_137_173 rfl rfl rfl
  · exact hkill2 ck_137_179 rfl rfl rfl
  · exact hkill2 ck_137_181 rfl rfl rfl

private lemma kill_p1_139 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 139 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 139 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (139 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (139 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 139 * p2 → A2 = 258048 * ((139 + 1) * (p2 + 1)) → B2 = 267007 * (139 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((139 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (139 * p2) * p3 * p4 * p5 * p6) = 4005105 * (139 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((139 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (139 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (139 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 179 := by
    by_contra hgt
    have hb2 : 181 ≤ p2 := by
      have hne : p2 ≠ 180 := fun h => by subst h; norm_num at hp2_p
      exact Nat.lt_of_le_of_ne (Nat.lt_of_not_ge hgt) (Ne.symm hne)
    have hac : 258048 * (140 * (181 + 1) * (181 + 3) * (181 + 5) * (181 + 7) * (181 + 9)) ≤
        267007 * (139 * 181 * (181 + 2) * (181 + 4) * (181 + 6) * (181 + 8)) := by norm_num
    have hb3 : 181 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 181 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 181 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 181 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 36126720) (B := 37113973)
      (x1 := 181) (x2 := 181 + 2) (x3 := 181 + 4) (x4 := 181 + 6) (x5 := 181 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (140 * (181 + 1) * (181 + 3) * (181 + 5) * (181 + 7) * (181 + 9)) := by ring
            _ ≤ 267007 * (139 * 181 * (181 + 2) * (181 + 4) * (181 + 6) * (181 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((139 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (139 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 36126720 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 37113973 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [149, 151, 157, 163, 167, 173, 179] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 179 ≤ 997))
    have hlt12 : 139 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 179) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 139 x && Nat.ble x 179) = [149, 151, 157, 163, 167, 173, 179] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_139_149 rfl rfl rfl
  · exact hkill2 ck_139_151 rfl rfl rfl
  · exact hkill2 ck_139_157 rfl rfl rfl
  · exact hkill2 ck_139_163 rfl rfl rfl
  · exact hkill2 ck_139_167 rfl rfl rfl
  · exact hkill2 ck_139_173 rfl rfl rfl
  · exact hkill2 ck_139_179 rfl rfl rfl

private lemma kill_p1_149 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 149 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 149 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (149 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (149 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 149 * p2 → A2 = 258048 * ((149 + 1) * (p2 + 1)) → B2 = 267007 * (149 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((149 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (149 * p2) * p3 * p4 * p5 * p6) = 4005105 * (149 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((149 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (149 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (149 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 173 := by
    by_contra hgt
    have hb2 : 179 ≤ p2 := by
      have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (150 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) ≤
        267007 * (149 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := by norm_num
    have hb3 : 179 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 179 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 179 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 179 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 38707200) (B := 39784043)
      (x1 := 179) (x2 := 179 + 2) (x3 := 179 + 4) (x4 := 179 + 6) (x5 := 179 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (150 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) := by ring
            _ ≤ 267007 * (149 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((149 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (149 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 38707200 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 39784043 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [151, 157, 163, 167, 173] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 173 ≤ 997))
    have hlt12 : 149 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 173) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 149 x && Nat.ble x 173) = [151, 157, 163, 167, 173] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl
  · exact hkill2 ck_149_151 rfl rfl rfl
  · exact hkill2 ck_149_157 rfl rfl rfl
  · exact hkill2 ck_149_163 rfl rfl rfl
  · exact hkill2 ck_149_167 rfl rfl rfl
  · exact hkill2 ck_149_173 rfl rfl rfl

private lemma kill_p1_151 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 151 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 151 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (151 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (151 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 151 * p2 → A2 = 258048 * ((151 + 1) * (p2 + 1)) → B2 = 267007 * (151 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((151 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (151 * p2) * p3 * p4 * p5 * p6) = 4005105 * (151 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((151 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (151 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (151 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 173 := by
    by_contra hgt
    have hb2 : 179 ≤ p2 := by
      have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (152 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) ≤
        267007 * (151 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := by norm_num
    have hb3 : 179 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 179 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 179 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 179 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 39223296) (B := 40318057)
      (x1 := 179) (x2 := 179 + 2) (x3 := 179 + 4) (x4 := 179 + 6) (x5 := 179 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (152 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) := by ring
            _ ≤ 267007 * (151 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((151 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (151 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 39223296 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 40318057 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [157, 163, 167, 173] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 173 ≤ 997))
    have hlt12 : 151 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 173) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 151 x && Nat.ble x 173) = [157, 163, 167, 173] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl | rfl
  · exact hkill2 ck_151_157 rfl rfl rfl
  · exact hkill2 ck_151_163 rfl rfl rfl
  · exact hkill2 ck_151_167 rfl rfl rfl
  · exact hkill2 ck_151_173 rfl rfl rfl

private lemma kill_p1_157 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 157 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 157 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (157 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (157 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 157 * p2 → A2 = 258048 * ((157 + 1) * (p2 + 1)) → B2 = 267007 * (157 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((157 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (157 * p2) * p3 * p4 * p5 * p6) = 4005105 * (157 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((157 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (157 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (157 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 173 := by
    by_contra hgt
    have hb2 : 179 ≤ p2 := by
      have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (158 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) ≤
        267007 * (157 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := by norm_num
    have hb3 : 179 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 179 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 179 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 179 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 40771584) (B := 41920099)
      (x1 := 179) (x2 := 179 + 2) (x3 := 179 + 4) (x4 := 179 + 6) (x5 := 179 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (158 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) := by ring
            _ ≤ 267007 * (157 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((157 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (157 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 40771584 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 41920099 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [163, 167, 173] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 173 ≤ 997))
    have hlt12 : 157 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 173) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 157 x && Nat.ble x 173) = [163, 167, 173] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 163 ∨ p2 = 167 ∨ p2 = 173 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl | rfl
  · exact hkill2 ck_157_163 rfl rfl rfl
  · exact hkill2 ck_157_167 rfl rfl rfl
  · exact hkill2 ck_157_173 rfl rfl rfl

private lemma kill_p1_163 {p2 p3 p4 p5 p6 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_ge : 163 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3) (hp4_ge : p3 + 2 ≤ p4)
    (hp5_ge : p4 + 2 ≤ p5) (hp6_ge : p5 + 2 ≤ p6)
    (hp2_lo : 97 ≤ p2) (hp3_lo : 97 ≤ p3) (hp3_hi : p3 ≤ 997)
    (hp4_lo : 97 ≤ p4) (hp4_hi : p4 ≤ 997) (hp5_lo : 97 ≤ p5)
    (hvol : 163 * p2 * p3 * p4 * p5 * p6 < 249681344184485)
    (hnvol : 4005105 * (163 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21)
    (hdio : 258048 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (163 * p2 * p3 * p4 * p5 * p6) + 1) : False := by
  have hkill2 : ∀ {pp2 A2 B2 : ℕ},
      checkP2_body pp2 A2 B2 (primesAll.filter (fun y => Nat.blt p2 y)) = true →
      pp2 = 163 * p2 → A2 = 258048 * ((163 + 1) * (p2 + 1)) → B2 = 267007 * (163 * p2) → False := by
    intro pp2 A2 B2 hok hpp hA hB
    subst hpp; subst hA; subst hB
    have hA2 : 2 ≤ 258048 * ((163 + 1) * (p2 + 1)) :=
      le_trans (by norm_num : 2 ≤ 258048) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact checkP2_body_sound hok (Nat.mul_pos (by norm_num) hp2_p.pos) hA2 (primesAll_sorted.filter _)
      (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (by omega)⟩)
      hp3_p hp4_p hp5_p hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hp4_ge hp5_ge hp6_ge
      (by convert hvol using 1)
      (by calc 15 * (267007 * (163 * p2) * p3 * p4 * p5 * p6) = 4005105 * (163 * p2 * p3 * p4 * p5 * p6) := by ring
            _ < 10 ^ 21 := hnvol)
      (by calc 258048 * ((163 + 1) * (p2 + 1)) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)
              = 258048 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
            _ = 267007 * (163 * p2 * p3 * p4 * p5 * p6) + 1 := hdio
            _ = 267007 * (163 * p2) * p3 * p4 * p5 * p6 + 1 := by ring)
  have hp2_le : p2 ≤ 173 := by
    by_contra hgt
    have hb2 : 179 ≤ p2 := by
      have hnot : ∀ x, 174 ≤ x → x ≤ 178 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hac : 258048 * (164 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) ≤
        267007 * (163 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := by norm_num
    have hb3 : 179 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hb2 2) hp3_ge
    have hb4 : 179 + 4 ≤ p4 := le_trans (Nat.add_le_add_right hb3 2) hp4_ge
    have hb5 : 179 + 6 ≤ p5 := le_trans (Nat.add_le_add_right hb4 2) hp5_ge
    have hb6 : 179 + 8 ≤ p6 := le_trans (Nat.add_le_add_right hb5 2) hp6_ge
    have hm := abund_mono_5 (A := 42319872) (B := 43522141)
      (x1 := 179) (x2 := 179 + 2) (x3 := 179 + 4) (x4 := 179 + 6) (x5 := 179 + 8)
      (y1 := p2) (y2 := p3) (y3 := p4) (y4 := p5) (y5 := p6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hb2 hb3 hb4 hb5 hb6
      (by calc _ = 258048 * (164 * (179 + 1) * (179 + 3) * (179 + 5) * (179 + 7) * (179 + 9)) := by ring
            _ ≤ 267007 * (163 * 179 * (179 + 2) * (179 + 4) * (179 + 6) * (179 + 8)) := hac
            _ = _ := by ring)
    have hle_d : 258048 * ((163 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        267007 * (163 * p2 * p3 * p4 * p5 * p6) := by
      calc _ = 42319872 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
        _ ≤ 43522141 * (p2 * p3 * p4 * p5 * p6) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  have hp2_in : p2 ∈ [167, 173] := by
    have hm := mem_primesAll hp2_p hp2_lo (le_trans hp2_le (by norm_num : 173 ≤ 997))
    have hlt12 : 163 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
    have hf : p2 ∈ primesAll.filter (fun x => Nat.blt 163 x && Nat.ble x 173) :=
      List.mem_filter.mpr ⟨hm, by simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; exact ⟨hlt12, hp2_le⟩⟩
    have heq : primesAll.filter (fun x => Nat.blt 163 x && Nat.ble x 173) = [167, 173] := by rfl
    rwa [heq] at hf
  have hp2_eqs : p2 = 167 ∨ p2 = 173 := by simpa using hp2_in
  rcases hp2_eqs with rfl | rfl
  · exact hkill2 ck_163_167 rfl rfl rfl
  · exact hkill2 ck_163_173 rfl rfl rfl

end OMA.P_E470_Full_k6_47

open Finset ArithmeticFunction OMA.P_E470_Full_k6_47 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hx5p : x5p = 23 := h5p.symm; have hx6p : x6p = 47 := h6p.symm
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
  set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (47, 1)] ++
    [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6)]).map
    fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    have hab : n.Abundant := hweird.1
    rw [h0, Nat.Abundant] at hab; simp at hab)
  have hn_eq : n = 85215 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp1_min : 97 ≤ p1 := by
    have hnot : ∀ x, 91 ≤ x → x ≤ 96 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1_p
  have hp2_min : 101 ≤ p2 := by
    have hnot : ∀ x, 99 ≤ x → x ≤ 100 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2_p
  have hp3_min : 103 ≤ p3 := by
    omega
  have hp4_min : 107 ≤ p4 := by
    have hnot : ∀ x, 105 ≤ x → x ≤ 106 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
  have hp5_min : 109 ≤ p5 := by
    omega
  have hp_last_p : Nat.Prime 47 := by norm_num
  have hcp := @coprime_primes
  have hc_p1 : Nat.Coprime (85215 * 47 ^ 1) p1 :=
    (coprime_pref5 p1 hp1_p (by omega)).mul_left ((hcp hp_last_p hp1_p (by omega)).pow_left 1)
  have hc_p2 : Nat.Coprime (85215 * 47 ^ 1 * p1 ^ a1) p2 :=
    ((coprime_pref5 p2 hp2_p (by omega)).mul_left ((hcp hp_last_p hp2_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp2_p (by omega)).pow_left a1)
  have hc_p3 : Nat.Coprime (85215 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2) p3 :=
    (((coprime_pref5 p3 hp3_p (by omega)).mul_left ((hcp hp_last_p hp3_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp3_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp3_p (by omega)).pow_left a2)
  have hc_p4 : Nat.Coprime (85215 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) p4 :=
    ((((coprime_pref5 p4 hp4_p (by omega)).mul_left ((hcp hp_last_p hp4_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp4_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp4_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp4_p (by omega)).pow_left a3)
  have hc_p5 : Nat.Coprime (85215 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) p5 :=
    (((((coprime_pref5 p5 hp5_p (by omega)).mul_left ((hcp hp_last_p hp5_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp5_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp5_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp5_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp5_p (by omega)).pow_left a4)
  have hc_p6 : Nat.Coprime (85215 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) p6 :=
    ((((((coprime_pref5 p6 hp6_p (by omega)).mul_left ((hcp hp_last_p hp6_p (by omega)).pow_left 1)).mul_left
      ((hcp hp1_p hp6_p (by omega)).pow_left a1)).mul_left ((hcp hp2_p hp6_p (by omega)).pow_left a2)).mul_left
      ((hcp hp3_p hp6_p (by omega)).pow_left a3)).mul_left ((hcp hp4_p hp6_p (by omega)).pow_left a4)).mul_left
      ((hcp hp5_p hp6_p (by omega)).pow_left a5)
  have hsig_n : sigma 1 n =
      161280 * sigma 1 (47 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
    rw [hn_eq,
      sigma_mul_cop (hc_p6.pow_right a6),
      sigma_mul_cop (hc_p5.pow_right a5),
      sigma_mul_cop (hc_p4.pow_right a4),
      sigma_mul_cop (hc_p3.pow_right a3),
      sigma_mul_cop (hc_p2.pow_right a2),
      sigma_mul_cop (hc_p1.pow_right a1),
      sigma_mul_cop ((coprime_pref5 47 hp_last_p (by norm_num)).pow_right 1),
      sigma_pref5]
  have habund : 2 * n < sigma 1 n := by
    have h1 := sigma_one_eq_sum_proper_add n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have he30 : sigma 1 n = 2 * n + 30 := by
    have hodd_pow : ∀ p a, Odd p → (p ^ a) % 2 = 1 := fun p a ho => by
      rw [← Nat.odd_iff]; exact ho.pow
    have h15 : 15 ∣ n := by
      rw [hn_eq]; exact ⟨5681 * 47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6, by ring⟩
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h3 := hodd_pow p1 a1 hp1_odd; have h4 := hodd_pow p2 a2 hp2_odd
      have h5 := hodd_pow p3 a3 hp3_odd; have h6 := hodd_pow p4 a4 hp4_odd
      have h7 := hodd_pow p5 a5 hp5_odd; have h8 := hodd_pow p6 a6 hp6_odd
      simp [Nat.mul_mod, h3, h4, h5, h6, h7, h8]
    have h60 : 60 ∣ sigma 1 n := by
      rw [hsig_n]; exact ⟨2688 * sigma 1 (47 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6), by ring⟩
    have h2n_mod : (2 * n) % 60 = 30 := by obtain ⟨k, hk⟩ := h15; omega
    have hsig_mod : (sigma 1 n) % 60 = 0 := Nat.mod_eq_zero_of_dvd h60
    by_contra hne30
    have hex_ge : 50 ≤ sigma 1 n - 2 * n := by omega
    have hpow_ge : ∀ p a : ℕ, p.Prime → 1 ≤ a → p ≤ p ^ a := fun p a hp ha => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hprod_le_n : 85215 * 47 * p1 * p2 * p3 * p4 * p5 * p6 ≤ n := by
      rw [hn_eq]
      have hl := hpow_ge 47 1 hp_last_p le_rfl
      have h1 := hpow_ge p1 a1 hp1_p ha1; have h2 := hpow_ge p2 a2 hp2_p ha2
      have h3 := hpow_ge p3 a3 hp3_p ha3; have h4 := hpow_ge p4 a4 hp4_p ha4
      have h5 := hpow_ge p5 a5 hp5_p ha5; have h6 := hpow_ge p6 a6 hp6_p ha6
      gcongr
    have hQ_le : p1 * p2 * p3 * p4 * p5 * p6 ≤ 249681344184484 := by
      have : 4005105 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        calc 4005105 * (p1 * p2 * p3 * p4 * p5 * p6) = 85215 * 47 * p1 * p2 * p3 * p4 * p5 * p6 := by norm_num; ring
          _ ≤ n := hprod_le_n
      omega
    have hsig_ub : 85265 * sigma 1 n ≤ 322560 * n := by
      have rl := sigma_prime_pow_lt_q 47 47 1 hp_last_p (by norm_num) le_rfl
      have r1 := sigma_prime_pow_lt_q p1 97 a1 hp1_p (by norm_num) hp1_min
      have r2 := sigma_prime_pow_lt_q p2 97 a2 hp2_p (by norm_num) (by omega)
      have r3 := sigma_prime_pow_lt_q p3 97 a3 hp3_p (by norm_num) (by omega)
      have r4 := sigma_prime_pow_lt_q p4 97 a4 hp4_p (by norm_num) (by omega)
      have r5 := sigma_prime_pow_lt_q p5 97 a5 hp5_p (by norm_num) (by omega)
      have r6 := sigma_prime_pow_lt_q p6 97 a6 hp6_p (by norm_num) (by omega)
      have hmul_r : (46 * 96 ^ 6) *
          (sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
            sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) ≤
          (47 * 97 ^ 6) *
          (47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by
        have hABC := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul rl.le r1.le) (Nat.mul_le_mul r2.le r3.le))
          (Nat.mul_le_mul (Nat.mul_le_mul r4.le r5.le) r6.le)
        calc _ = (46 * sigma 1 (47 ^ 1) * (96 * sigma 1 (p1 ^ a1))) *
                 ((96 * sigma 1 (p2 ^ a2)) * (96 * sigma 1 (p3 ^ a3))) *
                 (((96 * sigma 1 (p4 ^ a4)) * (96 * sigma 1 (p5 ^ a5))) *
                   (96 * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ _ := hABC
          _ = _ := by ring
      have hcoef : 85265 * 161280 * (47 * 97 ^ 6) ≤
          322560 * 85215 * (46 * 96 ^ 6) := by norm_num
      have hfin : (46 * 96 ^ 6) * (85265 * sigma 1 n) ≤
          (46 * 96 ^ 6) * (322560 * n) := by
        rw [hsig_n, hn_eq]
        calc _ = (85265 * 161280) * ((46 * 96 ^ 6) *
                   (sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
                     sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6))) := by ring
          _ ≤ (85265 * 161280) * ((47 * 97 ^ 6) *
                (47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6)) :=
              Nat.mul_le_mul_left _ hmul_r
          _ = (85265 * 161280 * (47 * 97 ^ 6)) *
                (47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) := by ring
          _ ≤ (322560 * 85215 * (46 * 96 ^ 6)) *
                (47 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 * p6 ^ a6) :=
              Nat.mul_le_mul_right _ hcoef
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hex_le : sigma 1 n - 2 * n ≤ 76015 * sigma 1 (47 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
        sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6) := by
      have hfin : 161280 * (sigma 1 n - 2 * n) ≤ 76015 * sigma 1 n := by omega
      have hsig_eq : 76015 * sigma 1 n = 161280 * (76015 * sigma 1 (47 ^ 1) *
          sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) *
          sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) * sigma 1 (p6 ^ a6)) := by
        rw [hsig_n]; ring
      rw [hsig_eq] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_pref5_covers
    obtain ⟨Da, hDa_sub, hDa_cov⟩ := covers_mul_prime_pow 1 hD0_sub hD0_cov (by omega)
      hp_last_p (coprime_pref5 47 hp_last_p (by norm_num)) (by norm_num)
    have hU0_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) := by
      have h1 : 1 ≤ sigma 1 (47 ^ 1) :=
        Nat.le_trans (Nat.one_le_pow _ _ hp_last_p.pos) (sigma_prime_pow_ge_self 47 _ hp_last_p)
      calc 50 ≤ 76015 := by norm_num
        _ = 76015 * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hU0_lb : 3648720 ≤ 76015 * sigma 1 (47 ^ 1) := by
      have hl : 48 ≤ sigma 1 (47 ^ 1) := by
        calc 48 = 47 ^ 0 * (47 + 1) := by ring
          _ ≤ 47 ^ ((1) - 1) * (47 + 1) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp_last_p.pos)
          _ ≤ sigma 1 (47 ^ 1) :=
              sigma_prime_pow_ge_mul_add_one 47 _ hp_last_p le_rfl
      calc 3648720 = 76015 * 48 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hs_ge : ∀ p a, p.Prime → p ≤ p ^ a → p ≤ sigma 1 (p ^ a) := fun p a hp hl =>
      hl.trans (sigma_prime_pow_ge_self p a hp)
    have hg1 : 50 * p1 + 50 ≤ 76015 * sigma 1 (47 ^ 1) := by
      have h6' : p1 ^ 6 ≤ 249681344184484 := by
        have h12 : p1 ≤ p2 := le_trans (Nat.le_add_right p1 2) hp2_ge
        have h13 : p1 ≤ p3 := le_trans h12 (le_trans (Nat.le_add_right p2 2) hp3_ge)
        have h14 : p1 ≤ p4 := le_trans h13 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h15 : p1 ≤ p5 := le_trans h14 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h16 : p1 ≤ p6 := le_trans h15 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc p1 ^ 6 = p1 * p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 * p6 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl h12) h13) h14) h15) h16
          _ ≤ 249681344184484 := hQ_le
      have hb : p1 ≤ 252 := by
        by_contra hc
        have hpow := Nat.pow_le_pow_left (show 253 ≤ p1 by omega) 6
        have hbig : 249681344184484 < 253 ^ 6 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h6') hbig) (Nat.lt_irrefl _)
      exact (show 50 * p1 + 50 ≤ 3648720 by omega).trans hU0_lb
    obtain ⟨D1, hD1_sub, hD1_cov⟩ := covers_mul_prime_pow a1 hDa_sub hDa_cov hU0_ge hp1_p hc_p1 hg1
    have hU1_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h1 : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 ≤ 76015 * sigma 1 (47 ^ 1) := hU0_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg2 : 50 * p2 + 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h5' : 97 * p2 ^ 5 ≤ 249681344184484 := by
        have h23 : p2 ≤ p3 := le_trans (Nat.le_add_right p2 2) hp3_ge
        have h24 : p2 ≤ p4 := le_trans h23 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h25 : p2 ≤ p5 := le_trans h24 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h26 : p2 ≤ p6 := le_trans h25 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 97 * p2 ^ 5 = 97 * (p2 * p2 * p2 * p2 * p2) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul hp1_min (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23) h24) h25) h26)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 249681344184484 := hQ_le
      have hb : p2 ≤ 305 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 97 (Nat.pow_le_pow_left (show 306 ≤ p2 by omega) 5)
        have hbig : 249681344184484 < 97 * 306 ^ 5 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h5') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 * p2 + 50 ≤ 3648720 := by omega
        _ ≤ 76015 * sigma 1 (47 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (47 ^ 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1_le
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow a2 hD1_sub hD1_cov hU1_ge hp2_p hc_p2 hg2
    have hU2_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h1 : 1 ≤ sigma 1 (p2 ^ a2) := le_trans (Nat.one_le_pow _ _ hp2_p.pos) (sigma_prime_pow_ge_self p2 a2 hp2_p)
      calc 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) := hU1_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg3 : 50 * p3 + 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h4' : (97 * 101) * p3 ^ 4 ≤ 249681344184484 := by
        have h34 : p3 ≤ p4 := le_trans (Nat.le_add_right p3 2) hp4_ge
        have h35 : p3 ≤ p5 := le_trans h34 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        have h36 : p3 ≤ p6 := le_trans h35 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc (97 * 101) * p3 ^ 4 = (97 * 101) * (p3 * p3 * p3 * p3) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) h35) h36)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 249681344184484 := hQ_le
      have hb : p3 ≤ 401 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left (97 * 101) (Nat.pow_le_pow_left (show 402 ≤ p3 by omega) 4)
        have hbig : 249681344184484 < (97 * 101) * 402 ^ 4 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h4') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
        Nat.mul_pos (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p))
      calc 50 * p3 + 50 ≤ 3648720 := by omega
        _ ≤ 76015 * sigma 1 (47 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (47 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (47 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow a3 hD2_sub hD2_cov hU2_ge hp3_p hc_p3 hg3
    have hU3_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h1 : 1 ≤ sigma 1 (p3 ^ a3) := le_trans (Nat.one_le_pow _ _ hp3_p.pos) (sigma_prime_pow_ge_self p3 a3 hp3_p)
      calc 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := hU2_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg4 : 50 * p4 + 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h3' : 1009091 * p4 ^ 3 ≤ 249681344184484 := by
        have h45 : p4 ≤ p5 := le_trans (Nat.le_add_right p4 2) hp5_ge
        have h46 : p4 ≤ p6 := le_trans h45 (le_trans (Nat.le_add_right p5 2) hp6_ge)
        calc 1009091 * p4 ^ 3 = (97 * 101 * 103) * (p4 * p4 * p4) := by norm_num; ring
          _ ≤ (p1 * p2 * p3) * (p4 * p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min)
                (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h45) h46)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 249681344184484 := hQ_le
      have hb : p4 ≤ 629 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 1009091 (Nat.pow_le_pow_left (show 630 ≤ p4 by omega) 3)
        have hbig : 249681344184484 < 1009091 * 630 ^ 3 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h3') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
        Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p))
      calc 50 * p4 + 50 ≤ 3648720 := by omega
        _ ≤ 76015 * sigma 1 (47 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (47 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (47 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow a4 hD3_sub hD3_cov hU3_ge hp4_p hc_p4 hg4
    have hU4_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h1 : 1 ≤ sigma 1 (p4 ^ a4) := le_trans (Nat.one_le_pow _ _ hp4_p.pos) (sigma_prime_pow_ge_self p4 a4 hp4_p)
      calc 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := hU3_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg5 : 50 * p5 + 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h2' : 107972737 * p5 ^ 2 ≤ 249681344184484 := by
        have h56 : p5 ≤ p6 := le_trans (Nat.le_add_right p5 2) hp6_ge
        calc 107972737 * p5 ^ 2 = (97 * 101 * 103 * 107) * (p5 * p5) := by norm_num; ring
          _ ≤ (p1 * p2 * p3 * p4) * (p5 * p6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min)
                (Nat.mul_le_mul le_rfl h56)
          _ = p1 * p2 * p3 * p4 * p5 * p6 := by ring
          _ ≤ 249681344184484 := hQ_le
      have hb : p5 ≤ 1522 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 107972737 (Nat.pow_le_pow_left (show 1523 ≤ p5 by omega) 2)
        have hbig : 249681344184484 < 107972737 * 1523 ^ 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h2') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p)))
          (lt_of_lt_of_le (pow_pos hp4_p.pos a4) (sigma_prime_pow_ge_self p4 a4 hp4_p))
      calc 50 * p5 + 50 ≤ 3648720 := by omega
        _ ≤ 76015 * sigma 1 (47 ^ 1) := hU0_lb
        _ = 76015 * sigma 1 (47 ^ 1) * 1 := by ring
        _ ≤ 76015 * sigma 1 (47 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D5, hD5_sub, hD5_cov⟩ := covers_mul_prime_pow a5 hD4_sub hD4_cov hU4_ge hp5_p hc_p5 hg5
    have hU5_ge : 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have h1 : 1 ≤ sigma 1 (p5 ^ a5) := le_trans (Nat.one_le_pow _ _ hp5_p.pos) (sigma_prime_pow_ge_self p5 a5 hp5_p)
      calc 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := hU4_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg6 : 50 * p6 + 50 ≤ 76015 * sigma 1 (47 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have hP5 : 11769028333 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 11769028333 = 97 * 101 * 103 * 107 * 109 := by norm_num
          _ ≤ p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min) hp5_min
      have hs5 : p1 * p2 * p3 * p4 * p5 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
        have s1 := hs_ge p1 a1 hp1_p (hpow_ge p1 a1 hp1_p ha1)
        have s2 := hs_ge p2 a2 hp2_p (hpow_ge p2 a2 hp2_p ha2)
        have s3 := hs_ge p3 a3 hp3_p (hpow_ge p3 a3 hp3_p ha3)
        have s4 := hs_ge p4 a4 hp4_p (hpow_ge p4 a4 hp4_p ha4)
        have s5 := hs_ge p5 a5 hp5_p (hpow_ge p5 a5 hp5_p ha5)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4) s5
      have hmul_b : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤ 3648720 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
        have h1' : 50 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ 50 * 249681344184484 := Nat.mul_le_mul_left 50 hQ_le
        have h2' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4 * p5) ≤ (p1 * p2 * p3 * p4 * p5) * (p1 * p2 * p3 * p4 * p5) :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num) hP5)
            _ = _ := by ring
        have h3' : 50 * 249681344184484 ≤ 3648719 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by
          have hnum : 50 * 249681344184484 ≤ 3648719 * 11769028333 ^ 2 := by norm_num
          exact hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP5 2))
        calc (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50)
            = 50 * (p1 * p2 * p3 * p4 * p5 * p6) + 50 * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ 3648719 * (p1 * p2 * p3 * p4 * p5) ^ 2 + (p1 * p2 * p3 * p4 * p5) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 3648720 * (p1 * p2 * p3 * p4 * p5) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4 * p5) * (50 * p6 + 50) ≤
          (p1 * p2 * p3 * p4 * p5) * (76015 * sigma 1 (47 ^ 1) *
            sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) := by
        calc _ ≤ 3648720 * (p1 * p2 * p3 * p4 * p5) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4 * p5) * (3648720 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ (p1 * p2 * p3 * p4 * p5) * ((76015 * sigma 1 (47 ^ 1)) *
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
    have hQrem_lb : 97 ≤ Qrem := by
      rcases ha_ge2 with h | h | h | h | h | h
      · have hp' : 97 ≤ p1 ^ (a1 - 1) :=
          (show 97 ≤ p1 ^ 1 by simpa using hp1_min).trans (Nat.pow_le_pow_right hp1_p.pos (by omega))
        calc 97 = 97 * 1 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hp' (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 97 ≤ p2 ^ (a2 - 1) :=
          (show 97 ≤ p2 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp2_p.pos (by omega))
        calc 97 = 1 * 97 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) hp') (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 97 ≤ p3 ^ (a3 - 1) :=
          (show 97 ≤ p3 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp3_p.pos (by omega))
        calc 97 = 1 * 1 * 97 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) hp')
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 97 ≤ p4 ^ (a4 - 1) :=
          (show 97 ≤ p4 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp4_p.pos (by omega))
        calc 97 = 1 * 1 * 1 * 97 * 1 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              hp') (pow_pos hp5_p.pos _)) (pow_pos hp6_p.pos _)
      · have hp' : 97 ≤ p5 ^ (a5 - 1) :=
          (show 97 ≤ p5 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp5_p.pos (by omega))
        calc 97 = 1 * 1 * 1 * 1 * 97 * 1 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) hp') (pow_pos hp6_p.pos _)
      · have hp' : 97 ≤ p6 ^ (a6 - 1) :=
          (show 97 ≤ p6 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp6_p.pos (by omega))
        calc 97 = 1 * 1 * 1 * 1 * 1 * 97 := by ring
          _ ≤ Qrem := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)) hp'
    have hQrem_pos : 1 ≤ Qrem := by omega
    have hn_fac : n = Qrem * (4005105 * (p1 * p2 * p3 * p4 * p5 * p6)) := by
      rw [hn_eq, pow_one]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      have h6 : p6 ^ a6 = p6 ^ (a6 - 1) * p6 := by conv_lhs => rw [← Nat.sub_add_cancel ha6, pow_succ]
      rw [h1, h2, h3, h4, h5, h6]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have hsp_last : sigma 1 (47 ^ 1) = 48 := by
        have := sigma_prime_pow_eq 47 1 hp_last_p; simpa [Finset.sum_range_succ, add_comm] using this
      rw [hsp_last]
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have s6 := sigma_prime_pow_ge_mul_add_one p6 a6 hp6_p ha6
      have hS1_eq : 7741440 = 161280 * 48 := by norm_num
      calc Qrem * (7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)))
          = 161280 * 48 *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) *
              (p5 ^ (a5 - 1) * (p5 + 1)) * (p6 ^ (a6 - 1) * (p6 + 1)) := by
            rw [hS1_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 388495185 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by
      have : 388495185 * (p1 * p2 * p3 * p4 * p5 * p6) ≤ n := by
        rw [hn_fac]
        calc 388495185 * (p1 * p2 * p3 * p4 * p5 * p6) = 97 * (4005105 * (p1 * p2 * p3 * p4 * p5 * p6)) := by ring
          _ ≤ Qrem * (4005105 * (p1 * p2 * p3 * p4 * p5 * p6)) := Nat.mul_le_mul_right _ hQrem_lb
      omega
    have hle : 7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) ≤
        (2 * 4005105 + 1) * (p1 * p2 * p3 * p4 * p5 * p6) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 * p6 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos; exact hp6_p.pos
      have h1 : Qrem * (7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) ≤
          Qrem * ((2 * 4005105 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 4005105 + 1) * (p1 * p2 * p3 * p4 * p5 * p6)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5 * p6) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_6_gen (M_vol := 388495185) (M_sig := 4005105) (S_M := 7741440) (B := 118)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have ha1_1 : a1 = 1 := by omega
  have ha2_1 : a2 = 1 := by omega
  have ha3_1 : a3 = 1 := by omega
  have ha4_1 : a4 = 1 := by omega
  have ha5_1 : a5 = 1 := by omega
  have ha6_1 : a6 = 1 := by omega
  subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1; subst ha5_1; subst ha6_1
  have hn_a1 : n = 4005105 * (p1 * p2 * p3 * p4 * p5 * p6) := by
    rw [hn_eq]; simp only [pow_one]; ring
  have hsig_a1 : sigma 1 n = 7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by
    rw [hsig_n]
    have sp : ∀ p, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
      have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
    rw [sp 47 hp_last_p, sp p1 hp1_p, sp p2 hp2_p, sp p3 hp3_p, sp p4 hp4_p, sp p5 hp5_p, sp p6 hp6_p]
    ring
  have hdio : 258048 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) =
      267007 * (p1 * p2 * p3 * p4 * p5 * p6) + 1 := by
    rw [hsig_a1, hn_a1] at he30
    have hmul : 30 * (258048 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
        30 * (267007 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) := by
      have hL : 30 * (258048 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1))) =
          7741440 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1)) := by ring
      have hR : 30 * (267007 * (p1 * p2 * p3 * p4 * p5 * p6) + 1) =
          2 * (4005105 * (p1 * p2 * p3 * p4 * p5 * p6)) + 30 := by ring
      rw [hL, hR]; exact he30
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  have hp1_hi : 97 ≤ p1 := by
    omega
  have hnvol : 4005105 * (p1 * p2 * p3 * p4 * p5 * p6) < 10 ^ 21 := by rwa [← hn_a1]
  have hvol : p1 * p2 * p3 * p4 * p5 * p6 < 249681344184485 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hnvol (by norm_num : 10 ^ 21 ≤ 4005105 * 249681344184485))
  have hp1_le : p1 ≤ 163 :=
    p1_le_max hp1_p hp2_p hp3_p hp4_p hp5_p hp6_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hdio
  have hp2_hi : p2 ≤ 997 := by
    by_contra hgt
    have hp2_cut : 1009 ≤ p2 := by
      have hnot : ∀ x, 998 ≤ x → x ≤ 1008 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have h3c : 1009 + 2 ≤ p3 := le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge
    have h4c : 1009 + 4 ≤ p4 := le_trans (Nat.add_le_add_right h3c 2) hp4_ge
    have h5c : 1009 + 6 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 1009 + 8 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 97 * 1009 * (1009 + 2) * (1009 + 4) * (1009 + 6) * (1009 + 8) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_cut) h3c) h4c) h5c) h6c
    have hbig : 249681344184485 ≤ 97 * 1009 * (1009 + 2) * (1009 + 4) * (1009 + 6) * (1009 + 8) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp2_next : 101 ≤ p2 := by
    have hnot : ∀ x, 99 ≤ x → x ≤ 100 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p2 (le_trans (Nat.add_le_add_right hp1_hi 2) hp2_ge) hle hp2_p)
  have hp3_hi : p3 ≤ 997 := by
    by_contra hgt
    have hp3_cut : 1009 ≤ p3 := by
      have hnot : ∀ x, 998 ≤ x → x ≤ 1008 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
    have h4c : 1009 + 2 ≤ p4 := le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge
    have h5c : 1009 + 4 ≤ p5 := le_trans (Nat.add_le_add_right h4c 2) hp5_ge
    have h6c : 1009 + 6 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 97 * 101 * 1009 * (1009 + 2) * (1009 + 4) * (1009 + 6) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_cut) h4c) h5c) h6c
    have hbig : 249681344184485 ≤ 97 * 101 * 1009 * (1009 + 2) * (1009 + 4) * (1009 + 6) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp3_next : 103 ≤ p3 := by
    exact (le_trans (Nat.add_le_add_right hp2_next 2) hp3_ge)
  have hp4_hi : p4 ≤ 997 := by
    by_contra hgt
    have hp4_cut : 1009 ≤ p4 := by
      have hnot : ∀ x, 998 ≤ x → x ≤ 1008 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p4 (Nat.lt_of_not_ge hgt) hle hp4_p)
    have h5c : 1009 + 2 ≤ p5 := le_trans (Nat.add_le_add_right hp4_cut 2) hp5_ge
    have h6c : 1009 + 4 ≤ p6 := le_trans (Nat.add_le_add_right h5c 2) hp6_ge
    have hle_p : 97 * 101 * 103 * 1009 * (1009 + 2) * (1009 + 4) ≤
        p1 * p2 * p3 * p4 * p5 * p6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_next) hp4_cut) h5c) h6c
    have hbig : 249681344184485 ≤ 97 * 101 * 103 * 1009 * (1009 + 2) * (1009 + 4) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp1_in : p1 ∈ [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] := by
    have hm := mem_primesAll hp1_p hp1_hi (le_trans hp1_le (by norm_num : 163 ≤ 997))
    have hf : p1 ∈ primesAll.filter (fun x => Nat.ble x 163) :=
      List.mem_filter.mpr ⟨hm, Nat.ble_eq.mpr hp1_le⟩
    have heq : primesAll.filter (fun x => Nat.ble x 163) = [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163] := by rfl
    rwa [heq] at hf
  have hp2_lo : 97 ≤ p2 := le_trans hp1_hi (le_trans (Nat.le_add_right p1 2) hp2_ge)
  have hp3_lo : 97 ≤ p3 := le_trans hp2_lo (le_trans (Nat.le_add_right p2 2) hp3_ge)
  have hp4_lo : 97 ≤ p4 := le_trans hp3_lo (le_trans (Nat.le_add_right p3 2) hp4_ge)
  have hp5_lo : 97 ≤ p5 := le_trans hp4_lo (le_trans (Nat.le_add_right p4 2) hp5_ge)
  have hp1_eqs : p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 ∨ p1 = 113 ∨ p1 = 127 ∨ p1 = 131 ∨ p1 = 137 ∨ p1 = 139 ∨ p1 = 149 ∨ p1 = 151 ∨ p1 = 157 ∨ p1 = 163 := by simpa using hp1_in
  rcases hp1_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill_p1_97 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_101 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_103 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
  · exact kill_p1_107 hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hp6_ge hp2_lo hp3_lo hp3_hi hp4_lo hp4_hi hp5_lo hvol hnvol hdio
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
