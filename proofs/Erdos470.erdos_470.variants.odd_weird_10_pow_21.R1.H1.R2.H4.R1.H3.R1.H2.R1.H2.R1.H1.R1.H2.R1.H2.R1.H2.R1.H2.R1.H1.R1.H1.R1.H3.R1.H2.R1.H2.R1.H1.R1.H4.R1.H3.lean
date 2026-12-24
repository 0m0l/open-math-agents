import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `H3` under `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1`

Closed box `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(43,1,true),(71,1,false)], 73, 5`.
1. Since `15 ∣ n` with `n` odd and `60 ∣ σ(n)`, `σ(n) - 2n ≡ 30 (mod 60)`.
   Proper divisors of `85215 = 3·5·13·19·23` cover `[50, 76015]` via kernel-`rfl`
   `checkSubTbl` (`l0TblA/B/C`) + `covers_greedy`; iterating
   `covers_mul_prime_pow` forces `σ(n) = 2n + 30`.
2. Pure `ℕ` 5-variable AM-GM (`contra_5_gen`) rules out all `e ≥ 2` (if unfixed) and all
   `e = 1` with any exponent `a_i ≥ 2`.
3. Per-integer 4-variable AM-GM (`contra_4_gen`) rules out `p1 ≤ 110` (when applicable).
4. Kernel-`rfl` `contra_3` / `contra_2` / `d ∣ (A - 1)` checks over `99` primes
   `[113, 719]` eliminate every remaining tuple (`p4_cut = 725`).
-/

namespace OMA.P_E470_Full_L2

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

private def primesAll : List ℕ := [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

private lemma primesAll_cb_0 :
    (List.range 60).all (fun i =>
      let x := 113 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_1 :
    (List.range 60).all (fun i =>
      let x := 173 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_2 :
    (List.range 60).all (fun i =>
      let x := 233 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_3 :
    (List.range 60).all (fun i =>
      let x := 293 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_4 :
    (List.range 60).all (fun i =>
      let x := 353 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_5 :
    (List.range 60).all (fun i =>
      let x := 413 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_6 :
    (List.range 60).all (fun i =>
      let x := 473 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_7 :
    (List.range 60).all (fun i =>
      let x := 533 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_8 :
    (List.range 60).all (fun i =>
      let x := 593 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_9 :
    (List.range 60).all (fun i =>
      let x := 653 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_10 :
    (List.range 7).all (fun i =>
      let x := 713 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by rfl

private lemma mem_primesAll {x : ℕ} (hx : x.Prime) (hlo : 113 ≤ x) (hhi : x ≤ 719) :
    x ∈ primesAll := by
  have hb : (Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || primesAll.contains x) = true := by
    by_cases hc0 : x ≤ 172
    · have hb := List.all_eq_true.mp primesAll_cb_0 (x - 113) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 113 + (x - 113) = x by omega] at hb
    by_cases hc1 : x ≤ 232
    · have hb := List.all_eq_true.mp primesAll_cb_1 (x - 173) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 173 + (x - 173) = x by omega] at hb
    by_cases hc2 : x ≤ 292
    · have hb := List.all_eq_true.mp primesAll_cb_2 (x - 233) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 233 + (x - 233) = x by omega] at hb
    by_cases hc3 : x ≤ 352
    · have hb := List.all_eq_true.mp primesAll_cb_3 (x - 293) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 293 + (x - 293) = x by omega] at hb
    by_cases hc4 : x ≤ 412
    · have hb := List.all_eq_true.mp primesAll_cb_4 (x - 353) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 353 + (x - 353) = x by omega] at hb
    by_cases hc5 : x ≤ 472
    · have hb := List.all_eq_true.mp primesAll_cb_5 (x - 413) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 413 + (x - 413) = x by omega] at hb
    by_cases hc6 : x ≤ 532
    · have hb := List.all_eq_true.mp primesAll_cb_6 (x - 473) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 473 + (x - 473) = x by omega] at hb
    by_cases hc7 : x ≤ 592
    · have hb := List.all_eq_true.mp primesAll_cb_7 (x - 533) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 533 + (x - 533) = x by omega] at hb
    by_cases hc8 : x ≤ 652
    · have hb := List.all_eq_true.mp primesAll_cb_8 (x - 593) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 593 + (x - 593) = x by omega] at hb
    by_cases hc9 : x ≤ 712
    · have hb := List.all_eq_true.mp primesAll_cb_9 (x - 653) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 653 + (x - 653) = x by omega] at hb
    have hb := List.all_eq_true.mp primesAll_cb_10 (x - 713) (List.mem_range.mpr (by omega))
    dsimp only at hb; rwa [show 713 + (x - 713) = x by omega] at hb
  simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_eq_mem, decide_eq_true_eq] at hb
  have hnotd : ∀ q : ℕ, q.Prime → q ≤ 26 → x % q ≠ 0 := fun q hq hqle hmod => by
    rcases hx.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hxeq
    · exact hq.ne_one h1
    · omega
  have hrem_elim : (x % 2 = 0 ∨ x % 3 = 0 ∨ x % 5 = 0 ∨ x % 7 = 0 ∨ x % 11 = 0 ∨ x % 13 = 0 ∨ x % 17 = 0 ∨ x % 19 = 0 ∨ x % 23 = 0) → False := by
    intro hr
    rcases hr with h | h | h | h | h | h | h | h | h
    · exact hnotd 2 (by norm_num) (by omega) h
    · exact hnotd 3 (by norm_num) (by omega) h
    · exact hnotd 5 (by norm_num) (by omega) h
    · exact hnotd 7 (by norm_num) (by omega) h
    · exact hnotd 11 (by norm_num) (by omega) h
    · exact hnotd 13 (by norm_num) (by omega) h
    · exact hnotd 17 (by norm_num) (by omega) h
    · exact hnotd 19 (by norm_num) (by omega) h
    · exact hnotd 23 (by norm_num) (by omega) h
  rcases hb with hrem | hmem
  · exact (hrem_elim (by simpa only [or_assoc] using hrem)).elim
  · exact hmem

private def ok4_b (lim_succ lim pp4 A B p4 : ℕ) : Bool :=
  Nat.ble lim_succ (pp4 * (p4 + 2)) ||
  Nat.ble (A * (p4 + 3)) (B * (p4 + 2)) ||
  Nat.ble B A ||
  Nat.blt (A - 1) ((B - A) * (p4 + 2)) ||
  Nat.blt ((B - A) * (lim / pp4)) (A - 1) ||
  !(Nat.beq ((A - 1) % (B - A)) 0)

private def ok4 (p1 p2 p3 p4 : ℕ) : Bool :=
  let pp4 := p1 * p2 * p3 * p4
  let sp4 := (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
  ok4_b 3843767827276 3843767827275 pp4 (17031168 * sp4) (17344093 * pp4) p4

private lemma ok4_core {lim_succ lim pp4 A B p4 p5 : ℕ}
    (hlim : lim_succ = lim + 1)
    (hpp4_pos : 0 < pp4)
    (hA2 : 2 ≤ A)
    (h45 : p4 + 2 ≤ p5)
    (hvol : pp4 * p5 < lim_succ)
    (hdio : A * (p5 + 1) = B * p5 + 1)
    (hok : ok4_b lim_succ lim pp4 A B p4 = true) : False := by
  unfold ok4_b at hok
  simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true'] at hok
  rcases hok with ((((h | h) | h) | h) | h) | h
  · have hle_v : pp4 * (p4 + 2) ≤ pp4 * p5 := Nat.mul_le_mul_left pp4 h45
    exact absurd (lt_of_le_of_lt (le_trans h hle_v) hvol) (Nat.lt_irrefl _)
  · have h1 : A * (p4 + 3) * (p5 + 1) ≤ B * (p4 + 2) * (p5 + 1) := Nat.mul_le_mul_right _ h
    have h2 : (p4 + 2) * (p5 + 1) ≤ (p4 + 3) * p5 := by
      have ha : (p4 + 2) * (p5 + 1) = (p4 + 2) * p5 + (p4 + 2) := by ring
      have hb : (p4 + 3) * p5 = (p4 + 2) * p5 + p5 := by ring
      omega
    have h3 : B * ((p4 + 2) * (p5 + 1)) ≤ B * ((p4 + 3) * p5) := Nat.mul_le_mul_left B h2
    have h4 : (p4 + 3) * (A * (p5 + 1)) ≤ (p4 + 3) * (B * p5) := by
      calc (p4 + 3) * (A * (p5 + 1)) = A * (p4 + 3) * (p5 + 1) := by ring
        _ ≤ B * (p4 + 2) * (p5 + 1) := h1
        _ = B * ((p4 + 2) * (p5 + 1)) := by ring
        _ ≤ B * ((p4 + 3) * p5) := h3
        _ = (p4 + 3) * (B * p5) := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (Nat.succ_pos _)
    rw [hdio] at h5
    exact Nat.not_succ_le_self _ h5
  · have hle_m : B * p5 ≤ A * p5 := Nat.mul_le_mul_right p5 h
    have h_eq : A * p5 + A = B * p5 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
    omega
  · have hdp : (B - A) * p5 = A - 1 := by
      have h1 : A * p5 + A = B * p5 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p5 = B * p5 - A * p5 := Nat.sub_mul B A p5
      omega
    have hle_m : (B - A) * (p4 + 2) ≤ (B - A) * p5 := Nat.mul_le_mul_left (B - A) h45
    rw [hdp] at hle_m
    exact absurd (lt_of_le_of_lt hle_m h) (Nat.lt_irrefl _)
  · have hdp : (B - A) * p5 = A - 1 := by
      have h1 : A * p5 + A = B * p5 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p5 = B * p5 - A * p5 := Nat.sub_mul B A p5
      omega
    have hp5_le : p5 ≤ lim / pp4 :=
      (Nat.le_div_iff_mul_le hpp4_pos).mpr (by rw [Nat.mul_comm]; omega)
    have hle_m : (B - A) * p5 ≤ (B - A) * (lim / pp4) := Nat.mul_le_mul_left (B - A) hp5_le
    rw [hdp] at hle_m
    exact absurd (lt_of_le_of_lt hle_m h) (Nat.lt_irrefl _)
  · have hdp : (B - A) * p5 = A - 1 := by
      have h1 : A * p5 + A = B * p5 + 1 := by rwa [Nat.mul_add, Nat.mul_one] at hdio
      have h2 : (B - A) * p5 = B * p5 - A * p5 := Nat.sub_mul B A p5
      omega
    have hmod : (A - 1) % (B - A) = 0 := by rw [← hdp]; exact Nat.mul_mod_right (B - A) p5
    simp [hmod] at h

private lemma ok4_sound {p1 p2 p3 p4 p5 : ℕ}
    (hok : ok4 p1 p2 p3 p4 = true)
    (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) : False :=
  ok4_core (lim_succ := 3843767827276) (lim := 3843767827275) (pp4 := p1 * p2 * p3 * p4)
    (A := 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)))
    (B := 17344093 * (p1 * p2 * p3 * p4))
    (by norm_num)
    (Nat.pos_of_ne_zero (fun h0 => by
      have hm : (p1 * p2 * p3 * p4 * p5) = 0 := by rw [h0, zero_mul]
      rw [hm] at hdio
      have hmod := congrArg (· % 17031168) hdio
      norm_num [Nat.mul_mod_right] at hmod))
    (by
      have hpos : 1 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
      calc 2 ≤ 17031168 * 1 := by norm_num
        _ ≤ 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := Nat.mul_le_mul_left _ hpos)
    h45 hvol (by
      calc _ = 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
        _ = 17344093 * (p1 * p2 * p3 * p4 * p5) + 1 := hdio
        _ = _ := by ring) hok

private def checkP3 (p1 p2 p3 : ℕ) (ps : List ℕ) : Bool :=
  let pp3 := p1 * p2 * p3
  let sp3 := (p1 + 1) * (p2 + 1) * (p3 + 1)
  let Mp3 := 260161395 * pp3
  let Sp3 := 510935040 * sp3
  let c2 :=
    if Nat.blt Sp3 (2 * Mp3 + 1) then
      let B2 := (2 * Sp3) / (2 * Mp3 + 1 - Sp3)
      Nat.ble 1000000000000000000000 (Mp3 * B2 * B2)
    else true
  Nat.ble 3843767827276 (pp3 * (p3 + 2) * (p3 + 4)) ||
  Nat.ble (17031168 * sp3 * (p3 + 3) * (p3 + 5)) (17344093 * pp3 * (p3 + 2) * (p3 + 4)) ||
  c2 ||
  ((Nat.ble 3843767827276 (pp3 * 725 * (725 + 2)) ||
    Nat.ble (17031168 * sp3 * (725 + 1) * (725 + 3))
      (17344093 * pp3 * 725 * (725 + 2))) &&
   ps.all (fun p4 => ok4 p1 p2 p3 p4))

private def checkP2 (p1 p2 : ℕ) (ps : List ℕ) : Bool :=
  let pp2 := p1 * p2
  let sp2 := (p1 + 1) * (p2 + 1)
  let Mp2 := 260161395 * pp2
  let Sp2 := 510935040 * sp2
  let c3 :=
    if Nat.blt Sp2 (2 * Mp2 + 1) then
      let B3 := (3 * Sp2) / (2 * Mp2 + 1 - Sp2)
      Nat.ble 1000000000000000000000 (Mp2 * B3 * B3 * B3)
    else true
  Nat.ble 3843767827276 (pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
  Nat.ble (17031168 * sp2 * (p2 + 3) * (p2 + 5) * (p2 + 7))
    (17344093 * pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
  c3 ||
  go ps
where
  go : List ℕ → Bool
    | [] => true
    | p3 :: rest => checkP3 p1 p2 p3 rest && go rest

private def checkP1 (p1 : ℕ) (ps : List ℕ) : Bool :=
  go ps
where
  go : List ℕ → Bool
    | [] => true
    | p2 :: rest => checkP2 p1 p2 rest && go rest

private lemma checkP3_sound {p1 p2 p3 p4 p5 : ℕ} {ps : List ℕ}
    (hok : checkP3 p1 p2 p3 ps = true)
    (hp4_in : p4 ≤ 719 → p4 ∈ ps)
    (hp4_p : p4.Prime)
    (hp4_lo : 113 ≤ p4)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hnvol : 260161395 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
  dsimp only [checkP3] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ((hvol3 | hab3) | hc2) | ⟨hcut, hall⟩
  · have hle_v : p1 * p2 * p3 * (p3 + 2) * (p3 + 4) ≤ p1 * p2 * p3 * p4 * p5 := by
      have := Nat.mul_le_mul h34 (show p3 + 4 ≤ p5 by omega)
      calc _ = (p1 * p2 * p3) * ((p3 + 2) * (p3 + 4)) := by ring
        _ ≤ (p1 * p2 * p3) * (p4 * p5) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt (le_trans hvol3 hle_v) hvol) (Nat.lt_irrefl _)
  · have hm := abund_mono_2 (A := 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1)))
      (B := 17344093 * (p1 * p2 * p3)) (x := p3 + 2) (u := p3 + 4) (y := p4) (v := p5)
      (by omega) (by omega) h34 (by omega)
      (by
        calc _ = 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) * (p3 + 3) * (p3 + 5) := by ring
          _ ≤ 17344093 * (p1 * p2 * p3) * (p3 + 2) * (p3 + 4) := hab3
          _ = _ := by ring)
    have hle_d : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        17344093 * (p1 * p2 * p3 * p4 * p5) := by
      calc _ = (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * ((p4 + 1) * (p5 + 1)) := by ring
        _ ≤ (17344093 * (p1 * p2 * p3)) * (p4 * p5) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  · set Mp3 := 260161395 * (p1 * p2 * p3)
    set Sp3 := 510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1))
    by_cases hlt : Sp3 < 2 * Mp3 + 1
    · have hblt : Nat.blt Sp3 (2 * Mp3 + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hc2
      simp only [Nat.ble_eq] at hc2
      set gap := 2 * Mp3 + 1 - Sp3
      set B2 := (2 * Sp3) / gap
      have hc2' : 10 ^ 21 ≤ Mp3 * B2 ^ 2 := by
        have : Mp3 * B2 ^ 2 = Mp3 * B2 * B2 := by ring
        rw [this]; exact le_trans (by norm_num) hc2
      have hB2_sm : (2 * Mp3 + 1) * B2 ≤ (B2 + 2) * Sp3 := by
        have hdm : gap * B2 ≤ 2 * Sp3 := Nat.mul_div_le (2 * Sp3) gap
        have : gap * B2 + Sp3 * B2 = (2 * Mp3 + 1) * B2 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hB2_pos : 0 < B2 :=
        Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc2')
      have hle2 : Sp3 * ((p4 + 1) * (p5 + 1)) ≤ (2 * Mp3 + 1) * (p4 * p5) := by
        have hmul := congrArg (30 * ·) hdio
        have hS : 30 * (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
            Sp3 * ((p4 + 1) * (p5 + 1)) := by dsimp only [Sp3]; ring
        have hM : 30 * (17344093 * (p1 * p2 * p3 * p4 * p5) + 1) =
            2 * Mp3 * (p4 * p5) + 30 := by dsimp only [Mp3]; ring
        rw [hS, hM] at hmul
        have h5_p4 : 5 ≤ p4 := le_trans (by norm_num) hp4_lo
        have h6_p5 : 6 ≤ p5 := le_trans (by norm_num) (le_trans (Nat.add_le_add_right h5_p4 2) h45)
        have hp45 : 30 ≤ p4 * p5 := Nat.mul_le_mul h5_p4 h6_p5
        calc Sp3 * ((p4 + 1) * (p5 + 1)) = 2 * Mp3 * (p4 * p5) + 30 := hmul
          _ ≤ 2 * Mp3 * (p4 * p5) + p4 * p5 := Nat.add_le_add_left hp45 _
          _ = (2 * Mp3 + 1) * (p4 * p5) := by ring
      exact contra_2 hB2_pos hc2' hB2_sm hp4_p.pos (Nat.le_trans (Nat.le_add_right p4 2) h45)
        (by dsimp only [Mp3]; convert hnvol using 1; ring) hle2
    · have hge : 2 * Mp3 + 1 ≤ Sp3 := Nat.le_of_not_lt hlt
      have hmul := congrArg (30 * ·) hdio
      have hS : 30 * (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
          Sp3 * ((p4 + 1) * (p5 + 1)) := by dsimp only [Sp3]; ring
      have hM : 30 * (17344093 * (p1 * p2 * p3 * p4 * p5) + 1) =
          2 * Mp3 * (p4 * p5) + 30 := by dsimp only [Mp3]; ring
      rw [hS, hM] at hmul
      have h5_p4 : 5 ≤ p4 := le_trans (by norm_num) hp4_lo
      have h6_p5 : 6 ≤ p5 := le_trans (by norm_num) (le_trans (Nat.add_le_add_right h5_p4 2) h45)
      have hp45 : 30 ≤ p4 * p5 := Nat.mul_le_mul h5_p4 h6_p5
      have hle2 : Sp3 * ((p4 + 1) * (p5 + 1)) ≤ (2 * Mp3 + 1) * (p4 * p5) := by
        calc Sp3 * ((p4 + 1) * (p5 + 1)) = 2 * Mp3 * (p4 * p5) + 30 := hmul
          _ ≤ 2 * Mp3 * (p4 * p5) + p4 * p5 := Nat.add_le_add_left hp45 _
          _ = (2 * Mp3 + 1) * (p4 * p5) := by ring
      have hlt_s : p4 * p5 < (p4 + 1) * (p5 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p4) (Nat.lt_succ_self p5)
      have hgt2 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle2 hgt2) (Nat.lt_irrefl _)
  · have hp4_le : p4 ≤ 719 := by
      by_contra hgt
      have hp4_cut : 725 ≤ p4 := by
        have hnot : ∀ x, 720 ≤ x → x ≤ 724 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
      rcases hcut with hv4 | ha4
      · have hle_v : p1 * p2 * p3 * 725 * (725 + 2) ≤ p1 * p2 * p3 * p4 * p5 := by
          have := Nat.mul_le_mul hp4_cut (show 725 + 2 ≤ p5 by omega)
          calc _ = (p1 * p2 * p3) * (725 * (725 + 2)) := by ring
            _ ≤ (p1 * p2 * p3) * (p4 * p5) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        exact absurd (lt_of_le_of_lt (le_trans hv4 hle_v) hvol) (Nat.lt_irrefl _)
      · have hm := abund_mono_2 (A := 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1)))
          (B := 17344093 * (p1 * p2 * p3)) (x := 725) (u := 725 + 2) (y := p4) (v := p5)
          (by norm_num) (by norm_num) hp4_cut
          (le_trans (Nat.add_le_add_right hp4_cut 2) h45)
          (by
            calc _ = 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) * (725 + 1) * (725 + 3) := by ring
              _ ≤ 17344093 * (p1 * p2 * p3) * 725 * (725 + 2) := ha4
              _ = _ := by ring)
        have hle_d : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
            17344093 * (p1 * p2 * p3 * p4 * p5) := by
          calc _ = (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * ((p4 + 1) * (p5 + 1)) := by ring
            _ ≤ (17344093 * (p1 * p2 * p3)) * (p4 * p5) := hm
            _ = _ := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    exact ok4_sound (List.all_eq_true.mp hall p4 (hp4_in hp4_le)) h45 hvol hdio

private lemma checkP2_go_sound {p1 p2 p3 p4 p5 : ℕ} {ps : List ℕ}
    (hok : checkP2.go p1 p2 ps = true)
    (hp3_in : p3 ∈ ps)
    (hsort : ps.Pairwise (· < ·))
    (hp4_all : ∀ x, x ∈ primesAll → p4 ≤ x → x ∈ ps)
    (hp4_prime : p4.Prime) (hp4_lo : 113 ≤ p4)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hnvol : 260161395 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
  induction ps with
  | nil => simp at hp3_in
  | cons a rest ih =>
    simp only [checkP2.go, Bool.and_eq_true] at hok
    have ⟨hhead, hpw⟩ := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hp3_in with rfl | hmem
    · refine checkP3_sound hok.1 (fun hp4_le => ?_) hp4_prime hp4_lo h34 h45 hvol hnvol hdio
      have hm := hp4_all p4 (mem_primesAll hp4_prime hp4_lo hp4_le) le_rfl
      rcases List.mem_cons.mp hm with rfl | hrest
      · omega
      · exact hrest
    · exact ih hok.2 hmem hpw (fun x hx hle => by
        have hm := hp4_all x hx hle
        rcases List.mem_cons.mp hm with rfl | hr
        · have : x < p3 := hhead p3 hmem; omega
        · exact hr)

private lemma checkP2_sound {p1 p2 p3 p4 p5 : ℕ} {ps : List ℕ}
    (hok : checkP2 p1 p2 ps = true)
    (hsort : ps.Pairwise (· < ·))
    (hsub : ∀ x ∈ primesAll, p2 < x → x ∈ ps)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp3_lo : 113 ≤ p3) (hp3_hi : p3 ≤ 719)
    (hp4_lo : 113 ≤ p4)
    (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hnvol : 260161395 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
  dsimp only [checkP2] at hok
  simp only [Bool.or_eq_true, Nat.ble_eq] at hok
  rcases hok with ((hvol2 | hab2) | hc3) | hgo
  · have hle_v : p1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ p1 * p2 * p3 * p4 * p5 := by
      have h12' : (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul h23 (by omega)) (by omega)
      calc _ = (p1 * p2) * ((p2 + 2) * (p2 + 4) * (p2 + 6)) := by ring
        _ ≤ (p1 * p2) * (p3 * p4 * p5) := Nat.mul_le_mul_left _ h12'
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt (le_trans hvol2 hle_v) hvol) (Nat.lt_irrefl _)
  · have hm := abund_mono_3 (A := 17031168 * ((p1 + 1) * (p2 + 1)))
      (B := 17344093 * (p1 * p2)) (x1 := p2 + 2) (x2 := p2 + 4) (x3 := p2 + 6)
      (y1 := p3) (y2 := p4) (y3 := p5) (by omega) (by omega) (by omega) h23 (by omega) (by omega)
      (by
        calc _ = 17031168 * ((p1 + 1) * (p2 + 1)) * (p2 + 3) * (p2 + 5) * (p2 + 7) := by ring
          _ ≤ 17344093 * (p1 * p2) * (p2 + 2) * (p2 + 4) * (p2 + 6) := hab2
          _ = _ := by ring)
    have hle_d : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        17344093 * (p1 * p2 * p3 * p4 * p5) := by
      calc _ = (17031168 * ((p1 + 1) * (p2 + 1))) * ((p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
        _ ≤ (17344093 * (p1 * p2)) * (p3 * p4 * p5) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  · set Mp2 := 260161395 * (p1 * p2)
    set Sp2 := 510935040 * ((p1 + 1) * (p2 + 1))
    have hmul := congrArg (30 * ·) hdio
    have hS : 30 * (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
        Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1)) := by dsimp only [Sp2]; ring
    have hM : 30 * (17344093 * (p1 * p2 * p3 * p4 * p5) + 1) =
        2 * Mp2 * (p3 * p4 * p5) + 30 := by dsimp only [Mp2]; ring
    rw [hS, hM] at hmul
    have hp345 : 30 ≤ p3 * p4 * p5 :=
      calc 30 ≤ 5 * 6 * 1 := by norm_num
        _ ≤ p3 * p4 * p5 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have hle3 : Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1)) ≤ (2 * Mp2 + 1) * (p3 * p4 * p5) := by
      calc Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1)) = 2 * Mp2 * (p3 * p4 * p5) + 30 := hmul
        _ ≤ 2 * Mp2 * (p3 * p4 * p5) + p3 * p4 * p5 := Nat.add_le_add_left hp345 _
        _ = (2 * Mp2 + 1) * (p3 * p4 * p5) := by ring
    by_cases hlt : Sp2 < 2 * Mp2 + 1
    · have hblt : Nat.blt Sp2 (2 * Mp2 + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hc3
      simp only [Nat.ble_eq] at hc3
      set gap := 2 * Mp2 + 1 - Sp2
      set B3 := (3 * Sp2) / gap
      have hc3' : 10 ^ 21 ≤ Mp2 * B3 ^ 3 := by
        have : Mp2 * B3 ^ 3 = Mp2 * B3 * B3 * B3 := by ring
        rw [this]; exact le_trans (by norm_num) hc3
      have hB3_sm : (2 * Mp2 + 1) * B3 ≤ (B3 + 3) * Sp2 := by
        have hdm : gap * B3 ≤ 3 * Sp2 := Nat.mul_div_le (3 * Sp2) gap
        have : gap * B3 + Sp2 * B3 = (2 * Mp2 + 1) * B3 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hB3_pos : 0 < B3 :=
        Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hc3')
      exact contra_3 hB3_pos hc3' hB3_sm hp3_p.pos
        (Nat.le_trans (Nat.le_add_right p3 2) h34)
        (Nat.le_trans (Nat.le_add_right p4 2) h45)
        (by dsimp only [Mp2]; convert hnvol using 1; ring) hle3
    · have hge : 2 * Mp2 + 1 ≤ Sp2 := Nat.le_of_not_lt hlt
      have hlt_s : p3 * p4 * p5 < (p3 + 1) * (p4 + 1) * (p5 + 1) := by
        have h34' : p3 * p4 < (p3 + 1) * (p4 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p3) (Nat.lt_succ_self p4)
        calc p3 * p4 * p5 = (p3 * p4) * p5 := rfl
          _ < ((p3 + 1) * (p4 + 1)) * (p5 + 1) := Nat.mul_lt_mul'' h34' (Nat.lt_succ_self p5)
      have hgt3 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle3 hgt3) (Nat.lt_irrefl _)
  · have hp3_in : p3 ∈ ps := hsub p3 (mem_primesAll hp3_p hp3_lo hp3_hi) (by omega)
    exact checkP2_go_sound hgo hp3_in hsort
      (fun x hx hlt => hsub x hx (by omega)) hp4_p hp4_lo h34 h45 hvol hnvol hdio

private lemma checkP1_sound {p1 p2 p3 p4 p5 : ℕ} {ps : List ℕ}
    (hok : checkP1 p1 ps = true)
    (hsort : ps.Pairwise (· < ·))
    (hsub : ∀ x ∈ primesAll, p2 ≤ x → x ∈ ps)
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp2_lo : 113 ≤ p2) (hp2_hi : p2 ≤ 719)
    (hp3_lo : 113 ≤ p3) (hp3_hi : p3 ≤ 719)
    (hp4_lo : 113 ≤ p4)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hnvol : 260161395 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
  have hp2_in : p2 ∈ ps := hsub p2 (mem_primesAll hp2_p hp2_lo hp2_hi) le_rfl
  dsimp only [checkP1] at hok
  induction ps with
  | nil => simp at hp2_in
  | cons a rest ih =>
    simp only [checkP1.go, Bool.and_eq_true] at hok
    have ⟨hhead, hpw⟩ := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hp2_in with rfl | hmem
    · refine checkP2_sound hok.1 hpw (fun x hx hlt => ?_) hp3_p hp4_p hp3_lo hp3_hi hp4_lo
        h23 h34 h45 hvol hnvol hdio
      have hm := hsub x hx (by omega)
      rcases List.mem_cons.mp hm with rfl | hr
      · omega
      · exact hr
    · exact ih hok.2 hpw (fun x hx hle => by
        have hm := hsub x hx hle
        rcases List.mem_cons.mp hm with rfl | hr
        · have : x < p2 := hhead p2 hmem; omega
        · exact hr) hmem

private lemma primesAll_sorted : primesAll.Pairwise (· < ·) :=
  isSortedBool_sound (by rfl)

private lemma check_p1_113 : checkP1 113 (primesAll.filter (fun x => Nat.blt 113 x)) = true := by rfl
private lemma check_p1_127 : checkP1 127 (primesAll.filter (fun x => Nat.blt 127 x)) = true := by rfl
private lemma check_p1_131 : checkP1 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma check_p1_137 : checkP1 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma check_p1_139 : checkP1 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma check_p1_149 : checkP1 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma check_p1_151 : checkP1 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma check_p1_157 : checkP1 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma check_p1_163 : checkP1 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma check_p1_167 : checkP1 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma check_p1_173 : checkP1 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma check_p1_179 : checkP1 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma check_p1_181 : checkP1 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma check_p1_191 : checkP1 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma check_p1_193 : checkP1 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma check_p1_197 : checkP1 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma check_p1_199 : checkP1 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma check_p1_211 : checkP1 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma check_p1_223 : checkP1 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma check_p1_227 : checkP1 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma check_p1_229 : checkP1 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma check_p1_233 : checkP1 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma check_p1_239 : checkP1 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma check_p1_241 : checkP1 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma check_p1_251 : checkP1 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma check_p1_257 : checkP1 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma check_p1_263 : checkP1 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl

private lemma p1_le_max {p1 p2 p3 p4 p5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276)
    (hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1) :
    p1 ≤ 263 := by
  by_contra hgt
  have hb1 : 269 ≤ p1 := by
    have hnot : ∀ x, 264 ≤ x → x ≤ 268 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1
  have hb2 : 271 ≤ p2 := by
    have : p2 ≠ 270 := fun h => by subst h; norm_num at hp2
    omega
  have hb3 : 277 ≤ p3 := by
    have hnot : ∀ x, 272 ≤ x → x ≤ 276 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p3 (by omega) (by omega) hp3
  have hb4 : 281 ≤ p4 := by
    have hnot : ∀ x, 278 ≤ x → x ≤ 280 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4
  have hb5 : 283 ≤ p5 := by
    have : p5 ≠ 282 := fun h => by subst h; norm_num at hp5
    omega
  have hcoef : 17031168 * (1635102236160) ≤ 17344093 * (1605809768029) := by norm_num
  have hm := abund_mono_5 (A := 17031168) (B := 17344093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb1 hb2 hb3 hb4 hb5 (by convert hcoef using 1)
  rw [hdio] at hm
  exact Nat.not_succ_le_self _ hm

end OMA.P_E470_Full_L2

open Finset ArithmeticFunction OMA.P_E470_Full_L2 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  rcases xs with _ | ⟨⟨x7p, e7⟩, xs⟩; · cases hxs
  cases hxs with | cons hx7 hxs =>
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases hx1 with ⟨_, h1p, _, h1e⟩; rcases hx2 with ⟨_, h2p, _, h2e⟩
  rcases hx3 with ⟨_, h3p, _, h3e⟩; rcases hx4 with ⟨_, h4p, _, h4e⟩
  rcases hx5 with ⟨_, h5p, _, h5e⟩; rcases hx6 with ⟨_, h6p, _, h6e⟩
  rcases hx7 with ⟨_, h7p, he7, _⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p h5e h6p h6e h7p he7
  have hx1p : x1p = 3 := h1p.symm; have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm; have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm; have hx6p : x6p = 43 := h6p.symm
  have hx7p : x7p = 71 := h7p.symm
  have he1 : e1 = 1 := (h1e rfl).symm; have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm; have he4 : e4 = 1 := (h4e rfl).symm
  have he5 : e5 = 1 := (h5e rfl).symm; have he6 : e6 = 1 := (h6e rfl).symm
  subst hx1p; subst hx2p; subst hx3p; subst hx4p; subst hx5p; subst hx6p; subst hx7p
  subst he1; subst he2; subst he3; subst he4; subst he5; subst he6
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩,
    _ | ⟨⟨p5, a5⟩, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_nil, List.length_cons] at hylen; omega)
  simp only [List.foldr_cons, List.foldr_nil] at hys
  rcases hys with ⟨hp1_ge, _, hp1_p, hp1_odd, ha1,
    hp2_ge, _, hp2_p, hp2_odd, ha2,
    hp3_ge, _, hp3_p, hp3_odd, ha3,
    hp4_ge, _, hp4_p, hp4_odd, ha4,
    hp5_ge, _, hp5_p, hp5_odd, ha5, _⟩
  set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (43, 1), (71, e7)] ++
    [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]).map
    fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    have hab : n.Abundant := hweird.1
    rw [h0, Nat.Abundant] at hab; simp at hab)
  have hn_eq : n = 85215 * 43 * 71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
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
  have hp_prev_p : Nat.Prime 43 := by norm_num
  have hp_last_p : Nat.Prime 71 := by norm_num
  have hcp := @coprime_primes
  have hc_p1 : Nat.Coprime (85215 * 43 * 71 ^ e7) p1 :=
    ((coprime_pref5 p1 hp1_p (by omega)).mul_left (hcp hp_prev_p hp1_p (by omega))).mul_left
      ((hcp hp_last_p hp1_p (by omega)).pow_left e7)
  have hc_p2 : Nat.Coprime (85215 * 43 * 71 ^ e7 * p1 ^ a1) p2 :=
    (((coprime_pref5 p2 hp2_p (by omega)).mul_left (hcp hp_prev_p hp2_p (by omega))).mul_left
      ((hcp hp_last_p hp2_p (by omega)).pow_left e7)).mul_left ((hcp hp1_p hp2_p (by omega)).pow_left a1)
  have hc_p3 : Nat.Coprime (85215 * 43 * 71 ^ e7 * p1 ^ a1 * p2 ^ a2) p3 :=
    ((((coprime_pref5 p3 hp3_p (by omega)).mul_left (hcp hp_prev_p hp3_p (by omega))).mul_left
      ((hcp hp_last_p hp3_p (by omega)).pow_left e7)).mul_left ((hcp hp1_p hp3_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp3_p (by omega)).pow_left a2)
  have hc_p4 : Nat.Coprime (85215 * 43 * 71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) p4 :=
    (((((coprime_pref5 p4 hp4_p (by omega)).mul_left (hcp hp_prev_p hp4_p (by omega))).mul_left
      ((hcp hp_last_p hp4_p (by omega)).pow_left e7)).mul_left ((hcp hp1_p hp4_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp4_p (by omega)).pow_left a2)).mul_left ((hcp hp3_p hp4_p (by omega)).pow_left a3)
  have hc_p5 : Nat.Coprime (85215 * 43 * 71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) p5 :=
    ((((((coprime_pref5 p5 hp5_p (by omega)).mul_left (hcp hp_prev_p hp5_p (by omega))).mul_left
      ((hcp hp_last_p hp5_p (by omega)).pow_left e7)).mul_left ((hcp hp1_p hp5_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp5_p (by omega)).pow_left a2)).mul_left ((hcp hp3_p hp5_p (by omega)).pow_left a3)).mul_left
      ((hcp hp4_p hp5_p (by omega)).pow_left a4)
  have hsig_n : sigma 1 n =
      161280 * 44 * sigma 1 (71 ^ e7) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
    rw [hn_eq,
      sigma_mul_cop (hc_p5.pow_right a5),
      sigma_mul_cop (hc_p4.pow_right a4),
      sigma_mul_cop (hc_p3.pow_right a3),
      sigma_mul_cop (hc_p2.pow_right a2),
      sigma_mul_cop (hc_p1.pow_right a1),
      sigma_mul_cop (((coprime_pref5 71 hp_last_p (by norm_num)).mul_left
        (hcp hp_prev_p hp_last_p (by norm_num))).pow_right e7),
      sigma_mul_cop (coprime_pref5 43 hp_prev_p (by norm_num)),
      sigma_pref5]
    have hsp : sigma 1 43 = 44 := by
      have := sigma_prime_pow_eq 43 1 hp_prev_p; simpa [Finset.sum_range_succ] using this
    rw [hsp]
  have habund : 2 * n < sigma 1 n := by
    have h1 := sigma_one_eq_sum_proper_add n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have he30 : sigma 1 n = 2 * n + 30 := by
    have hodd_pow : ∀ p a, Odd p → (p ^ a) % 2 = 1 := fun p a ho => by
      rw [← Nat.odd_iff]; exact ho.pow
    have h15 : 15 ∣ n := by
      rw [hn_eq]; exact ⟨5681 * 43 * 71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h1 : (85215 * 43 * 71 ^ e7) % 2 = 1 := by
        have ha : (85215 * 43) % 2 = 1 := by norm_num
        have hb := hodd_pow 71 e7 (by decide)
        rw [Nat.mul_mod, ha, hb]
      have h3 := hodd_pow p1 a1 hp1_odd; have h4 := hodd_pow p2 a2 hp2_odd
      have h5 := hodd_pow p3 a3 hp3_odd; have h6 := hodd_pow p4 a4 hp4_odd
      have h7 := hodd_pow p5 a5 hp5_odd
      simp [Nat.mul_mod, h1, h3, h4, h5, h6, h7]
    have h60 : 60 ∣ sigma 1 n := by
      rw [hsig_n]; exact ⟨2688 * 44 * sigma 1 (71 ^ e7) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
    have h2n_mod : (2 * n) % 60 = 30 := by obtain ⟨k, hk⟩ := h15; omega
    have hsig_mod : (sigma 1 n) % 60 = 0 := Nat.mod_eq_zero_of_dvd h60
    by_contra hne30
    have hex_ge : 50 ≤ sigma 1 n - 2 * n := by omega
    have hpow_ge : ∀ p a : ℕ, p.Prime → 1 ≤ a → p ≤ p ^ a := fun p a hp ha => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hprod_le_n : 85215 * 43 * 71 * p1 * p2 * p3 * p4 * p5 ≤ n := by
      rw [hn_eq]
      have hl := hpow_ge 71 e7 hp_last_p he7
      have h1 := hpow_ge p1 a1 hp1_p ha1; have h2 := hpow_ge p2 a2 hp2_p ha2
      have h3 := hpow_ge p3 a3 hp3_p ha3; have h4 := hpow_ge p4 a4 hp4_p ha4
      have h5 := hpow_ge p5 a5 hp5_p ha5
      gcongr
    have hQ_le : p1 * p2 * p3 * p4 * p5 ≤ 3843767827275 := by
      have : 260161395 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        calc 260161395 * (p1 * p2 * p3 * p4 * p5) = 85215 * 43 * 71 * p1 * p2 * p3 * p4 * p5 := by norm_num; ring
          _ ≤ n := hprod_le_n
      omega
    have hsig_ub : 85265 * sigma 1 n ≤ 322560 * n := by
      have rl := sigma_prime_pow_lt_q 71 71 e7 hp_last_p (by norm_num) le_rfl
      have r1 := sigma_prime_pow_lt_q p1 73 a1 hp1_p (by norm_num) hp1_min
      have r2 := sigma_prime_pow_lt_q p2 73 a2 hp2_p (by norm_num) (by omega)
      have r3 := sigma_prime_pow_lt_q p3 73 a3 hp3_p (by norm_num) (by omega)
      have r4 := sigma_prime_pow_lt_q p4 73 a4 hp4_p (by norm_num) (by omega)
      have r5 := sigma_prime_pow_lt_q p5 73 a5 hp5_p (by norm_num) (by omega)
      have hmul_r : (70 * 72 ^ 5) *
          (sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) ≤
          (71 * 73 ^ 5) *
          (71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
        have hABC := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rl.le r1.le) (Nat.mul_le_mul r2.le r3.le))
          (Nat.mul_le_mul r4.le r5.le)
        calc _ = (70 * sigma 1 (71 ^ e7) * (72 * sigma 1 (p1 ^ a1))) *
                 ((72 * sigma 1 (p2 ^ a2)) * (72 * sigma 1 (p3 ^ a3))) *
                 ((72 * sigma 1 (p4 ^ a4)) * (72 * sigma 1 (p5 ^ a5))) := by ring
          _ ≤ _ := hABC
          _ = _ := by ring
      have hcoef : 85265 * (161280 * 44) * (71 * 73 ^ 5) ≤
          322560 * (85215 * 43) * (70 * 72 ^ 5) := by norm_num
      have hfin : (70 * 72 ^ 5) * (85265 * sigma 1 n) ≤
          (70 * 72 ^ 5) * (322560 * n) := by
        rw [hsig_n, hn_eq]
        calc _ = (85265 * (161280 * 44)) * ((70 * 72 ^ 5) *
                   (sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5))) := by ring
          _ ≤ (85265 * (161280 * 44)) * ((71 * 73 ^ 5) *
                (71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
              Nat.mul_le_mul_left _ hmul_r
          _ = (85265 * (161280 * 44) * (71 * 73 ^ 5)) *
                (71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
          _ ≤ (322560 * (85215 * 43) * (70 * 72 ^ 5)) *
                (71 ^ e7 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
              Nat.mul_le_mul_right _ hcoef
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hex_le : sigma 1 n - 2 * n ≤ 76015 * 44 * sigma 1 (71 ^ e7) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have hfin : 161280 * (sigma 1 n - 2 * n) ≤ 76015 * sigma 1 n := by omega
      have hsig_eq : 76015 * sigma 1 n = 161280 * (76015 * 44 * sigma 1 (71 ^ e7) *
          sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) := by
        rw [hsig_n]; ring
      rw [hsig_eq] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_pref5_covers
    obtain ⟨Da, hDa_sub, hDa_cov⟩ := covers_mul_prime_pow 1 hD0_sub hD0_cov (by omega)
      hp_prev_p (coprime_pref5 43 hp_prev_p (by norm_num)) (by norm_num)
    have hsp_eq : sigma 1 (43 ^ 1) = 44 := by
      have := sigma_prime_pow_eq 43 1 hp_prev_p; simpa [Finset.sum_range_succ] using this
    rw [pow_one] at hDa_sub; rw [hsp_eq] at hDa_cov
    obtain ⟨Db, hDb_sub, hDb_cov⟩ := covers_mul_prime_pow e7 hDa_sub hDa_cov (by norm_num)
      hp_last_p ((coprime_pref5 71 hp_last_p (by norm_num)).mul_left (hcp hp_prev_p hp_last_p (by norm_num)))
      (by norm_num)
    have hU0_ge : 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) := by
      have h1 : 1 ≤ sigma 1 (71 ^ e7) :=
        Nat.le_trans (pow_pos hp_last_p.pos _) (sigma_prime_pow_ge_self 71 _ hp_last_p)
      calc 50 ≤ 76015 * 44 := by norm_num
        _ = 76015 * 44 * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hU0_lb : 240815520 ≤ 76015 * 44 * sigma 1 (71 ^ e7) := by
      have hl : 72 ≤ sigma 1 (71 ^ e7) := by
        calc 72 = 71 ^ 0 * (71 + 1) := by ring
          _ ≤ 71 ^ ((e7) - 1) * (71 + 1) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp_last_p.pos)
          _ ≤ sigma 1 (71 ^ e7) :=
              sigma_prime_pow_ge_mul_add_one 71 _ hp_last_p he7
      calc 240815520 = 76015 * 44 * 72 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hs_ge : ∀ p a, p.Prime → p ≤ p ^ a → p ≤ sigma 1 (p ^ a) := fun p a hp hl =>
      hl.trans (sigma_prime_pow_ge_self p a hp)
    have hg1 : 50 * p1 + 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) := by
      have h5 : p1 ^ 5 ≤ 3843767827275 := by
        calc p1 ^ 5 = p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl (le_trans (Nat.le_add_right p1 2) hp2_ge))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (Nat.le_add_right p2 2) hp3_ge)))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (le_trans (Nat.le_add_right p2 2) hp3_ge) (le_trans (Nat.le_add_right p3 2) hp4_ge))))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (le_trans (Nat.le_add_right p2 2) hp3_ge) (le_trans (le_trans (Nat.le_add_right p3 2) hp4_ge) (le_trans (Nat.le_add_right p4 2) hp5_ge))))
          _ ≤ 3843767827275 := hQ_le
      have hb : p1 ≤ 330 := by
        by_contra hc; have hpow := Nat.pow_le_pow_left (show 331 ≤ p1 by omega) 5
        have hbig : 3843767827275 < 331 ^ 5 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h5) hbig) (Nat.lt_irrefl _)
      exact (show 50 * p1 + 50 ≤ 240815520 by omega).trans hU0_lb
    obtain ⟨D1, hD1_sub, hD1_cov⟩ := covers_mul_prime_pow a1 hDb_sub hDb_cov hU0_ge hp1_p hc_p1 hg1
    have hU1_ge : 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) := by
      have h1 : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) := hU0_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg2 : 50 * p2 + 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) := by
      have h4' : 73 * p2 ^ 4 ≤ 3843767827275 := by
        have h23 : p2 ≤ p3 := le_trans (Nat.le_add_right p2 2) hp3_ge
        have h24 : p2 ≤ p4 := le_trans h23 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h25 : p2 ≤ p5 := le_trans h24 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        calc 73 * p2 ^ 4 = 73 * (p2 * p2 * p2 * p2) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5) :=
              Nat.mul_le_mul hp1_min (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23) h24) h25)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3843767827275 := hQ_le
      have hb : p2 ≤ 481 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 73 (Nat.pow_le_pow_left (show 482 ≤ p2 by omega) 4)
        have hbig : 3843767827275 < 73 * 482 ^ 4 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h4') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 * p2 + 50 ≤ 240815520 := by omega
        _ ≤ 76015 * 44 * sigma 1 (71 ^ e7) := hU0_lb
        _ = 76015 * 44 * sigma 1 (71 ^ e7) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1_le
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow a2 hD1_sub hD1_cov hU1_ge hp2_p hc_p2 hg2
    have hU2_ge : 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h1 : 1 ≤ sigma 1 (p2 ^ a2) := le_trans (Nat.one_le_pow _ _ hp2_p.pos) (sigma_prime_pow_ge_self p2 a2 hp2_p)
      calc 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) := hU1_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg3 : 50 * p3 + 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h3' : (73 * 79) * p3 ^ 3 ≤ 3843767827275 := by
        have h34 : p3 ≤ p4 := le_trans (Nat.le_add_right p3 2) hp4_ge
        have h35 : p3 ≤ p5 := le_trans h34 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        calc (73 * 79) * p3 ^ 3 = (73 * 79) * (p3 * p3 * p3) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5) :=
              Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) h35)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3843767827275 := hQ_le
      have hb : p3 ≤ 875 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left (73 * 79) (Nat.pow_le_pow_left (show 876 ≤ p3 by omega) 3)
        have hbig : 3843767827275 < (73 * 79) * 876 ^ 3 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h3') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
        Nat.mul_pos (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p))
      calc 50 * p3 + 50 ≤ 240815520 := by omega
        _ ≤ 76015 * 44 * sigma 1 (71 ^ e7) := hU0_lb
        _ = 76015 * 44 * sigma 1 (71 ^ e7) * 1 := by ring
        _ ≤ 76015 * 44 * sigma 1 (71 ^ e7) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow a3 hD2_sub hD2_cov hU2_ge hp3_p hc_p3 hg3
    have hU3_ge : 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h1 : 1 ≤ sigma 1 (p3 ^ a3) := le_trans (Nat.one_le_pow _ _ hp3_p.pos) (sigma_prime_pow_ge_self p3 a3 hp3_p)
      calc 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := hU2_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg4 : 50 * p4 + 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h2' : 478661 * p4 ^ 2 ≤ 3843767827275 := by
        have h45 : p4 ≤ p5 := le_trans (Nat.le_add_right p4 2) hp5_ge
        calc 478661 * p4 ^ 2 = (73 * 79 * 83) * (p4 * p4) := by norm_num; ring
          _ ≤ (p1 * p2 * p3) * (p4 * p5) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) (Nat.mul_le_mul le_rfl h45)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3843767827275 := hQ_le
      have hb : p4 ≤ 2835 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 478661 (Nat.pow_le_pow_left (show 2836 ≤ p4 by omega) 2)
        have hbig : 3843767827275 < 478661 * 2836 ^ 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h2') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
        Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p))
      calc 50 * p4 + 50 ≤ 240815520 := by omega
        _ ≤ 76015 * 44 * sigma 1 (71 ^ e7) := hU0_lb
        _ = 76015 * 44 * sigma 1 (71 ^ e7) * 1 := by ring
        _ ≤ 76015 * 44 * sigma 1 (71 ^ e7) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow a4 hD3_sub hD3_cov hU3_ge hp4_p hc_p4 hg4
    have hU4_ge : 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h1 : 1 ≤ sigma 1 (p4 ^ a4) := le_trans (Nat.one_le_pow _ _ hp4_p.pos) (sigma_prime_pow_ge_self p4 a4 hp4_p)
      calc 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := hU3_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg5 : 50 * p5 + 50 ≤ 76015 * 44 * sigma 1 (71 ^ e7) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have hP4 : 42600829 ≤ p1 * p2 * p3 * p4 := by
        calc 42600829 = 73 * 79 * 83 * 89 := by norm_num
          _ ≤ p1 * p2 * p3 * p4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min
      have hs4 : p1 * p2 * p3 * p4 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
        have s1 := hs_ge p1 a1 hp1_p (hpow_ge p1 a1 hp1_p ha1)
        have s2 := hs_ge p2 a2 hp2_p (hpow_ge p2 a2 hp2_p ha2)
        have s3 := hs_ge p3 a3 hp3_p (hpow_ge p3 a3 hp3_p ha3)
        have s4 := hs_ge p4 a4 hp4_p (hpow_ge p4 a4 hp4_p ha4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4
      have hmul_b : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤ 240815520 * (p1 * p2 * p3 * p4) ^ 2 := by
        have h1' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ 50 * 3843767827275 := Nat.mul_le_mul_left 50 hQ_le
        have h2' : 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4) :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num) hP4)
            _ = _ := by ring
        have h3' : 50 * 3843767827275 ≤ 240815519 * (p1 * p2 * p3 * p4) ^ 2 := by
          have hnum : 50 * 3843767827275 ≤ 240815519 * 42600829 ^ 2 := by norm_num
          exact hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP4 2))
        calc (p1 * p2 * p3 * p4) * (50 * p5 + 50)
            = 50 * (p1 * p2 * p3 * p4 * p5) + 50 * (p1 * p2 * p3 * p4) := by ring
          _ ≤ 240815519 * (p1 * p2 * p3 * p4) ^ 2 + (p1 * p2 * p3 * p4) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 240815520 * (p1 * p2 * p3 * p4) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤
          (p1 * p2 * p3 * p4) * (76015 * 44 * sigma 1 (71 ^ e7) *
            sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4)) := by
        calc _ ≤ 240815520 * (p1 * p2 * p3 * p4) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4) * (240815520 * (p1 * p2 * p3 * p4)) := by ring
          _ ≤ (p1 * p2 * p3 * p4) * ((76015 * 44 * sigma 1 (71 ^ e7)) *
                (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hU0_lb hs4)
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_p.pos hp2_p.pos) hp3_p.pos) hp4_p.pos)
    obtain ⟨D5, hD5_sub, hD5_cov⟩ := covers_mul_prime_pow a5 hD4_sub hD4_cov hU4_ge hp5_p hc_p5 hg5
    rw [← hn_eq] at hD5_sub
    obtain ⟨T, hT_sub, hT_sum⟩ := hD5_cov (sigma 1 n - 2 * n) hex_ge hex_le
    have hT_pd : T ⊆ n.properDivisors := hT_sub.trans hD5_sub
    have hcomp_sum : ∑ x ∈ n.properDivisors \ T, x = n := by
      have hs := Finset.sum_sdiff hT_pd (f := id)
      simp only [id_eq] at hs
      have hsq := sigma_one_eq_sum_proper_add n hn_pos
      omega
    exact hweird.2 ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, hcomp_sum⟩
  by_cases he7_ge2 : 2 ≤ e7
  · let Qrem := 71 ^ (e7 - 2) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)
    have hQrem_pos : 1 ≤ Qrem := by
      dsimp only [Qrem]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos hp_last_p.pos _) (pow_pos hp1_p.pos _))
        (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
        (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
    have hn_fac : n = Qrem * (18471459045 * (p1 * p2 * p3 * p4 * p5)) := by
      rw [hn_eq]
      have hl : 71 ^ e7 = 71 ^ (e7 - 2) * 71 ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel he7_ge2]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      rw [hl, h1, h2, h3, h4, h5]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (36283484160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have sl := sigma_prime_pow_ge_mul_sq 71 e7 hp_last_p he7_ge2
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have hS2_eq : 36283484160 = 161280 * 44 * (1 + 71 + 71 * 71) := by norm_num
      calc Qrem * (36283484160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)))
          = 161280 * 44 * (71 ^ (e7 - 2) * (1 + 71 + 71 * 71)) *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) * (p5 ^ (a5 - 1) * (p5 + 1)) := by
            rw [hS2_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 18471459045 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
      have : 18471459045 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        rw [hn_fac]; exact Nat.le_mul_of_pos_left _ hQrem_pos
      omega
    have hle : 36283484160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (2 * 18471459045 + 1) * (p1 * p2 * p3 * p4 * p5) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos
      have h1 : Qrem * (36283484160 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤
          Qrem * ((2 * 18471459045 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 18471459045 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_5_gen (M_vol := 18471459045) (M_sig := 18471459045) (S_M := 36283484160) (B := 141)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have he7_eq1 : e7 = 1 := by omega
  subst he7_eq1
  by_cases ha_ge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5
  · let Qrem := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)
    have hQrem_lb : 73 ≤ Qrem := by
      rcases ha_ge2 with h | h | h | h | h
      · have hp1' : 73 ≤ p1 ^ (a1 - 1) :=
          (show 73 ≤ p1 ^ 1 by simpa using hp1_min).trans (Nat.pow_le_pow_right hp1_p.pos (by omega))
        calc 73 = 73 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hp1' (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp2' : 73 ≤ p2 ^ (a2 - 1) :=
          (show 73 ≤ p2 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp2_p.pos (by omega))
        calc 73 = 1 * 73 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) hp2') (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp3' : 73 ≤ p3 ^ (a3 - 1) :=
          (show 73 ≤ p3 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp3_p.pos (by omega))
        calc 73 = 1 * 1 * 73 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) hp3')
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp4' : 73 ≤ p4 ^ (a4 - 1) :=
          (show 73 ≤ p4 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp4_p.pos (by omega))
        calc 73 = 1 * 1 * 1 * 73 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              hp4') (pow_pos hp5_p.pos _)
      · have hp5' : 73 ≤ p5 ^ (a5 - 1) :=
          (show 73 ≤ p5 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp5_p.pos (by omega))
        calc 73 = 1 * 1 * 1 * 1 * 73 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) hp5'
    have hQrem_pos : 1 ≤ Qrem := by omega
    have hn_fac : n = Qrem * (260161395 * (p1 * p2 * p3 * p4 * p5)) := by
      rw [hn_eq, pow_one]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      rw [h1, h2, h3, h4, h5]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have hsp_last : sigma 1 (71 ^ 1) = 72 := by
        have := sigma_prime_pow_eq 71 1 hp_last_p; simpa [Finset.sum_range_succ] using this
      rw [hsp_last]
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have hS1_eq : 510935040 = 161280 * 44 * 72 := by norm_num
      calc Qrem * (510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)))
          = 161280 * 44 * 72 *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) * (p5 ^ (a5 - 1) * (p5 + 1)) := by
            rw [hS1_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 18991781835 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
      have : 18991781835 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        rw [hn_fac]
        calc 18991781835 * (p1 * p2 * p3 * p4 * p5) = 73 * (260161395 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ Qrem * (260161395 * (p1 * p2 * p3 * p4 * p5)) := Nat.mul_le_mul_right _ hQrem_lb
      omega
    have hle : 510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (2 * 260161395 + 1) * (p1 * p2 * p3 * p4 * p5) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos
      have h1 : Qrem * (510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤
          Qrem * ((2 * 260161395 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 260161395 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_5_gen (M_vol := 18991781835) (M_sig := 260161395) (S_M := 510935040) (B := 140)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have ha1_1 : a1 = 1 := by omega
  have ha2_1 : a2 = 1 := by omega
  have ha3_1 : a3 = 1 := by omega
  have ha4_1 : a4 = 1 := by omega
  have ha5_1 : a5 = 1 := by omega
  subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1; subst ha5_1
  have hn_a1 : n = 260161395 * (p1 * p2 * p3 * p4 * p5) := by
    rw [hn_eq]; simp only [pow_one]; ring
  have hsig_a1 : sigma 1 n = 510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
    rw [hsig_n]
    have sp : ∀ p, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
      have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
    rw [sp 71 hp_last_p, sp p1 hp1_p, sp p2 hp2_p, sp p3 hp3_p, sp p4 hp4_p, sp p5 hp5_p]
    ring
  have hdio : 17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      17344093 * (p1 * p2 * p3 * p4 * p5) + 1 := by
    rw [hsig_a1, hn_a1] at he30
    have hmul : 30 * (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
        30 * (17344093 * (p1 * p2 * p3 * p4 * p5) + 1) := by
      have hL : 30 * (17031168 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
          510935040 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
      have hR : 30 * (17344093 * (p1 * p2 * p3 * p4 * p5) + 1) =
          2 * (260161395 * (p1 * p2 * p3 * p4 * p5)) + 30 := by ring
      rw [hL, hR]; exact he30
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  by_cases hp1_lo_c : p1 ≤ 110
  ·
    have hchk4_0 : (List.range 38).all (fun i =>
        let q := 73 + i
        let Mq := 260161395 * q
        let Sq := 510935040 * (q + 1)
        if Nat.blt Sq (2 * Mq + 1) then
          let B := (4 * Sq) / (2 * Mq + 1 - Sq)
          Nat.ble 1000000000000000000000 (Mq * B * B * B * B)
        else true) = true := by rfl
    have hb4 : (if Nat.blt (510935040 * (p1 + 1)) (2 * (260161395 * p1) + 1) then
        Nat.ble 1000000000000000000000 ((260161395 * p1) * ((4 * (510935040 * (p1 + 1))) / (2 * (260161395 * p1) + 1 - 510935040 * (p1 + 1))) * ((4 * (510935040 * (p1 + 1))) / (2 * (260161395 * p1) + 1 - 510935040 * (p1 + 1))) * ((4 * (510935040 * (p1 + 1))) / (2 * (260161395 * p1) + 1 - 510935040 * (p1 + 1))) * ((4 * (510935040 * (p1 + 1))) / (2 * (260161395 * p1) + 1 - 510935040 * (p1 + 1))))
      else true) = true := by
      have h := List.all_eq_true.mp hchk4_0 (p1 - 73) (List.mem_range.mpr (by omega))
      dsimp only at h; rwa [show 73 + (p1 - 73) = p1 by omega] at h
    set Mp := 260161395 * p1
    set Sp := 510935040 * (p1 + 1)
    have hge30 : 30 ≤ p2 * p3 * p4 * p5 := by
      calc 30 ≤ 5 * 6 * 1 * 1 := by norm_num
        _ ≤ p2 * p3 * p4 * p5 := Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by omega) (by omega)) hp4_p.pos) hp5_p.pos
    have hle4 : Sp * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (2 * Mp + 1) * (p2 * p3 * p4 * p5) := by
      have h1 : Sp * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) = sigma 1 n := by
        rw [hsig_a1]; dsimp only [Sp]; ring
      have h2 : 2 * n + 30 ≤ (2 * Mp + 1) * (p2 * p3 * p4 * p5) := by
        rw [hn_a1]; dsimp only [Mp]
        calc 2 * (260161395 * (p1 * p2 * p3 * p4 * p5)) + 30
            = 2 * (260161395 * p1) * (p2 * p3 * p4 * p5) + 30 := by ring
          _ ≤ 2 * (260161395 * p1) * (p2 * p3 * p4 * p5) + p2 * p3 * p4 * p5 := Nat.add_le_add_left hge30 _
          _ = (2 * (260161395 * p1) + 1) * (p2 * p3 * p4 * p5) := by ring
      rw [h1, he30]; exact h2
    by_cases hlt : Sp < 2 * Mp + 1
    · have hblt : Nat.blt Sp (2 * Mp + 1) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt] at hb4
      simp only [Nat.ble_eq] at hb4
      set gap := 2 * Mp + 1 - Sp
      set B4 := (4 * Sp) / gap
      have hb4' : 10 ^ 21 ≤ Mp * B4 ^ 4 := by
        have : Mp * B4 ^ 4 = Mp * B4 * B4 * B4 * B4 := by ring
        rw [this]; exact le_trans (by norm_num) hb4
      have hB4_pos : 0 < B4 :=
        Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hb4')
      have hB4_sm : (2 * Mp + 1) * B4 ≤ (B4 + 4) * Sp := by
        have hdm : gap * B4 ≤ 4 * Sp := Nat.mul_div_le (4 * Sp) gap
        have : gap * B4 + Sp * B4 = (2 * Mp + 1) * B4 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
        linarith
      have hbound : Mp * (p2 * p3 * p4 * p5) < 10 ^ 21 := by
        have : Mp * (p2 * p3 * p4 * p5) = n := by rw [hn_a1]; dsimp only [Mp]; ring
        rwa [this]
      exact contra_4_gen (M_vol := Mp) (M_sig := Mp) (S_M := Sp) (B := B4)
        hB4_pos hb4' hB4_sm hp2_p.pos
        (le_trans (Nat.le_add_right p2 2) hp3_ge)
        (le_trans (Nat.le_add_right p3 2) hp4_ge)
        (le_trans (Nat.le_add_right p4 2) hp5_ge)
        hbound hle4
    · have hge : 2 * Mp + 1 ≤ Sp := Nat.le_of_not_lt hlt
      have hlt_s : p2 * p3 * p4 * p5 < (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
        have h23 : p2 * p3 < (p2 + 1) * (p3 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p2) (Nat.lt_succ_self p3)
        have h45 : p4 * p5 < (p4 + 1) * (p5 + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self p4) (Nat.lt_succ_self p5)
        calc p2 * p3 * p4 * p5 = (p2 * p3) * (p4 * p5) := by ring
          _ < ((p2 + 1) * (p3 + 1)) * ((p4 + 1) * (p5 + 1)) := Nat.mul_lt_mul'' h23 h45
          _ = _ := by ring
      have hgt4 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hge)
        (Nat.mul_lt_mul_of_pos_left hlt_s (Nat.lt_of_lt_of_le (Nat.succ_pos _) hge))
      exact absurd (lt_of_le_of_lt hle4 hgt4) (Nat.lt_irrefl _)
  have hp1_hi : 113 ≤ p1 := by
    have hnot : ∀ x, 111 ≤ x → x ≤ 112 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p1 (Nat.lt_of_not_ge hp1_lo_c) hle hp1_p)
  have hnvol : 260161395 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by rwa [← hn_a1]
  have hvol : p1 * p2 * p3 * p4 * p5 < 3843767827276 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hnvol (by norm_num : 10 ^ 21 ≤ 260161395 * 3843767827276))
  have hp1_le : p1 ≤ 263 :=
    p1_le_max hp1_p hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hvol hdio
  have hp2_hi : p2 ≤ 719 := by
    by_contra hgt
    have hp2_cut : 725 ≤ p2 := by
      have hnot : ∀ x, 720 ≤ x → x ≤ 724 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hle_p : 113 * 725 * (725 + 2) * (725 + 4) * (725 + 6) ≤
        p1 * p2 * p3 * p4 * p5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_cut)
        (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge) 2) hp4_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge) 2) hp4_ge) 2) hp5_ge)
    have hbig : 3843767827276 ≤ 113 * 725 * (725 + 2) * (725 + 4) * (725 + 6) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp3_hi : p3 ≤ 719 := by
    by_contra hgt
    have hp2_next : 127 ≤ p2 := by
      have hnot : ∀ x, 115 ≤ x → x ≤ 126 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (le_trans (Nat.add_le_add_right hp1_hi 2) hp2_ge) hle hp2_p)
    have hp3_cut : 725 ≤ p3 := by
      have hnot : ∀ x, 720 ≤ x → x ≤ 724 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
    have hle_p : 113 * 127 * 725 * (725 + 2) * (725 + 4) ≤
        p1 * p2 * p3 * p4 * p5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_cut)
        (le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge) 2) hp5_ge)
    have hbig : 3843767827276 ≤ 113 * 127 * 725 * (725 + 2) * (725 + 4) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp1_in : p1 ∈ [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by
    have hm := mem_primesAll hp1_p hp1_hi (le_trans hp1_le (by norm_num : 263 ≤ 719))
    have hf : p1 ∈ primesAll.filter (fun x => Nat.ble x 263) :=
      List.mem_filter.mpr ⟨hm, Nat.ble_eq.mpr hp1_le⟩
    have heq : primesAll.filter (fun x => Nat.ble x 263) = [113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] := by rfl
    rwa [heq] at hf
  have hchk : checkP1 p1 (primesAll.filter (fun y => Nat.blt p1 y)) = true := by
    have hp1_eqs : p1 = 113 ∨ p1 = 127 ∨ p1 = 131 ∨ p1 = 137 ∨ p1 = 139 ∨ p1 = 149 ∨ p1 = 151 ∨ p1 = 157 ∨ p1 = 163 ∨ p1 = 167 ∨ p1 = 173 ∨ p1 = 179 ∨ p1 = 181 ∨ p1 = 191 ∨ p1 = 193 ∨ p1 = 197 ∨ p1 = 199 ∨ p1 = 211 ∨ p1 = 223 ∨ p1 = 227 ∨ p1 = 229 ∨ p1 = 233 ∨ p1 = 239 ∨ p1 = 241 ∨ p1 = 251 ∨ p1 = 257 ∨ p1 = 263 := by simpa using hp1_in
    rcases hp1_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact check_p1_113
    · exact check_p1_127
    · exact check_p1_131
    · exact check_p1_137
    · exact check_p1_139
    · exact check_p1_149
    · exact check_p1_151
    · exact check_p1_157
    · exact check_p1_163
    · exact check_p1_167
    · exact check_p1_173
    · exact check_p1_179
    · exact check_p1_181
    · exact check_p1_191
    · exact check_p1_193
    · exact check_p1_197
    · exact check_p1_199
    · exact check_p1_211
    · exact check_p1_223
    · exact check_p1_227
    · exact check_p1_229
    · exact check_p1_233
    · exact check_p1_239
    · exact check_p1_241
    · exact check_p1_251
    · exact check_p1_257
    · exact check_p1_263
  have hp2_lo : 113 ≤ p2 := le_trans hp1_hi (le_trans (Nat.le_add_right p1 2) hp2_ge)
  have hp3_lo : 113 ≤ p3 := le_trans hp2_lo (le_trans (Nat.le_add_right p2 2) hp3_ge)
  have hp4_lo : 113 ≤ p4 := le_trans hp3_lo (le_trans (Nat.le_add_right p3 2) hp4_ge)
  have h12_lt : p1 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
  exact checkP1_sound hchk (primesAll_sorted.filter _)
    (fun x hx hle => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr (lt_of_lt_of_le h12_lt hle)⟩)
    hp2_p hp3_p hp4_p hp2_lo hp2_hi hp3_lo hp3_hi hp4_lo
    hp2_ge hp3_ge hp4_ge hp5_ge hvol hnvol hdio
