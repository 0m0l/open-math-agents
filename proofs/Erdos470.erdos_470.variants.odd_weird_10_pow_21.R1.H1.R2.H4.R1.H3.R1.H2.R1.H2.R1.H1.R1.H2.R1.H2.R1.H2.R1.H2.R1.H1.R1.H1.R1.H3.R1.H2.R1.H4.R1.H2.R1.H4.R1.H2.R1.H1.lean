import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Proof of `H1` under `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1`

Closed box `[(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(59,1,true),(61,1,true)], 65, 5`.
1. Since `15 ∣ n` with `n` odd and `60 ∣ σ(n)`, `σ(n) - 2n ≡ 30 (mod 60)`.
   Proper divisors of `85215 = 3·5·13·19·23` cover `[50, 76015]` via kernel-`rfl`
   `checkSubTbl` (`l0TblA/B/C`) + `covers_greedy`; iterating
   `covers_mul_prime_pow` forces `σ(n) = 2n + 30`.
2. Pure `ℕ` 5-variable AM-GM (`contra_5_gen`) rules out all `e ≥ 2` (if unfixed) and all
   `e = 1` with any exponent `a_i ≥ 2`.
3. Per-integer 4-variable AM-GM (`contra_4_gen`) rules out `p1 ≤ 73` (when applicable).
4. Kernel-`rfl` `contra_3` / `contra_2` / `d ∣ (A - 1)` checks over `144` primes
   `[79, 977]` eliminate every remaining tuple (`p4_cut = 981`).
-/

namespace OMA.P_E470_Full_59_61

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

private def primesAll : List ℕ := [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977]

private lemma primesAll_cb_0 :
    (List.range 60).all (fun i =>
      let x := 79 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_1 :
    (List.range 60).all (fun i =>
      let x := 139 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_2 :
    (List.range 60).all (fun i =>
      let x := 199 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_3 :
    (List.range 60).all (fun i =>
      let x := 259 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_4 :
    (List.range 60).all (fun i =>
      let x := 319 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_5 :
    (List.range 60).all (fun i =>
      let x := 379 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_6 :
    (List.range 60).all (fun i =>
      let x := 439 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_7 :
    (List.range 60).all (fun i =>
      let x := 499 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_8 :
    (List.range 60).all (fun i =>
      let x := 559 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_9 :
    (List.range 60).all (fun i =>
      let x := 619 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_10 :
    (List.range 60).all (fun i =>
      let x := 679 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_11 :
    (List.range 60).all (fun i =>
      let x := 739 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_12 :
    (List.range 60).all (fun i =>
      let x := 799 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_13 :
    (List.range 60).all (fun i =>
      let x := 859 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl
private lemma primesAll_cb_14 :
    (List.range 59).all (fun i =>
      let x := 919 + i
      Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by rfl

private lemma mem_primesAll {x : ℕ} (hx : x.Prime) (hlo : 79 ≤ x) (hhi : x ≤ 977) :
    x ∈ primesAll := by
  have hb : (Nat.beq (x % 2) 0 || Nat.beq (x % 3) 0 || Nat.beq (x % 5) 0 || Nat.beq (x % 7) 0 || Nat.beq (x % 11) 0 || Nat.beq (x % 13) 0 || Nat.beq (x % 17) 0 || Nat.beq (x % 19) 0 || Nat.beq (x % 23) 0 || Nat.beq (x % 29) 0 || Nat.beq (x % 31) 0 || primesAll.contains x) = true := by
    by_cases hc0 : x ≤ 138
    · have hb := List.all_eq_true.mp primesAll_cb_0 (x - 79) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 79 + (x - 79) = x by omega] at hb
    by_cases hc1 : x ≤ 198
    · have hb := List.all_eq_true.mp primesAll_cb_1 (x - 139) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 139 + (x - 139) = x by omega] at hb
    by_cases hc2 : x ≤ 258
    · have hb := List.all_eq_true.mp primesAll_cb_2 (x - 199) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 199 + (x - 199) = x by omega] at hb
    by_cases hc3 : x ≤ 318
    · have hb := List.all_eq_true.mp primesAll_cb_3 (x - 259) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 259 + (x - 259) = x by omega] at hb
    by_cases hc4 : x ≤ 378
    · have hb := List.all_eq_true.mp primesAll_cb_4 (x - 319) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 319 + (x - 319) = x by omega] at hb
    by_cases hc5 : x ≤ 438
    · have hb := List.all_eq_true.mp primesAll_cb_5 (x - 379) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 379 + (x - 379) = x by omega] at hb
    by_cases hc6 : x ≤ 498
    · have hb := List.all_eq_true.mp primesAll_cb_6 (x - 439) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 439 + (x - 439) = x by omega] at hb
    by_cases hc7 : x ≤ 558
    · have hb := List.all_eq_true.mp primesAll_cb_7 (x - 499) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 499 + (x - 499) = x by omega] at hb
    by_cases hc8 : x ≤ 618
    · have hb := List.all_eq_true.mp primesAll_cb_8 (x - 559) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 559 + (x - 559) = x by omega] at hb
    by_cases hc9 : x ≤ 678
    · have hb := List.all_eq_true.mp primesAll_cb_9 (x - 619) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 619 + (x - 619) = x by omega] at hb
    by_cases hc10 : x ≤ 738
    · have hb := List.all_eq_true.mp primesAll_cb_10 (x - 679) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 679 + (x - 679) = x by omega] at hb
    by_cases hc11 : x ≤ 798
    · have hb := List.all_eq_true.mp primesAll_cb_11 (x - 739) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 739 + (x - 739) = x by omega] at hb
    by_cases hc12 : x ≤ 858
    · have hb := List.all_eq_true.mp primesAll_cb_12 (x - 799) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 799 + (x - 799) = x by omega] at hb
    by_cases hc13 : x ≤ 918
    · have hb := List.all_eq_true.mp primesAll_cb_13 (x - 859) (List.mem_range.mpr (by omega))
      dsimp only at hb; rwa [show 859 + (x - 859) = x by omega] at hb
    have hb := List.all_eq_true.mp primesAll_cb_14 (x - 919) (List.mem_range.mpr (by omega))
    dsimp only at hb; rwa [show 919 + (x - 919) = x by omega] at hb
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
  ok4_b 3260634391962 3260634391961 pp4 (19998720 * sp4) (20445919 * pp4) p4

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
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) : False :=
  ok4_core (lim_succ := 3260634391962) (lim := 3260634391961) (pp4 := p1 * p2 * p3 * p4)
    (A := 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)))
    (B := 20445919 * (p1 * p2 * p3 * p4))
    (by norm_num)
    (Nat.pos_of_ne_zero (fun h0 => by
      have hm : (p1 * p2 * p3 * p4 * p5) = 0 := by rw [h0, zero_mul]
      rw [hm] at hdio
      have hmod := congrArg (· % 19998720) hdio
      norm_num [Nat.mul_mod_right] at hmod))
    (by
      have hpos : 1 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
      calc 2 ≤ 19998720 * 1 := by norm_num
        _ ≤ 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := Nat.mul_le_mul_left _ hpos)
    h45 hvol (by
      calc _ = 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
        _ = 20445919 * (p1 * p2 * p3 * p4 * p5) + 1 := hdio
        _ = _ := by ring) hok

private def checkP3 (p1 p2 p3 : ℕ) (ps : List ℕ) : Bool :=
  let pp3 := p1 * p2 * p3
  let sp3 := (p1 + 1) * (p2 + 1) * (p3 + 1)
  let Mp3 := 306688785 * pp3
  let Sp3 := 599961600 * sp3
  let c2 :=
    if Nat.blt Sp3 (2 * Mp3 + 1) then
      let B2 := (2 * Sp3) / (2 * Mp3 + 1 - Sp3)
      Nat.ble 1000000000000000000000 (Mp3 * B2 * B2)
    else true
  Nat.ble 3260634391962 (pp3 * (p3 + 2) * (p3 + 4)) ||
  Nat.ble (19998720 * sp3 * (p3 + 3) * (p3 + 5)) (20445919 * pp3 * (p3 + 2) * (p3 + 4)) ||
  c2 ||
  ((Nat.ble 3260634391962 (pp3 * 981 * (981 + 2)) ||
    Nat.ble (19998720 * sp3 * (981 + 1) * (981 + 3))
      (20445919 * pp3 * 981 * (981 + 2))) &&
   ps.all (fun p4 => ok4 p1 p2 p3 p4))

private def checkP2 (p1 p2 : ℕ) (ps : List ℕ) : Bool :=
  let pp2 := p1 * p2
  let sp2 := (p1 + 1) * (p2 + 1)
  let Mp2 := 306688785 * pp2
  let Sp2 := 599961600 * sp2
  let c3 :=
    if Nat.blt Sp2 (2 * Mp2 + 1) then
      let B3 := (3 * Sp2) / (2 * Mp2 + 1 - Sp2)
      Nat.ble 1000000000000000000000 (Mp2 * B3 * B3 * B3)
    else true
  Nat.ble 3260634391962 (pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
  Nat.ble (19998720 * sp2 * (p2 + 3) * (p2 + 5) * (p2 + 7))
    (20445919 * pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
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
    (hp4_in : p4 ≤ 977 → p4 ∈ ps)
    (hp4_p : p4.Prime)
    (hp4_lo : 79 ≤ p4)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hnvol : 306688785 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
  dsimp only [checkP3] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ((hvol3 | hab3) | hc2) | ⟨hcut, hall⟩
  · have hle_v : p1 * p2 * p3 * (p3 + 2) * (p3 + 4) ≤ p1 * p2 * p3 * p4 * p5 := by
      have := Nat.mul_le_mul h34 (show p3 + 4 ≤ p5 by omega)
      calc _ = (p1 * p2 * p3) * ((p3 + 2) * (p3 + 4)) := by ring
        _ ≤ (p1 * p2 * p3) * (p4 * p5) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    exact absurd (lt_of_le_of_lt (le_trans hvol3 hle_v) hvol) (Nat.lt_irrefl _)
  · have hm := abund_mono_2 (A := 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1)))
      (B := 20445919 * (p1 * p2 * p3)) (x := p3 + 2) (u := p3 + 4) (y := p4) (v := p5)
      (by omega) (by omega) h34 (by omega)
      (by
        calc _ = 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) * (p3 + 3) * (p3 + 5) := by ring
          _ ≤ 20445919 * (p1 * p2 * p3) * (p3 + 2) * (p3 + 4) := hab3
          _ = _ := by ring)
    have hle_d : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        20445919 * (p1 * p2 * p3 * p4 * p5) := by
      calc _ = (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * ((p4 + 1) * (p5 + 1)) := by ring
        _ ≤ (20445919 * (p1 * p2 * p3)) * (p4 * p5) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  · set Mp3 := 306688785 * (p1 * p2 * p3)
    set Sp3 := 599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1))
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
        have hS : 30 * (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
            Sp3 * ((p4 + 1) * (p5 + 1)) := by dsimp only [Sp3]; ring
        have hM : 30 * (20445919 * (p1 * p2 * p3 * p4 * p5) + 1) =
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
      have hS : 30 * (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
          Sp3 * ((p4 + 1) * (p5 + 1)) := by dsimp only [Sp3]; ring
      have hM : 30 * (20445919 * (p1 * p2 * p3 * p4 * p5) + 1) =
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
  · have hp4_le : p4 ≤ 977 := by
      by_contra hgt
      have hp4_cut : 981 ≤ p4 := by
        have hnot : ∀ x, 978 ≤ x → x ≤ 980 → ¬ x.Prime := by
          intro x a b; interval_cases x <;> norm_num
        by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
      rcases hcut with hv4 | ha4
      · have hle_v : p1 * p2 * p3 * 981 * (981 + 2) ≤ p1 * p2 * p3 * p4 * p5 := by
          have := Nat.mul_le_mul hp4_cut (show 981 + 2 ≤ p5 by omega)
          calc _ = (p1 * p2 * p3) * (981 * (981 + 2)) := by ring
            _ ≤ (p1 * p2 * p3) * (p4 * p5) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        exact absurd (lt_of_le_of_lt (le_trans hv4 hle_v) hvol) (Nat.lt_irrefl _)
      · have hm := abund_mono_2 (A := 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1)))
          (B := 20445919 * (p1 * p2 * p3)) (x := 981) (u := 981 + 2) (y := p4) (v := p5)
          (by norm_num) (by norm_num) hp4_cut
          (le_trans (Nat.add_le_add_right hp4_cut 2) h45)
          (by
            calc _ = 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) * (981 + 1) * (981 + 3) := by ring
              _ ≤ 20445919 * (p1 * p2 * p3) * 981 * (981 + 2) := ha4
              _ = _ := by ring)
        have hle_d : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
            20445919 * (p1 * p2 * p3 * p4 * p5) := by
          calc _ = (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * ((p4 + 1) * (p5 + 1)) := by ring
            _ ≤ (20445919 * (p1 * p2 * p3)) * (p4 * p5) := hm
            _ = _ := by ring
        rw [hdio] at hle_d
        exact Nat.not_succ_le_self _ hle_d
    exact ok4_sound (List.all_eq_true.mp hall p4 (hp4_in hp4_le)) h45 hvol hdio

private lemma checkP2_go_sound {p1 p2 p3 p4 p5 : ℕ} {ps : List ℕ}
    (hok : checkP2.go p1 p2 ps = true)
    (hp3_in : p3 ∈ ps)
    (hsort : ps.Pairwise (· < ·))
    (hp4_all : ∀ x, x ∈ primesAll → p4 ≤ x → x ∈ ps)
    (hp4_prime : p4.Prime) (hp4_lo : 79 ≤ p4)
    (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hnvol : 306688785 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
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
    (hp3_lo : 79 ≤ p3) (hp3_hi : p3 ≤ 977)
    (hp4_lo : 79 ≤ p4)
    (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hnvol : 306688785 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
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
  · have hm := abund_mono_3 (A := 19998720 * ((p1 + 1) * (p2 + 1)))
      (B := 20445919 * (p1 * p2)) (x1 := p2 + 2) (x2 := p2 + 4) (x3 := p2 + 6)
      (y1 := p3) (y2 := p4) (y3 := p5) (by omega) (by omega) (by omega) h23 (by omega) (by omega)
      (by
        calc _ = 19998720 * ((p1 + 1) * (p2 + 1)) * (p2 + 3) * (p2 + 5) * (p2 + 7) := by ring
          _ ≤ 20445919 * (p1 * p2) * (p2 + 2) * (p2 + 4) * (p2 + 6) := hab2
          _ = _ := by ring)
    have hle_d : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        20445919 * (p1 * p2 * p3 * p4 * p5) := by
      calc _ = (19998720 * ((p1 + 1) * (p2 + 1))) * ((p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
        _ ≤ (20445919 * (p1 * p2)) * (p3 * p4 * p5) := hm
        _ = _ := by ring
    rw [hdio] at hle_d
    exact Nat.not_succ_le_self _ hle_d
  · set Mp2 := 306688785 * (p1 * p2)
    set Sp2 := 599961600 * ((p1 + 1) * (p2 + 1))
    have hmul := congrArg (30 * ·) hdio
    have hS : 30 * (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
        Sp2 * ((p3 + 1) * (p4 + 1) * (p5 + 1)) := by dsimp only [Sp2]; ring
    have hM : 30 * (20445919 * (p1 * p2 * p3 * p4 * p5) + 1) =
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
    (hp2_lo : 79 ≤ p2) (hp2_hi : p2 ≤ 977)
    (hp3_lo : 79 ≤ p3) (hp3_hi : p3 ≤ 977)
    (hp4_lo : 79 ≤ p4)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hnvol : 306688785 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) : False := by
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

private def checkP2_skip (p1 p2 : ℕ) : Bool :=
  let pp2 := p1 * p2
  let sp2 := (p1 + 1) * (p2 + 1)
  let Mp2 := 306688785 * pp2
  let Sp2 := 599961600 * sp2
  let c3 :=
    if Nat.blt Sp2 (2 * Mp2 + 1) then
      let B3 := (3 * Sp2) / (2 * Mp2 + 1 - Sp2)
      Nat.ble 1000000000000000000000 (Mp2 * B3 * B3 * B3)
    else true
  Nat.ble 3260634391962 (pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
  Nat.ble (19998720 * sp2 * (p2 + 3) * (p2 + 5) * (p2 + 7))
    (20445919 * pp2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
  c3

private lemma checkP2_of_skip {p1 p2 : ℕ} {ps : List ℕ}
    (h : checkP2_skip p1 p2 = true) : checkP2 p1 p2 ps = true := by
  dsimp only [checkP2, checkP2_skip] at h ⊢
  rw [h, Bool.true_or]
private lemma skip_p1_79 :
    ((primesAll.filter (fun x => Nat.blt 79 x)).filter (fun y => !([83, 89, 97, 101, 103, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 79 p2) = true := by rfl
private lemma ck_79_83 : checkP2 79 83 (primesAll.filter (fun x => Nat.blt 83 x)) = true := by rfl
private lemma ck_79_89 : checkP2 79 89 (primesAll.filter (fun x => Nat.blt 89 x)) = true := by rfl
private lemma ck_79_97 : checkP2 79 97 (primesAll.filter (fun x => Nat.blt 97 x)) = true := by rfl
private lemma ck_79_101 : checkP2 79 101 (primesAll.filter (fun x => Nat.blt 101 x)) = true := by rfl
private lemma ck_79_103 : checkP2 79 103 (primesAll.filter (fun x => Nat.blt 103 x)) = true := by rfl
private lemma ck_79_241 : checkP2 79 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_79_251 : checkP2 79 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_79_257 : checkP2 79 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_79_263 : checkP2 79 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_79_269 : checkP2 79 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_79_271 : checkP2 79 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_79_277 : checkP2 79 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_79_281 : checkP2 79 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_79_283 : checkP2 79 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_79_293 : checkP2 79 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_79_307 : checkP2 79 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_79_311 : checkP2 79 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_79_313 : checkP2 79 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_79_317 : checkP2 79 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma ck_79_331 : checkP2 79 331 (primesAll.filter (fun x => Nat.blt 331 x)) = true := by rfl
private lemma ck_79_337 : checkP2 79 337 (primesAll.filter (fun x => Nat.blt 337 x)) = true := by rfl
private lemma ck_79_347 : checkP2 79 347 (primesAll.filter (fun x => Nat.blt 347 x)) = true := by rfl
private lemma ck_79_349 : checkP2 79 349 (primesAll.filter (fun x => Nat.blt 349 x)) = true := by rfl
private lemma ck_79_353 : checkP2 79 353 (primesAll.filter (fun x => Nat.blt 353 x)) = true := by rfl
private lemma ck_79_359 : checkP2 79 359 (primesAll.filter (fun x => Nat.blt 359 x)) = true := by rfl
private lemma ck_79_367 : checkP2 79 367 (primesAll.filter (fun x => Nat.blt 367 x)) = true := by rfl
private lemma ck_79_373 : checkP2 79 373 (primesAll.filter (fun x => Nat.blt 373 x)) = true := by rfl
private lemma ck_79_379 : checkP2 79 379 (primesAll.filter (fun x => Nat.blt 379 x)) = true := by rfl
private lemma ck_79_383 : checkP2 79 383 (primesAll.filter (fun x => Nat.blt 383 x)) = true := by rfl
private lemma ck_79_389 : checkP2 79 389 (primesAll.filter (fun x => Nat.blt 389 x)) = true := by rfl
private lemma ck_79_397 : checkP2 79 397 (primesAll.filter (fun x => Nat.blt 397 x)) = true := by rfl
private lemma ck_79_401 : checkP2 79 401 (primesAll.filter (fun x => Nat.blt 401 x)) = true := by rfl
private lemma ck_79_409 : checkP2 79 409 (primesAll.filter (fun x => Nat.blt 409 x)) = true := by rfl
private lemma skip_p1_83 :
    ((primesAll.filter (fun x => Nat.blt 83 x)).filter (fun y => !([89, 97, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 83 p2) = true := by rfl
private lemma ck_83_89 : checkP2 83 89 (primesAll.filter (fun x => Nat.blt 89 x)) = true := by rfl
private lemma ck_83_97 : checkP2 83 97 (primesAll.filter (fun x => Nat.blt 97 x)) = true := by rfl
private lemma ck_83_211 : checkP2 83 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_83_223 : checkP2 83 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_83_227 : checkP2 83 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_83_229 : checkP2 83 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_83_233 : checkP2 83 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_83_239 : checkP2 83 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_83_241 : checkP2 83 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_83_251 : checkP2 83 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_83_257 : checkP2 83 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_83_263 : checkP2 83 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_83_269 : checkP2 83 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_83_271 : checkP2 83 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_83_277 : checkP2 83 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_83_281 : checkP2 83 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_83_283 : checkP2 83 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_83_293 : checkP2 83 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_83_307 : checkP2 83 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_83_311 : checkP2 83 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_83_313 : checkP2 83 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_83_317 : checkP2 83 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma ck_83_331 : checkP2 83 331 (primesAll.filter (fun x => Nat.blt 331 x)) = true := by rfl
private lemma ck_83_337 : checkP2 83 337 (primesAll.filter (fun x => Nat.blt 337 x)) = true := by rfl
private lemma ck_83_347 : checkP2 83 347 (primesAll.filter (fun x => Nat.blt 347 x)) = true := by rfl
private lemma ck_83_349 : checkP2 83 349 (primesAll.filter (fun x => Nat.blt 349 x)) = true := by rfl
private lemma ck_83_353 : checkP2 83 353 (primesAll.filter (fun x => Nat.blt 353 x)) = true := by rfl
private lemma ck_83_359 : checkP2 83 359 (primesAll.filter (fun x => Nat.blt 359 x)) = true := by rfl
private lemma ck_83_367 : checkP2 83 367 (primesAll.filter (fun x => Nat.blt 367 x)) = true := by rfl
private lemma ck_83_373 : checkP2 83 373 (primesAll.filter (fun x => Nat.blt 373 x)) = true := by rfl
private lemma ck_83_379 : checkP2 83 379 (primesAll.filter (fun x => Nat.blt 379 x)) = true := by rfl
private lemma ck_83_383 : checkP2 83 383 (primesAll.filter (fun x => Nat.blt 383 x)) = true := by rfl
private lemma ck_83_389 : checkP2 83 389 (primesAll.filter (fun x => Nat.blt 389 x)) = true := by rfl
private lemma skip_p1_89 :
    ((primesAll.filter (fun x => Nat.blt 89 x)).filter (fun y => !([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 89 p2) = true := by rfl
private lemma ck_89_167 : checkP2 89 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_89_173 : checkP2 89 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_89_179 : checkP2 89 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_89_181 : checkP2 89 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_89_191 : checkP2 89 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_89_193 : checkP2 89 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_89_197 : checkP2 89 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_89_199 : checkP2 89 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_89_211 : checkP2 89 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_89_223 : checkP2 89 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_89_227 : checkP2 89 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_89_229 : checkP2 89 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_89_233 : checkP2 89 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_89_239 : checkP2 89 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_89_241 : checkP2 89 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_89_251 : checkP2 89 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_89_257 : checkP2 89 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_89_263 : checkP2 89 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_89_269 : checkP2 89 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_89_271 : checkP2 89 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_89_277 : checkP2 89 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_89_281 : checkP2 89 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_89_283 : checkP2 89 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_89_293 : checkP2 89 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_89_307 : checkP2 89 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_89_311 : checkP2 89 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_89_313 : checkP2 89 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_89_317 : checkP2 89 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma ck_89_331 : checkP2 89 331 (primesAll.filter (fun x => Nat.blt 331 x)) = true := by rfl
private lemma ck_89_337 : checkP2 89 337 (primesAll.filter (fun x => Nat.blt 337 x)) = true := by rfl
private lemma ck_89_347 : checkP2 89 347 (primesAll.filter (fun x => Nat.blt 347 x)) = true := by rfl
private lemma ck_89_349 : checkP2 89 349 (primesAll.filter (fun x => Nat.blt 349 x)) = true := by rfl
private lemma ck_89_353 : checkP2 89 353 (primesAll.filter (fun x => Nat.blt 353 x)) = true := by rfl
private lemma ck_89_359 : checkP2 89 359 (primesAll.filter (fun x => Nat.blt 359 x)) = true := by rfl
private lemma skip_p1_97 :
    ((primesAll.filter (fun x => Nat.blt 97 x)).filter (fun y => !([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 97 p2) = true := by rfl
private lemma ck_97_149 : checkP2 97 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_97_151 : checkP2 97 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_97_157 : checkP2 97 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_97_163 : checkP2 97 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_97_167 : checkP2 97 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_97_173 : checkP2 97 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_97_179 : checkP2 97 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_97_181 : checkP2 97 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_97_191 : checkP2 97 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_97_193 : checkP2 97 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_97_197 : checkP2 97 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_97_199 : checkP2 97 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_97_211 : checkP2 97 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_97_223 : checkP2 97 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_97_227 : checkP2 97 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_97_229 : checkP2 97 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_97_233 : checkP2 97 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_97_239 : checkP2 97 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_97_241 : checkP2 97 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_97_251 : checkP2 97 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_97_257 : checkP2 97 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_97_263 : checkP2 97 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_97_269 : checkP2 97 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_97_271 : checkP2 97 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_97_277 : checkP2 97 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_97_281 : checkP2 97 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_97_283 : checkP2 97 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_97_293 : checkP2 97 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_97_307 : checkP2 97 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_97_311 : checkP2 97 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_97_313 : checkP2 97 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_97_317 : checkP2 97 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma ck_97_331 : checkP2 97 331 (primesAll.filter (fun x => Nat.blt 331 x)) = true := by rfl
private lemma skip_p1_101 :
    ((primesAll.filter (fun x => Nat.blt 101 x)).filter (fun y => !([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 101 p2) = true := by rfl
private lemma ck_101_137 : checkP2 101 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_101_139 : checkP2 101 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_101_149 : checkP2 101 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_101_151 : checkP2 101 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_101_157 : checkP2 101 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_101_163 : checkP2 101 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_101_167 : checkP2 101 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_101_173 : checkP2 101 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_101_179 : checkP2 101 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_101_181 : checkP2 101 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_101_191 : checkP2 101 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_101_193 : checkP2 101 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_101_197 : checkP2 101 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_101_199 : checkP2 101 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_101_211 : checkP2 101 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_101_223 : checkP2 101 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_101_227 : checkP2 101 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_101_229 : checkP2 101 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_101_233 : checkP2 101 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_101_239 : checkP2 101 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_101_241 : checkP2 101 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_101_251 : checkP2 101 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_101_257 : checkP2 101 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_101_263 : checkP2 101 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_101_269 : checkP2 101 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_101_271 : checkP2 101 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_101_277 : checkP2 101 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_101_281 : checkP2 101 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_101_283 : checkP2 101 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_101_293 : checkP2 101 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_101_307 : checkP2 101 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_101_311 : checkP2 101 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_101_313 : checkP2 101 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_101_317 : checkP2 101 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma skip_p1_103 :
    ((primesAll.filter (fun x => Nat.blt 103 x)).filter (fun y => !([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 103 p2) = true := by rfl
private lemma ck_103_131 : checkP2 103 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma ck_103_137 : checkP2 103 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_103_139 : checkP2 103 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_103_149 : checkP2 103 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_103_151 : checkP2 103 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_103_157 : checkP2 103 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_103_163 : checkP2 103 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_103_167 : checkP2 103 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_103_173 : checkP2 103 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_103_179 : checkP2 103 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_103_181 : checkP2 103 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_103_191 : checkP2 103 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_103_193 : checkP2 103 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_103_197 : checkP2 103 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_103_199 : checkP2 103 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_103_211 : checkP2 103 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_103_223 : checkP2 103 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_103_227 : checkP2 103 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_103_229 : checkP2 103 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_103_233 : checkP2 103 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_103_239 : checkP2 103 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_103_241 : checkP2 103 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_103_251 : checkP2 103 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_103_257 : checkP2 103 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_103_263 : checkP2 103 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_103_269 : checkP2 103 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_103_271 : checkP2 103 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_103_277 : checkP2 103 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_103_281 : checkP2 103 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_103_283 : checkP2 103 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_103_293 : checkP2 103 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_103_307 : checkP2 103 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma ck_103_311 : checkP2 103 311 (primesAll.filter (fun x => Nat.blt 311 x)) = true := by rfl
private lemma ck_103_313 : checkP2 103 313 (primesAll.filter (fun x => Nat.blt 313 x)) = true := by rfl
private lemma ck_103_317 : checkP2 103 317 (primesAll.filter (fun x => Nat.blt 317 x)) = true := by rfl
private lemma skip_p1_107 :
    ((primesAll.filter (fun x => Nat.blt 107 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 107 p2) = true := by rfl
private lemma ck_107_127 : checkP2 107 127 (primesAll.filter (fun x => Nat.blt 127 x)) = true := by rfl
private lemma ck_107_131 : checkP2 107 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma ck_107_137 : checkP2 107 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_107_139 : checkP2 107 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_107_149 : checkP2 107 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_107_151 : checkP2 107 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_107_157 : checkP2 107 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_107_163 : checkP2 107 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_107_167 : checkP2 107 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_107_173 : checkP2 107 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_107_179 : checkP2 107 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_107_181 : checkP2 107 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_107_191 : checkP2 107 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_107_193 : checkP2 107 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_107_197 : checkP2 107 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_107_199 : checkP2 107 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_107_211 : checkP2 107 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_107_223 : checkP2 107 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_107_227 : checkP2 107 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_107_229 : checkP2 107 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_107_233 : checkP2 107 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_107_239 : checkP2 107 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_107_241 : checkP2 107 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_107_251 : checkP2 107 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_107_257 : checkP2 107 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_107_263 : checkP2 107 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_107_269 : checkP2 107 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_107_271 : checkP2 107 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_107_277 : checkP2 107 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_107_281 : checkP2 107 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_107_283 : checkP2 107 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_107_293 : checkP2 107 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma ck_107_307 : checkP2 107 307 (primesAll.filter (fun x => Nat.blt 307 x)) = true := by rfl
private lemma skip_p1_109 :
    ((primesAll.filter (fun x => Nat.blt 109 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 109 p2) = true := by rfl
private lemma ck_109_127 : checkP2 109 127 (primesAll.filter (fun x => Nat.blt 127 x)) = true := by rfl
private lemma ck_109_131 : checkP2 109 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma ck_109_137 : checkP2 109 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_109_139 : checkP2 109 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_109_149 : checkP2 109 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_109_151 : checkP2 109 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_109_157 : checkP2 109 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_109_163 : checkP2 109 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_109_167 : checkP2 109 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_109_173 : checkP2 109 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_109_179 : checkP2 109 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_109_181 : checkP2 109 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_109_191 : checkP2 109 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_109_193 : checkP2 109 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_109_197 : checkP2 109 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_109_199 : checkP2 109 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_109_211 : checkP2 109 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_109_223 : checkP2 109 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_109_227 : checkP2 109 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_109_229 : checkP2 109 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_109_233 : checkP2 109 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_109_239 : checkP2 109 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_109_241 : checkP2 109 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_109_251 : checkP2 109 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_109_257 : checkP2 109 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_109_263 : checkP2 109 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_109_269 : checkP2 109 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_109_271 : checkP2 109 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_109_277 : checkP2 109 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_109_281 : checkP2 109 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_109_283 : checkP2 109 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_109_293 : checkP2 109 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma skip_p1_113 :
    ((primesAll.filter (fun x => Nat.blt 113 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 113 p2) = true := by rfl
private lemma ck_113_127 : checkP2 113 127 (primesAll.filter (fun x => Nat.blt 127 x)) = true := by rfl
private lemma ck_113_131 : checkP2 113 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma ck_113_137 : checkP2 113 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_113_139 : checkP2 113 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_113_149 : checkP2 113 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_113_151 : checkP2 113 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_113_157 : checkP2 113 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_113_163 : checkP2 113 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_113_167 : checkP2 113 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_113_173 : checkP2 113 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_113_179 : checkP2 113 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_113_181 : checkP2 113 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_113_191 : checkP2 113 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_113_193 : checkP2 113 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_113_197 : checkP2 113 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_113_199 : checkP2 113 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_113_211 : checkP2 113 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_113_223 : checkP2 113 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_113_227 : checkP2 113 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_113_229 : checkP2 113 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_113_233 : checkP2 113 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_113_239 : checkP2 113 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_113_241 : checkP2 113 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_113_251 : checkP2 113 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_113_257 : checkP2 113 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_113_263 : checkP2 113 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_113_269 : checkP2 113 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_113_271 : checkP2 113 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma ck_113_277 : checkP2 113 277 (primesAll.filter (fun x => Nat.blt 277 x)) = true := by rfl
private lemma ck_113_281 : checkP2 113 281 (primesAll.filter (fun x => Nat.blt 281 x)) = true := by rfl
private lemma ck_113_283 : checkP2 113 283 (primesAll.filter (fun x => Nat.blt 283 x)) = true := by rfl
private lemma ck_113_293 : checkP2 113 293 (primesAll.filter (fun x => Nat.blt 293 x)) = true := by rfl
private lemma skip_p1_127 :
    ((primesAll.filter (fun x => Nat.blt 127 x)).filter (fun y => !([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 127 p2) = true := by rfl
private lemma ck_127_131 : checkP2 127 131 (primesAll.filter (fun x => Nat.blt 131 x)) = true := by rfl
private lemma ck_127_137 : checkP2 127 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_127_139 : checkP2 127 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_127_149 : checkP2 127 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_127_151 : checkP2 127 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_127_157 : checkP2 127 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_127_163 : checkP2 127 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_127_167 : checkP2 127 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_127_173 : checkP2 127 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_127_179 : checkP2 127 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_127_181 : checkP2 127 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_127_191 : checkP2 127 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_127_193 : checkP2 127 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_127_197 : checkP2 127 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_127_199 : checkP2 127 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_127_211 : checkP2 127 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_127_223 : checkP2 127 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_127_227 : checkP2 127 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_127_229 : checkP2 127 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_127_233 : checkP2 127 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_127_239 : checkP2 127 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_127_241 : checkP2 127 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_127_251 : checkP2 127 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_127_257 : checkP2 127 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_127_263 : checkP2 127 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_127_269 : checkP2 127 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_127_271 : checkP2 127 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma skip_p1_131 :
    ((primesAll.filter (fun x => Nat.blt 131 x)).filter (fun y => !([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 131 p2) = true := by rfl
private lemma ck_131_137 : checkP2 131 137 (primesAll.filter (fun x => Nat.blt 137 x)) = true := by rfl
private lemma ck_131_139 : checkP2 131 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_131_149 : checkP2 131 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_131_151 : checkP2 131 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_131_157 : checkP2 131 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_131_163 : checkP2 131 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_131_167 : checkP2 131 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_131_173 : checkP2 131 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_131_179 : checkP2 131 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_131_181 : checkP2 131 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_131_191 : checkP2 131 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_131_193 : checkP2 131 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_131_197 : checkP2 131 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_131_199 : checkP2 131 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_131_211 : checkP2 131 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_131_223 : checkP2 131 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_131_227 : checkP2 131 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_131_229 : checkP2 131 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_131_233 : checkP2 131 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_131_239 : checkP2 131 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_131_241 : checkP2 131 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_131_251 : checkP2 131 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_131_257 : checkP2 131 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_131_263 : checkP2 131 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma ck_131_269 : checkP2 131 269 (primesAll.filter (fun x => Nat.blt 269 x)) = true := by rfl
private lemma ck_131_271 : checkP2 131 271 (primesAll.filter (fun x => Nat.blt 271 x)) = true := by rfl
private lemma skip_p1_137 :
    ((primesAll.filter (fun x => Nat.blt 137 x)).filter (fun y => !([139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 137 p2) = true := by rfl
private lemma ck_137_139 : checkP2 137 139 (primesAll.filter (fun x => Nat.blt 139 x)) = true := by rfl
private lemma ck_137_149 : checkP2 137 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_137_151 : checkP2 137 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_137_157 : checkP2 137 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_137_163 : checkP2 137 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_137_167 : checkP2 137 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_137_173 : checkP2 137 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_137_179 : checkP2 137 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_137_181 : checkP2 137 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_137_191 : checkP2 137 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_137_193 : checkP2 137 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_137_197 : checkP2 137 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_137_199 : checkP2 137 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_137_211 : checkP2 137 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_137_223 : checkP2 137 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_137_227 : checkP2 137 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_137_229 : checkP2 137 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_137_233 : checkP2 137 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_137_239 : checkP2 137 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_137_241 : checkP2 137 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_137_251 : checkP2 137 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_137_257 : checkP2 137 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_137_263 : checkP2 137 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma skip_p1_139 :
    ((primesAll.filter (fun x => Nat.blt 139 x)).filter (fun y => !([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 139 p2) = true := by rfl
private lemma ck_139_149 : checkP2 139 149 (primesAll.filter (fun x => Nat.blt 149 x)) = true := by rfl
private lemma ck_139_151 : checkP2 139 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_139_157 : checkP2 139 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_139_163 : checkP2 139 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_139_167 : checkP2 139 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_139_173 : checkP2 139 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_139_179 : checkP2 139 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_139_181 : checkP2 139 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_139_191 : checkP2 139 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_139_193 : checkP2 139 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_139_197 : checkP2 139 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_139_199 : checkP2 139 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_139_211 : checkP2 139 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_139_223 : checkP2 139 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_139_227 : checkP2 139 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_139_229 : checkP2 139 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_139_233 : checkP2 139 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_139_239 : checkP2 139 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_139_241 : checkP2 139 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_139_251 : checkP2 139 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma ck_139_257 : checkP2 139 257 (primesAll.filter (fun x => Nat.blt 257 x)) = true := by rfl
private lemma ck_139_263 : checkP2 139 263 (primesAll.filter (fun x => Nat.blt 263 x)) = true := by rfl
private lemma skip_p1_149 :
    ((primesAll.filter (fun x => Nat.blt 149 x)).filter (fun y => !([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 149 p2) = true := by rfl
private lemma ck_149_151 : checkP2 149 151 (primesAll.filter (fun x => Nat.blt 151 x)) = true := by rfl
private lemma ck_149_157 : checkP2 149 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_149_163 : checkP2 149 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_149_167 : checkP2 149 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_149_173 : checkP2 149 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_149_179 : checkP2 149 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_149_181 : checkP2 149 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_149_191 : checkP2 149 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_149_193 : checkP2 149 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_149_197 : checkP2 149 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_149_199 : checkP2 149 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_149_211 : checkP2 149 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_149_223 : checkP2 149 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_149_227 : checkP2 149 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_149_229 : checkP2 149 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_149_233 : checkP2 149 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_149_239 : checkP2 149 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_149_241 : checkP2 149 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_149_251 : checkP2 149 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma skip_p1_151 :
    ((primesAll.filter (fun x => Nat.blt 151 x)).filter (fun y => !([157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 151 p2) = true := by rfl
private lemma ck_151_157 : checkP2 151 157 (primesAll.filter (fun x => Nat.blt 157 x)) = true := by rfl
private lemma ck_151_163 : checkP2 151 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_151_167 : checkP2 151 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_151_173 : checkP2 151 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_151_179 : checkP2 151 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_151_181 : checkP2 151 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_151_191 : checkP2 151 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_151_193 : checkP2 151 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_151_197 : checkP2 151 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_151_199 : checkP2 151 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_151_211 : checkP2 151 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_151_223 : checkP2 151 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_151_227 : checkP2 151 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_151_229 : checkP2 151 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_151_233 : checkP2 151 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_151_239 : checkP2 151 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_151_241 : checkP2 151 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma ck_151_251 : checkP2 151 251 (primesAll.filter (fun x => Nat.blt 251 x)) = true := by rfl
private lemma skip_p1_157 :
    ((primesAll.filter (fun x => Nat.blt 157 x)).filter (fun y => !([163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 157 p2) = true := by rfl
private lemma ck_157_163 : checkP2 157 163 (primesAll.filter (fun x => Nat.blt 163 x)) = true := by rfl
private lemma ck_157_167 : checkP2 157 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_157_173 : checkP2 157 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_157_179 : checkP2 157 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_157_181 : checkP2 157 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_157_191 : checkP2 157 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_157_193 : checkP2 157 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_157_197 : checkP2 157 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_157_199 : checkP2 157 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_157_211 : checkP2 157 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_157_223 : checkP2 157 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_157_227 : checkP2 157 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_157_229 : checkP2 157 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_157_233 : checkP2 157 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_157_239 : checkP2 157 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_157_241 : checkP2 157 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma skip_p1_163 :
    ((primesAll.filter (fun x => Nat.blt 163 x)).filter (fun y => !([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 163 p2) = true := by rfl
private lemma ck_163_167 : checkP2 163 167 (primesAll.filter (fun x => Nat.blt 167 x)) = true := by rfl
private lemma ck_163_173 : checkP2 163 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_163_179 : checkP2 163 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_163_181 : checkP2 163 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_163_191 : checkP2 163 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_163_193 : checkP2 163 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_163_197 : checkP2 163 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_163_199 : checkP2 163 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_163_211 : checkP2 163 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_163_223 : checkP2 163 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_163_227 : checkP2 163 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_163_229 : checkP2 163 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_163_233 : checkP2 163 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_163_239 : checkP2 163 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_163_241 : checkP2 163 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma skip_p1_167 :
    ((primesAll.filter (fun x => Nat.blt 167 x)).filter (fun y => !([173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 167 p2) = true := by rfl
private lemma ck_167_173 : checkP2 167 173 (primesAll.filter (fun x => Nat.blt 173 x)) = true := by rfl
private lemma ck_167_179 : checkP2 167 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_167_181 : checkP2 167 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_167_191 : checkP2 167 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_167_193 : checkP2 167 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_167_197 : checkP2 167 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_167_199 : checkP2 167 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_167_211 : checkP2 167 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_167_223 : checkP2 167 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_167_227 : checkP2 167 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_167_229 : checkP2 167 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_167_233 : checkP2 167 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_167_239 : checkP2 167 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_167_241 : checkP2 167 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma skip_p1_173 :
    ((primesAll.filter (fun x => Nat.blt 173 x)).filter (fun y => !([179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 173 p2) = true := by rfl
private lemma ck_173_179 : checkP2 173 179 (primesAll.filter (fun x => Nat.blt 179 x)) = true := by rfl
private lemma ck_173_181 : checkP2 173 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_173_191 : checkP2 173 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_173_193 : checkP2 173 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_173_197 : checkP2 173 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_173_199 : checkP2 173 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_173_211 : checkP2 173 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_173_223 : checkP2 173 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_173_227 : checkP2 173 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_173_229 : checkP2 173 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_173_233 : checkP2 173 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma ck_173_239 : checkP2 173 239 (primesAll.filter (fun x => Nat.blt 239 x)) = true := by rfl
private lemma ck_173_241 : checkP2 173 241 (primesAll.filter (fun x => Nat.blt 241 x)) = true := by rfl
private lemma skip_p1_179 :
    ((primesAll.filter (fun x => Nat.blt 179 x)).filter (fun y => !([181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 179 p2) = true := by rfl
private lemma ck_179_181 : checkP2 179 181 (primesAll.filter (fun x => Nat.blt 181 x)) = true := by rfl
private lemma ck_179_191 : checkP2 179 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_179_193 : checkP2 179 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_179_197 : checkP2 179 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_179_199 : checkP2 179 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_179_211 : checkP2 179 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_179_223 : checkP2 179 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_179_227 : checkP2 179 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_179_229 : checkP2 179 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_179_233 : checkP2 179 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma skip_p1_181 :
    ((primesAll.filter (fun x => Nat.blt 181 x)).filter (fun y => !([191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 181 p2) = true := by rfl
private lemma ck_181_191 : checkP2 181 191 (primesAll.filter (fun x => Nat.blt 191 x)) = true := by rfl
private lemma ck_181_193 : checkP2 181 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_181_197 : checkP2 181 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_181_199 : checkP2 181 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_181_211 : checkP2 181 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_181_223 : checkP2 181 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_181_227 : checkP2 181 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_181_229 : checkP2 181 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_181_233 : checkP2 181 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma skip_p1_191 :
    ((primesAll.filter (fun x => Nat.blt 191 x)).filter (fun y => !([193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 191 p2) = true := by rfl
private lemma ck_191_193 : checkP2 191 193 (primesAll.filter (fun x => Nat.blt 193 x)) = true := by rfl
private lemma ck_191_197 : checkP2 191 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_191_199 : checkP2 191 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_191_211 : checkP2 191 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_191_223 : checkP2 191 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_191_227 : checkP2 191 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_191_229 : checkP2 191 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma ck_191_233 : checkP2 191 233 (primesAll.filter (fun x => Nat.blt 233 x)) = true := by rfl
private lemma skip_p1_193 :
    ((primesAll.filter (fun x => Nat.blt 193 x)).filter (fun y => !([197, 199, 211, 223, 227, 229] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 193 p2) = true := by rfl
private lemma ck_193_197 : checkP2 193 197 (primesAll.filter (fun x => Nat.blt 197 x)) = true := by rfl
private lemma ck_193_199 : checkP2 193 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_193_211 : checkP2 193 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_193_223 : checkP2 193 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_193_227 : checkP2 193 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_193_229 : checkP2 193 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma skip_p1_197 :
    ((primesAll.filter (fun x => Nat.blt 197 x)).filter (fun y => !([199, 211, 223, 227, 229] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 197 p2) = true := by rfl
private lemma ck_197_199 : checkP2 197 199 (primesAll.filter (fun x => Nat.blt 199 x)) = true := by rfl
private lemma ck_197_211 : checkP2 197 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_197_223 : checkP2 197 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_197_227 : checkP2 197 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_197_229 : checkP2 197 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma skip_p1_199 :
    ((primesAll.filter (fun x => Nat.blt 199 x)).filter (fun y => !([211, 223, 227, 229] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 199 p2) = true := by rfl
private lemma ck_199_211 : checkP2 199 211 (primesAll.filter (fun x => Nat.blt 211 x)) = true := by rfl
private lemma ck_199_223 : checkP2 199 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl
private lemma ck_199_227 : checkP2 199 227 (primesAll.filter (fun x => Nat.blt 227 x)) = true := by rfl
private lemma ck_199_229 : checkP2 199 229 (primesAll.filter (fun x => Nat.blt 229 x)) = true := by rfl
private lemma skip_p1_211 :
    ((primesAll.filter (fun x => Nat.blt 211 x)).filter (fun y => !([223] : List ℕ).contains y)).all
      (fun p2 => checkP2_skip 211 p2) = true := by rfl
private lemma ck_211_223 : checkP2 211 223 (primesAll.filter (fun x => Nat.blt 223 x)) = true := by rfl

private lemma p1_le_max {p1 p2 p3 p4 p5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962)
    (hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1) :
    p1 ≤ 211 := by
  by_contra hgt
  have hb1 : 223 ≤ p1 := by
    have hnot : ∀ x, 212 ≤ x → x ≤ 222 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1
  have hb2 : 227 ≤ p2 := by
    have hnot : ∀ x, 224 ≤ x → x ≤ 226 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2
  have hb3 : 229 ≤ p3 := by
    have : p3 ≠ 228 := fun h => by subst h; norm_num at hp3
    omega
  have hb4 : 233 ≤ p4 := by
    have hnot : ∀ x, 230 ≤ x → x ≤ 232 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4
  have hb5 : 239 ≤ p5 := by
    have hnot : ∀ x, 234 ≤ x → x ≤ 238 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p5 (by omega) (by omega) hp5
  have hcoef : 19998720 * (659686809600) ≤ 20445919 * (645535342583) := by norm_num
  have hm := abund_mono_5 (A := 19998720) (B := 20445919)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb1 hb2 hb3 hb4 hb5 (by convert hcoef using 1)
  rw [hdio] at hm
  exact Nat.not_succ_le_self _ hm

end OMA.P_E470_Full_59_61

open Finset ArithmeticFunction OMA.P_E470_Full_59_61 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  rcases hx7 with ⟨_, h7p, _, h7e⟩
  dsimp only at h1p h1e h2p h2e h3p h3e h4p h4e h5p h5e h6p h6e h7p h7e
  have hx1p : x1p = 3 := h1p.symm; have hx2p : x2p = 5 := h2p.symm
  have hx3p : x3p = 13 := h3p.symm; have hx4p : x4p = 19 := h4p.symm
  have hx5p : x5p = 23 := h5p.symm; have hx6p : x6p = 59 := h6p.symm
  have hx7p : x7p = 61 := h7p.symm
  have he1 : e1 = 1 := (h1e rfl).symm; have he2 : e2 = 1 := (h2e rfl).symm
  have he3 : e3 = 1 := (h3e rfl).symm; have he4 : e4 = 1 := (h4e rfl).symm
  have he5 : e5 = 1 := (h5e rfl).symm; have he6 : e6 = 1 := (h6e rfl).symm
  have he7 : e7 = 1 := (h7e rfl).symm
  subst he7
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
  set n := (([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (59, 1), (61, 1)] ++
    [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]).map
    fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
    have hab : n.Abundant := hweird.1
    rw [h0, Nat.Abundant] at hab; simp at hab)
  have hn_eq : n = 85215 * 59 * 61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hp1_min : 67 ≤ p1 := by
    have hnot : ∀ x, 65 ≤ x → x ≤ 66 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p1 (by omega) (by omega) hp1_p
  have hp2_min : 71 ≤ p2 := by
    have hnot : ∀ x, 69 ≤ x → x ≤ 70 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p2 (by omega) (by omega) hp2_p
  have hp3_min : 73 ≤ p3 := by
    omega
  have hp4_min : 79 ≤ p4 := by
    have hnot : ∀ x, 75 ≤ x → x ≤ 78 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    by_contra hc; exact hnot p4 (by omega) (by omega) hp4_p
  have hp_prev_p : Nat.Prime 59 := by norm_num
  have hp_last_p : Nat.Prime 61 := by norm_num
  have hcp := @coprime_primes
  have hc_p1 : Nat.Coprime (85215 * 59 * 61 ^ 1) p1 :=
    ((coprime_pref5 p1 hp1_p (by omega)).mul_left (hcp hp_prev_p hp1_p (by omega))).mul_left
      ((hcp hp_last_p hp1_p (by omega)).pow_left 1)
  have hc_p2 : Nat.Coprime (85215 * 59 * 61 ^ 1 * p1 ^ a1) p2 :=
    (((coprime_pref5 p2 hp2_p (by omega)).mul_left (hcp hp_prev_p hp2_p (by omega))).mul_left
      ((hcp hp_last_p hp2_p (by omega)).pow_left 1)).mul_left ((hcp hp1_p hp2_p (by omega)).pow_left a1)
  have hc_p3 : Nat.Coprime (85215 * 59 * 61 ^ 1 * p1 ^ a1 * p2 ^ a2) p3 :=
    ((((coprime_pref5 p3 hp3_p (by omega)).mul_left (hcp hp_prev_p hp3_p (by omega))).mul_left
      ((hcp hp_last_p hp3_p (by omega)).pow_left 1)).mul_left ((hcp hp1_p hp3_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp3_p (by omega)).pow_left a2)
  have hc_p4 : Nat.Coprime (85215 * 59 * 61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) p4 :=
    (((((coprime_pref5 p4 hp4_p (by omega)).mul_left (hcp hp_prev_p hp4_p (by omega))).mul_left
      ((hcp hp_last_p hp4_p (by omega)).pow_left 1)).mul_left ((hcp hp1_p hp4_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp4_p (by omega)).pow_left a2)).mul_left ((hcp hp3_p hp4_p (by omega)).pow_left a3)
  have hc_p5 : Nat.Coprime (85215 * 59 * 61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) p5 :=
    ((((((coprime_pref5 p5 hp5_p (by omega)).mul_left (hcp hp_prev_p hp5_p (by omega))).mul_left
      ((hcp hp_last_p hp5_p (by omega)).pow_left 1)).mul_left ((hcp hp1_p hp5_p (by omega)).pow_left a1)).mul_left
      ((hcp hp2_p hp5_p (by omega)).pow_left a2)).mul_left ((hcp hp3_p hp5_p (by omega)).pow_left a3)).mul_left
      ((hcp hp4_p hp5_p (by omega)).pow_left a4)
  have hsig_n : sigma 1 n =
      161280 * 60 * sigma 1 (61 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
    rw [hn_eq,
      sigma_mul_cop (hc_p5.pow_right a5),
      sigma_mul_cop (hc_p4.pow_right a4),
      sigma_mul_cop (hc_p3.pow_right a3),
      sigma_mul_cop (hc_p2.pow_right a2),
      sigma_mul_cop (hc_p1.pow_right a1),
      sigma_mul_cop (((coprime_pref5 61 hp_last_p (by norm_num)).mul_left
        (hcp hp_prev_p hp_last_p (by norm_num))).pow_right 1),
      sigma_mul_cop (coprime_pref5 59 hp_prev_p (by norm_num)),
      sigma_pref5]
    have hsp : sigma 1 59 = 60 := by
      have := sigma_prime_pow_eq 59 1 hp_prev_p; simpa [Finset.sum_range_succ] using this
    rw [hsp]
  have habund : 2 * n < sigma 1 n := by
    have h1 := sigma_one_eq_sum_proper_add n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have he30 : sigma 1 n = 2 * n + 30 := by
    have hodd_pow : ∀ p a, Odd p → (p ^ a) % 2 = 1 := fun p a ho => by
      rw [← Nat.odd_iff]; exact ho.pow
    have h15 : 15 ∣ n := by
      rw [hn_eq]; exact ⟨5681 * 59 * 61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
    have hn_odd : n % 2 = 1 := by
      rw [hn_eq]
      have h3 := hodd_pow p1 a1 hp1_odd; have h4 := hodd_pow p2 a2 hp2_odd
      have h5 := hodd_pow p3 a3 hp3_odd; have h6 := hodd_pow p4 a4 hp4_odd
      have h7 := hodd_pow p5 a5 hp5_odd
      simp [Nat.mul_mod, h3, h4, h5, h6, h7]
    have h60 : 60 ∣ sigma 1 n := by
      rw [hsig_n]; exact ⟨2688 * 60 * sigma 1 (61 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
    have h2n_mod : (2 * n) % 60 = 30 := by obtain ⟨k, hk⟩ := h15; omega
    have hsig_mod : (sigma 1 n) % 60 = 0 := Nat.mod_eq_zero_of_dvd h60
    by_contra hne30
    have hex_ge : 50 ≤ sigma 1 n - 2 * n := by omega
    have hpow_ge : ∀ p a : ℕ, p.Prime → 1 ≤ a → p ≤ p ^ a := fun p a hp ha => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have hprod_le_n : 85215 * 59 * 61 * p1 * p2 * p3 * p4 * p5 ≤ n := by
      rw [hn_eq]
      have hl := hpow_ge 61 1 hp_last_p le_rfl
      have h1 := hpow_ge p1 a1 hp1_p ha1; have h2 := hpow_ge p2 a2 hp2_p ha2
      have h3 := hpow_ge p3 a3 hp3_p ha3; have h4 := hpow_ge p4 a4 hp4_p ha4
      have h5 := hpow_ge p5 a5 hp5_p ha5
      gcongr
    have hQ_le : p1 * p2 * p3 * p4 * p5 ≤ 3260634391961 := by
      have : 306688785 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        calc 306688785 * (p1 * p2 * p3 * p4 * p5) = 85215 * 59 * 61 * p1 * p2 * p3 * p4 * p5 := by norm_num; ring
          _ ≤ n := hprod_le_n
      omega
    have hsig_ub : 85265 * sigma 1 n ≤ 322560 * n := by
      have rl := sigma_prime_pow_lt_q 61 61 1 hp_last_p (by norm_num) le_rfl
      have r1 := sigma_prime_pow_lt_q p1 67 a1 hp1_p (by norm_num) hp1_min
      have r2 := sigma_prime_pow_lt_q p2 67 a2 hp2_p (by norm_num) (by omega)
      have r3 := sigma_prime_pow_lt_q p3 67 a3 hp3_p (by norm_num) (by omega)
      have r4 := sigma_prime_pow_lt_q p4 67 a4 hp4_p (by norm_num) (by omega)
      have r5 := sigma_prime_pow_lt_q p5 67 a5 hp5_p (by norm_num) (by omega)
      have hmul_r : (60 * 66 ^ 5) *
          (sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) ≤
          (61 * 67 ^ 5) *
          (61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
        have hABC := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rl.le r1.le) (Nat.mul_le_mul r2.le r3.le))
          (Nat.mul_le_mul r4.le r5.le)
        calc _ = (60 * sigma 1 (61 ^ 1) * (66 * sigma 1 (p1 ^ a1))) *
                 ((66 * sigma 1 (p2 ^ a2)) * (66 * sigma 1 (p3 ^ a3))) *
                 ((66 * sigma 1 (p4 ^ a4)) * (66 * sigma 1 (p5 ^ a5))) := by ring
          _ ≤ _ := hABC
          _ = _ := by ring
      have hcoef : 85265 * (161280 * 60) * (61 * 67 ^ 5) ≤
          322560 * (85215 * 59) * (60 * 66 ^ 5) := by norm_num
      have hfin : (60 * 66 ^ 5) * (85265 * sigma 1 n) ≤
          (60 * 66 ^ 5) * (322560 * n) := by
        rw [hsig_n, hn_eq]
        calc _ = (85265 * (161280 * 60)) * ((60 * 66 ^ 5) *
                   (sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5))) := by ring
          _ ≤ (85265 * (161280 * 60)) * ((61 * 67 ^ 5) *
                (61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
              Nat.mul_le_mul_left _ hmul_r
          _ = (85265 * (161280 * 60) * (61 * 67 ^ 5)) *
                (61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
          _ ≤ (322560 * (85215 * 59) * (60 * 66 ^ 5)) *
                (61 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
              Nat.mul_le_mul_right _ hcoef
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    have hex_le : sigma 1 n - 2 * n ≤ 76015 * 60 * sigma 1 (61 ^ 1) *
        sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
      have hfin : 161280 * (sigma 1 n - 2 * n) ≤ 76015 * sigma 1 n := by omega
      have hsig_eq : 76015 * sigma 1 n = 161280 * (76015 * 60 * sigma 1 (61 ^ 1) *
          sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)) := by
        rw [hsig_n]; ring
      rw [hsig_eq] at hfin
      exact Nat.le_of_mul_le_mul_left hfin (by norm_num)
    obtain ⟨D0, hD0_sub, hD0_cov⟩ := base_pref5_covers
    obtain ⟨Da, hDa_sub, hDa_cov⟩ := covers_mul_prime_pow 1 hD0_sub hD0_cov (by omega)
      hp_prev_p (coprime_pref5 59 hp_prev_p (by norm_num)) (by norm_num)
    have hsp_eq : sigma 1 (59 ^ 1) = 60 := by
      have := sigma_prime_pow_eq 59 1 hp_prev_p; simpa [Finset.sum_range_succ] using this
    rw [pow_one] at hDa_sub; rw [hsp_eq] at hDa_cov
    obtain ⟨Db, hDb_sub, hDb_cov⟩ := covers_mul_prime_pow 1 hDa_sub hDa_cov (by norm_num)
      hp_last_p ((coprime_pref5 61 hp_last_p (by norm_num)).mul_left (hcp hp_prev_p hp_last_p (by norm_num)))
      (by norm_num)
    have hU0_ge : 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) := by
      have h1 : 1 ≤ sigma 1 (61 ^ 1) :=
        Nat.le_trans (pow_pos hp_last_p.pos _) (sigma_prime_pow_ge_self 61 _ hp_last_p)
      calc 50 ≤ 76015 * 60 := by norm_num
        _ = 76015 * 60 * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hU0_lb : 282775800 ≤ 76015 * 60 * sigma 1 (61 ^ 1) := by
      have hl : 62 ≤ sigma 1 (61 ^ 1) := by
        calc 62 = 61 ^ 0 * (61 + 1) := by ring
          _ ≤ 61 ^ ((1) - 1) * (61 + 1) :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp_last_p.pos)
          _ ≤ sigma 1 (61 ^ 1) :=
              sigma_prime_pow_ge_mul_add_one 61 _ hp_last_p le_rfl
      calc 282775800 = 76015 * 60 * 62 := by norm_num
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hs_ge : ∀ p a, p.Prime → p ≤ p ^ a → p ≤ sigma 1 (p ^ a) := fun p a hp hl =>
      hl.trans (sigma_prime_pow_ge_self p a hp)
    have hg1 : 50 * p1 + 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) := by
      have h5 : p1 ^ 5 ≤ 3260634391961 := by
        calc p1 ^ 5 = p1 * p1 * p1 * p1 * p1 := by ring
          _ ≤ p1 * p2 * p3 * p4 * p5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl (le_trans (Nat.le_add_right p1 2) hp2_ge))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (Nat.le_add_right p2 2) hp3_ge)))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (le_trans (Nat.le_add_right p2 2) hp3_ge) (le_trans (Nat.le_add_right p3 2) hp4_ge))))
                (le_trans (le_trans (Nat.le_add_right p1 2) hp2_ge) (le_trans (le_trans (Nat.le_add_right p2 2) hp3_ge) (le_trans (le_trans (Nat.le_add_right p3 2) hp4_ge) (le_trans (Nat.le_add_right p4 2) hp5_ge))))
          _ ≤ 3260634391961 := hQ_le
      have hb : p1 ≤ 320 := by
        by_contra hc; have hpow := Nat.pow_le_pow_left (show 321 ≤ p1 by omega) 5
        have hbig : 3260634391961 < 321 ^ 5 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h5) hbig) (Nat.lt_irrefl _)
      exact (show 50 * p1 + 50 ≤ 282775800 by omega).trans hU0_lb
    obtain ⟨D1, hD1_sub, hD1_cov⟩ := covers_mul_prime_pow a1 hDb_sub hDb_cov hU0_ge hp1_p hc_p1 hg1
    have hU1_ge : 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h1 : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) := hU0_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg2 : 50 * p2 + 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) := by
      have h4' : 67 * p2 ^ 4 ≤ 3260634391961 := by
        have h23 : p2 ≤ p3 := le_trans (Nat.le_add_right p2 2) hp3_ge
        have h24 : p2 ≤ p4 := le_trans h23 (le_trans (Nat.le_add_right p3 2) hp4_ge)
        have h25 : p2 ≤ p5 := le_trans h24 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        calc 67 * p2 ^ 4 = 67 * (p2 * p2 * p2 * p2) := by ring
          _ ≤ p1 * (p2 * p3 * p4 * p5) :=
              Nat.mul_le_mul hp1_min (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h23) h24) h25)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3260634391961 := hQ_le
      have hb : p2 ≤ 471 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 67 (Nat.pow_le_pow_left (show 472 ≤ p2 by omega) 4)
        have hbig : 3260634391961 < 67 * 472 ^ 4 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h4') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) := le_trans (Nat.one_le_pow _ _ hp1_p.pos) (sigma_prime_pow_ge_self p1 a1 hp1_p)
      calc 50 * p2 + 50 ≤ 282775800 := by omega
        _ ≤ 76015 * 60 * sigma 1 (61 ^ 1) := hU0_lb
        _ = 76015 * 60 * sigma 1 (61 ^ 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1_le
    obtain ⟨D2, hD2_sub, hD2_cov⟩ := covers_mul_prime_pow a2 hD1_sub hD1_cov hU1_ge hp2_p hc_p2 hg2
    have hU2_ge : 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h1 : 1 ≤ sigma 1 (p2 ^ a2) := le_trans (Nat.one_le_pow _ _ hp2_p.pos) (sigma_prime_pow_ge_self p2 a2 hp2_p)
      calc 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) := hU1_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg3 : 50 * p3 + 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := by
      have h3' : (67 * 71) * p3 ^ 3 ≤ 3260634391961 := by
        have h34 : p3 ≤ p4 := le_trans (Nat.le_add_right p3 2) hp4_ge
        have h35 : p3 ≤ p5 := le_trans h34 (le_trans (Nat.le_add_right p4 2) hp5_ge)
        calc (67 * 71) * p3 ^ 3 = (67 * 71) * (p3 * p3 * p3) := by ring
          _ ≤ (p1 * p2) * (p3 * p4 * p5) :=
              Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h34) h35)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3260634391961 := hQ_le
      have hb : p3 ≤ 883 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left (67 * 71) (Nat.pow_le_pow_left (show 884 ≤ p3 by omega) 3)
        have hbig : 3260634391961 < (67 * 71) * 884 ^ 3 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h3') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
        Nat.mul_pos (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p))
      calc 50 * p3 + 50 ≤ 282775800 := by omega
        _ ≤ 76015 * 60 * sigma 1 (61 ^ 1) := hU0_lb
        _ = 76015 * 60 * sigma 1 (61 ^ 1) * 1 := by ring
        _ ≤ 76015 * 60 * sigma 1 (61 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D3, hD3_sub, hD3_cov⟩ := covers_mul_prime_pow a3 hD2_sub hD2_cov hU2_ge hp3_p hc_p3 hg3
    have hU3_ge : 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h1 : 1 ≤ sigma 1 (p3 ^ a3) := le_trans (Nat.one_le_pow _ _ hp3_p.pos) (sigma_prime_pow_ge_self p3 a3 hp3_p)
      calc 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) := hU2_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg4 : 50 * p4 + 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := by
      have h2' : 347261 * p4 ^ 2 ≤ 3260634391961 := by
        have h45 : p4 ≤ p5 := le_trans (Nat.le_add_right p4 2) hp5_ge
        calc 347261 * p4 ^ 2 = (67 * 71 * 73) * (p4 * p4) := by norm_num; ring
          _ ≤ (p1 * p2 * p3) * (p4 * p5) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) (Nat.mul_le_mul le_rfl h45)
          _ = p1 * p2 * p3 * p4 * p5 := by ring
          _ ≤ 3260634391961 := hQ_le
      have hb : p4 ≤ 3066 := by
        by_contra hc
        have hpow := Nat.mul_le_mul_left 347261 (Nat.pow_le_pow_left (show 3067 ≤ p4 by omega) 2)
        have hbig : 3260634391961 < 347261 * 3067 ^ 2 := by norm_num
        exact absurd (lt_of_le_of_lt (le_trans hpow h2') hbig) (Nat.lt_irrefl _)
      have h1_le : 1 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
        Nat.mul_pos (Nat.mul_pos
          (lt_of_lt_of_le (pow_pos hp1_p.pos a1) (sigma_prime_pow_ge_self p1 a1 hp1_p))
          (lt_of_lt_of_le (pow_pos hp2_p.pos a2) (sigma_prime_pow_ge_self p2 a2 hp2_p)))
          (lt_of_lt_of_le (pow_pos hp3_p.pos a3) (sigma_prime_pow_ge_self p3 a3 hp3_p))
      calc 50 * p4 + 50 ≤ 282775800 := by omega
        _ ≤ 76015 * 60 * sigma 1 (61 ^ 1) := hU0_lb
        _ = 76015 * 60 * sigma 1 (61 ^ 1) * 1 := by ring
        _ ≤ 76015 * 60 * sigma 1 (61 ^ 1) * (sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3)) :=
            Nat.mul_le_mul_left _ h1_le
        _ = _ := by ring
    obtain ⟨D4, hD4_sub, hD4_cov⟩ := covers_mul_prime_pow a4 hD3_sub hD3_cov hU3_ge hp4_p hc_p4 hg4
    have hU4_ge : 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have h1 : 1 ≤ sigma 1 (p4 ^ a4) := le_trans (Nat.one_le_pow _ _ hp4_p.pos) (sigma_prime_pow_ge_self p4 a4 hp4_p)
      calc 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) := hU3_ge
        _ = _ * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    have hg5 : 50 * p5 + 50 ≤ 76015 * 60 * sigma 1 (61 ^ 1) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
      have hP4 : 27433619 ≤ p1 * p2 * p3 * p4 := by
        calc 27433619 = 67 * 71 * 73 * 79 := by norm_num
          _ ≤ p1 * p2 * p3 * p4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_min hp2_min) hp3_min) hp4_min
      have hs4 : p1 * p2 * p3 * p4 ≤ sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) := by
        have s1 := hs_ge p1 a1 hp1_p (hpow_ge p1 a1 hp1_p ha1)
        have s2 := hs_ge p2 a2 hp2_p (hpow_ge p2 a2 hp2_p ha2)
        have s3 := hs_ge p3 a3 hp3_p (hpow_ge p3 a3 hp3_p ha3)
        have s4 := hs_ge p4 a4 hp4_p (hpow_ge p4 a4 hp4_p ha4)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul s1 s2) s3) s4
      have hmul_b : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤ 282775800 * (p1 * p2 * p3 * p4) ^ 2 := by
        have h1' : 50 * (p1 * p2 * p3 * p4 * p5) ≤ 50 * 3260634391961 := Nat.mul_le_mul_left 50 hQ_le
        have h2' : 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) ^ 2 := by
          calc 50 * (p1 * p2 * p3 * p4) ≤ (p1 * p2 * p3 * p4) * (p1 * p2 * p3 * p4) :=
                Nat.mul_le_mul_right _ (le_trans (by norm_num) hP4)
            _ = _ := by ring
        have h3' : 50 * 3260634391961 ≤ 282775799 * (p1 * p2 * p3 * p4) ^ 2 := by
          have hnum : 50 * 3260634391961 ≤ 282775799 * 27433619 ^ 2 := by norm_num
          exact hnum.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP4 2))
        calc (p1 * p2 * p3 * p4) * (50 * p5 + 50)
            = 50 * (p1 * p2 * p3 * p4 * p5) + 50 * (p1 * p2 * p3 * p4) := by ring
          _ ≤ 282775799 * (p1 * p2 * p3 * p4) ^ 2 + (p1 * p2 * p3 * p4) ^ 2 :=
              Nat.add_le_add (h1'.trans h3') h2'
          _ = 282775800 * (p1 * p2 * p3 * p4) ^ 2 := by ring
      have hfin : (p1 * p2 * p3 * p4) * (50 * p5 + 50) ≤
          (p1 * p2 * p3 * p4) * (76015 * 60 * sigma 1 (61 ^ 1) *
            sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4)) := by
        calc _ ≤ 282775800 * (p1 * p2 * p3 * p4) ^ 2 := hmul_b
          _ = (p1 * p2 * p3 * p4) * (282775800 * (p1 * p2 * p3 * p4)) := by ring
          _ ≤ (p1 * p2 * p3 * p4) * ((76015 * 60 * sigma 1 (61 ^ 1)) *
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
  by_cases ha_ge2 : 2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3 ∨ 2 ≤ a4 ∨ 2 ≤ a5
  · let Qrem := p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) * p5 ^ (a5 - 1)
    have hQrem_lb : 67 ≤ Qrem := by
      rcases ha_ge2 with h | h | h | h | h
      · have hp1' : 67 ≤ p1 ^ (a1 - 1) :=
          (show 67 ≤ p1 ^ 1 by simpa using hp1_min).trans (Nat.pow_le_pow_right hp1_p.pos (by omega))
        calc 67 = 67 * 1 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul hp1' (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp2' : 67 ≤ p2 ^ (a2 - 1) :=
          (show 67 ≤ p2 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp2_p.pos (by omega))
        calc 67 = 1 * 67 * 1 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) hp2') (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp3' : 67 ≤ p3 ^ (a3 - 1) :=
          (show 67 ≤ p3 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp3_p.pos (by omega))
        calc 67 = 1 * 1 * 67 * 1 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) hp3')
              (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
      · have hp4' : 67 ≤ p4 ^ (a4 - 1) :=
          (show 67 ≤ p4 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp4_p.pos (by omega))
        calc 67 = 1 * 1 * 1 * 67 * 1 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              hp4') (pow_pos hp5_p.pos _)
      · have hp5' : 67 ≤ p5 ^ (a5 - 1) :=
          (show 67 ≤ p5 ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right hp5_p.pos (by omega))
        calc 67 = 1 * 1 * 1 * 1 * 67 := by ring
          _ ≤ Qrem := by
            dsimp only [Qrem]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
              (pow_pos hp4_p.pos _)) hp5'
    have hQrem_pos : 1 ≤ Qrem := by omega
    have hn_fac : n = Qrem * (306688785 * (p1 * p2 * p3 * p4 * p5)) := by
      rw [hn_eq, pow_one]
      have h1 : p1 ^ a1 = p1 ^ (a1 - 1) * p1 := by conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ]
      have h2 : p2 ^ a2 = p2 ^ (a2 - 1) * p2 := by conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_succ]
      have h3 : p3 ^ a3 = p3 ^ (a3 - 1) * p3 := by conv_lhs => rw [← Nat.sub_add_cancel ha3, pow_succ]
      have h4 : p4 ^ a4 = p4 ^ (a4 - 1) * p4 := by conv_lhs => rw [← Nat.sub_add_cancel ha4, pow_succ]
      have h5 : p5 ^ a5 = p5 ^ (a5 - 1) * p5 := by conv_lhs => rw [← Nat.sub_add_cancel ha5, pow_succ]
      rw [h1, h2, h3, h4, h5]; dsimp only [Qrem]; ring
    have hsig_lb : Qrem * (599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤ sigma 1 n := by
      rw [hsig_n]
      have hsp_last : sigma 1 (61 ^ 1) = 62 := by
        have := sigma_prime_pow_eq 61 1 hp_last_p; simpa [Finset.sum_range_succ] using this
      rw [hsp_last]
      have s1 := sigma_prime_pow_ge_mul_add_one p1 a1 hp1_p ha1
      have s2 := sigma_prime_pow_ge_mul_add_one p2 a2 hp2_p ha2
      have s3 := sigma_prime_pow_ge_mul_add_one p3 a3 hp3_p ha3
      have s4 := sigma_prime_pow_ge_mul_add_one p4 a4 hp4_p ha4
      have s5 := sigma_prime_pow_ge_mul_add_one p5 a5 hp5_p ha5
      have hS1_eq : 599961600 = 161280 * 60 * 62 := by norm_num
      calc Qrem * (599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)))
          = 161280 * 60 * 62 *
              (p1 ^ (a1 - 1) * (p1 + 1)) * (p2 ^ (a2 - 1) * (p2 + 1)) *
              (p3 ^ (a3 - 1) * (p3 + 1)) * (p4 ^ (a4 - 1) * (p4 + 1)) * (p5 ^ (a5 - 1) * (p5 + 1)) := by
            rw [hS1_eq]; dsimp only [Qrem]; ring
        _ ≤ _ := by gcongr
    have hbound : 20548148595 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by
      have : 20548148595 * (p1 * p2 * p3 * p4 * p5) ≤ n := by
        rw [hn_fac]
        calc 20548148595 * (p1 * p2 * p3 * p4 * p5) = 67 * (306688785 * (p1 * p2 * p3 * p4 * p5)) := by ring
          _ ≤ Qrem * (306688785 * (p1 * p2 * p3 * p4 * p5)) := Nat.mul_le_mul_right _ hQrem_lb
      omega
    have hle : 599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) ≤
        (2 * 306688785 + 1) * (p1 * p2 * p3 * p4 * p5) := by
      have hge30 : 30 ≤ p1 * p2 * p3 * p4 * p5 := by
        calc 30 ≤ 5 * 6 := by norm_num
          _ ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          _ = p1 * p2 * 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact hp3_p.pos; exact hp4_p.pos; exact hp5_p.pos
      have h1 : Qrem * (599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) ≤
          Qrem * ((2 * 306688785 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
        have h2n : 2 * n + 30 ≤ Qrem * ((2 * 306688785 + 1) * (p1 * p2 * p3 * p4 * p5)) := by
          rw [hn_fac]
          have : 30 ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := by
            calc 30 = 1 * 30 := by ring
              _ ≤ Qrem * (p1 * p2 * p3 * p4 * p5) := Nat.mul_le_mul hQrem_pos hge30
          linarith
        omega
      exact Nat.le_of_mul_le_mul_left h1 hQrem_pos
    exact contra_5_gen (M_vol := 20548148595) (M_sig := 306688785) (S_M := 599961600) (B := 138)
      (by norm_num) (by norm_num) (by norm_num) hp1_p.pos (by omega) (by omega) (by omega) (by omega)
      hbound hle
  have ha1_1 : a1 = 1 := by omega
  have ha2_1 : a2 = 1 := by omega
  have ha3_1 : a3 = 1 := by omega
  have ha4_1 : a4 = 1 := by omega
  have ha5_1 : a5 = 1 := by omega
  subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1; subst ha5_1
  have hn_a1 : n = 306688785 * (p1 * p2 * p3 * p4 * p5) := by
    rw [hn_eq]; simp only [pow_one]; ring
  have hsig_a1 : sigma 1 n = 599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by
    rw [hsig_n]
    have sp : ∀ p, p.Prime → sigma 1 (p ^ 1) = p + 1 := fun p hp => by
      have := sigma_prime_pow_eq p 1 hp; simpa [Finset.sum_range_succ, add_comm] using this
    rw [sp 61 hp_last_p, sp p1 hp1_p, sp p2 hp2_p, sp p3 hp3_p, sp p4 hp4_p, sp p5 hp5_p]
    ring
  have hdio : 19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) =
      20445919 * (p1 * p2 * p3 * p4 * p5) + 1 := by
    rw [hsig_a1, hn_a1] at he30
    have hmul : 30 * (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
        30 * (20445919 * (p1 * p2 * p3 * p4 * p5) + 1) := by
      have hL : 30 * (19998720 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))) =
          599961600 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
      have hR : 30 * (20445919 * (p1 * p2 * p3 * p4 * p5) + 1) =
          2 * (306688785 * (p1 * p2 * p3 * p4 * p5)) + 30 := by ring
      rw [hL, hR]; exact he30
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul
  by_cases hp1_lo_c : p1 ≤ 73
  ·
    have hchk4_0 : (List.range 7).all (fun i =>
        let q := 67 + i
        let Mq := 306688785 * q
        let Sq := 599961600 * (q + 1)
        if Nat.blt Sq (2 * Mq + 1) then
          let B := (4 * Sq) / (2 * Mq + 1 - Sq)
          Nat.ble 1000000000000000000000 (Mq * B * B * B * B)
        else true) = true := by rfl
    have hb4 : (if Nat.blt (599961600 * (p1 + 1)) (2 * (306688785 * p1) + 1) then
        Nat.ble 1000000000000000000000 ((306688785 * p1) * ((4 * (599961600 * (p1 + 1))) / (2 * (306688785 * p1) + 1 - 599961600 * (p1 + 1))) * ((4 * (599961600 * (p1 + 1))) / (2 * (306688785 * p1) + 1 - 599961600 * (p1 + 1))) * ((4 * (599961600 * (p1 + 1))) / (2 * (306688785 * p1) + 1 - 599961600 * (p1 + 1))) * ((4 * (599961600 * (p1 + 1))) / (2 * (306688785 * p1) + 1 - 599961600 * (p1 + 1))))
      else true) = true := by
      have h := List.all_eq_true.mp hchk4_0 (p1 - 67) (List.mem_range.mpr (by omega))
      dsimp only at h; rwa [show 67 + (p1 - 67) = p1 by omega] at h
    set Mp := 306688785 * p1
    set Sp := 599961600 * (p1 + 1)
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
        calc 2 * (306688785 * (p1 * p2 * p3 * p4 * p5)) + 30
            = 2 * (306688785 * p1) * (p2 * p3 * p4 * p5) + 30 := by ring
          _ ≤ 2 * (306688785 * p1) * (p2 * p3 * p4 * p5) + p2 * p3 * p4 * p5 := Nat.add_le_add_left hge30 _
          _ = (2 * (306688785 * p1) + 1) * (p2 * p3 * p4 * p5) := by ring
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
  have hp1_hi : 79 ≤ p1 := by
    have hnot : ∀ x, 74 ≤ x → x ≤ 78 → ¬ x.Prime := by
      intro x a b; interval_cases x <;> norm_num
    exact Nat.lt_of_not_ge (fun hle => hnot p1 (Nat.lt_of_not_ge hp1_lo_c) hle hp1_p)
  have hnvol : 306688785 * (p1 * p2 * p3 * p4 * p5) < 10 ^ 21 := by rwa [← hn_a1]
  have hvol : p1 * p2 * p3 * p4 * p5 < 3260634391962 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hnvol (by norm_num : 10 ^ 21 ≤ 306688785 * 3260634391962))
  have hp1_le : p1 ≤ 211 :=
    p1_le_max hp1_p hp2_p hp3_p hp4_p hp5_p hp2_ge hp3_ge hp4_ge hp5_ge hvol hdio
  have hp2_hi : p2 ≤ 977 := by
    by_contra hgt
    have hp2_cut : 981 ≤ p2 := by
      have hnot : ∀ x, 978 ≤ x → x ≤ 980 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (Nat.lt_of_not_ge hgt) hle hp2_p)
    have hle_p : 79 * 981 * (981 + 2) * (981 + 4) * (981 + 6) ≤
        p1 * p2 * p3 * p4 * p5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_cut)
        (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge) 2) hp4_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp2_cut 2) hp3_ge) 2) hp4_ge) 2) hp5_ge)
    have hbig : 3260634391962 ≤ 79 * 981 * (981 + 2) * (981 + 4) * (981 + 6) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp3_hi : p3 ≤ 977 := by
    by_contra hgt
    have hp2_next : 83 ≤ p2 := by
      have hnot : ∀ x, 81 ≤ x → x ≤ 82 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p2 (le_trans (Nat.add_le_add_right hp1_hi 2) hp2_ge) hle hp2_p)
    have hp3_cut : 981 ≤ p3 := by
      have hnot : ∀ x, 978 ≤ x → x ≤ 980 → ¬ x.Prime := by
        intro x a b; interval_cases x <;> norm_num
      exact Nat.lt_of_not_ge (fun hle => hnot p3 (Nat.lt_of_not_ge hgt) hle hp3_p)
    have hle_p : 79 * 83 * 981 * (981 + 2) * (981 + 4) ≤
        p1 * p2 * p3 * p4 * p5 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_next) hp3_cut)
        (le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge))
        (le_trans (Nat.add_le_add_right (le_trans (Nat.add_le_add_right hp3_cut 2) hp4_ge) 2) hp5_ge)
    have hbig : 3260634391962 ≤ 79 * 83 * 981 * (981 + 2) * (981 + 4) := by
      norm_num
    exact absurd (lt_of_le_of_lt (le_trans hbig hle_p) hvol) (Nat.lt_irrefl _)
  have hp1_in : p1 ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by
    have hm := mem_primesAll hp1_p hp1_hi (le_trans hp1_le (by norm_num : 211 ≤ 977))
    have hf : p1 ∈ primesAll.filter (fun x => Nat.ble x 211) :=
      List.mem_filter.mpr ⟨hm, Nat.ble_eq.mpr hp1_le⟩
    have heq : primesAll.filter (fun x => Nat.ble x 211) = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] := by rfl
    rwa [heq] at hf
  have hp2_lo : 79 ≤ p2 := le_trans hp1_hi (le_trans (Nat.le_add_right p1 2) hp2_ge)
  have hp3_lo : 79 ≤ p3 := le_trans hp2_lo (le_trans (Nat.le_add_right p2 2) hp3_ge)
  have hp4_lo : 79 ≤ p4 := le_trans hp3_lo (le_trans (Nat.le_add_right p3 2) hp4_ge)
  have h12_lt : p1 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 2)) hp2_ge
  have hchk : checkP2 p1 p2 (primesAll.filter (fun y => Nat.blt p2 y)) = true := by
    have hp2_in : p2 ∈ primesAll.filter (fun x => Nat.blt p1 x) :=
      List.mem_filter.mpr ⟨mem_primesAll hp2_p hp2_lo hp2_hi, Nat.blt_eq.mpr h12_lt⟩
    have hp1_eqs : p1 = 79 ∨ p1 = 83 ∨ p1 = 89 ∨ p1 = 97 ∨ p1 = 101 ∨ p1 = 103 ∨ p1 = 107 ∨ p1 = 109 ∨ p1 = 113 ∨ p1 = 127 ∨ p1 = 131 ∨ p1 = 137 ∨ p1 = 139 ∨ p1 = 149 ∨ p1 = 151 ∨ p1 = 157 ∨ p1 = 163 ∨ p1 = 167 ∨ p1 = 173 ∨ p1 = 179 ∨ p1 = 181 ∨ p1 = 191 ∨ p1 = 193 ∨ p1 = 197 ∨ p1 = 199 ∨ p1 = 211 := by simpa using hp1_in
    rcases hp1_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hp2_act : p2 ∈ ([83, 89, 97, 101, 103, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409] : List ℕ)
      · have hp2_eqs : p2 = 83 ∨ p2 = 89 ∨ p2 = 97 ∨ p2 = 101 ∨ p2 = 103 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 ∨ p2 = 331 ∨ p2 = 337 ∨ p2 = 347 ∨ p2 = 349 ∨ p2 = 353 ∨ p2 = 359 ∨ p2 = 367 ∨ p2 = 373 ∨ p2 = 379 ∨ p2 = 383 ∨ p2 = 389 ∨ p2 = 397 ∨ p2 = 401 ∨ p2 = 409 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_79_83
        · exact ck_79_89
        · exact ck_79_97
        · exact ck_79_101
        · exact ck_79_103
        · exact ck_79_241
        · exact ck_79_251
        · exact ck_79_257
        · exact ck_79_263
        · exact ck_79_269
        · exact ck_79_271
        · exact ck_79_277
        · exact ck_79_281
        · exact ck_79_283
        · exact ck_79_293
        · exact ck_79_307
        · exact ck_79_311
        · exact ck_79_313
        · exact ck_79_317
        · exact ck_79_331
        · exact ck_79_337
        · exact ck_79_347
        · exact ck_79_349
        · exact ck_79_353
        · exact ck_79_359
        · exact ck_79_367
        · exact ck_79_373
        · exact ck_79_379
        · exact ck_79_383
        · exact ck_79_389
        · exact ck_79_397
        · exact ck_79_401
        · exact ck_79_409
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 79 x)).filter (fun y => !([83, 89, 97, 101, 103, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_79 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([89, 97, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389] : List ℕ)
      · have hp2_eqs : p2 = 89 ∨ p2 = 97 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 ∨ p2 = 331 ∨ p2 = 337 ∨ p2 = 347 ∨ p2 = 349 ∨ p2 = 353 ∨ p2 = 359 ∨ p2 = 367 ∨ p2 = 373 ∨ p2 = 379 ∨ p2 = 383 ∨ p2 = 389 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_83_89
        · exact ck_83_97
        · exact ck_83_211
        · exact ck_83_223
        · exact ck_83_227
        · exact ck_83_229
        · exact ck_83_233
        · exact ck_83_239
        · exact ck_83_241
        · exact ck_83_251
        · exact ck_83_257
        · exact ck_83_263
        · exact ck_83_269
        · exact ck_83_271
        · exact ck_83_277
        · exact ck_83_281
        · exact ck_83_283
        · exact ck_83_293
        · exact ck_83_307
        · exact ck_83_311
        · exact ck_83_313
        · exact ck_83_317
        · exact ck_83_331
        · exact ck_83_337
        · exact ck_83_347
        · exact ck_83_349
        · exact ck_83_353
        · exact ck_83_359
        · exact ck_83_367
        · exact ck_83_373
        · exact ck_83_379
        · exact ck_83_383
        · exact ck_83_389
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 83 x)).filter (fun y => !([89, 97, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_83 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359] : List ℕ)
      · have hp2_eqs : p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 ∨ p2 = 331 ∨ p2 = 337 ∨ p2 = 347 ∨ p2 = 349 ∨ p2 = 353 ∨ p2 = 359 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_89_167
        · exact ck_89_173
        · exact ck_89_179
        · exact ck_89_181
        · exact ck_89_191
        · exact ck_89_193
        · exact ck_89_197
        · exact ck_89_199
        · exact ck_89_211
        · exact ck_89_223
        · exact ck_89_227
        · exact ck_89_229
        · exact ck_89_233
        · exact ck_89_239
        · exact ck_89_241
        · exact ck_89_251
        · exact ck_89_257
        · exact ck_89_263
        · exact ck_89_269
        · exact ck_89_271
        · exact ck_89_277
        · exact ck_89_281
        · exact ck_89_283
        · exact ck_89_293
        · exact ck_89_307
        · exact ck_89_311
        · exact ck_89_313
        · exact ck_89_317
        · exact ck_89_331
        · exact ck_89_337
        · exact ck_89_347
        · exact ck_89_349
        · exact ck_89_353
        · exact ck_89_359
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 89 x)).filter (fun y => !([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_89 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ)
      · have hp2_eqs : p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 ∨ p2 = 331 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_97_149
        · exact ck_97_151
        · exact ck_97_157
        · exact ck_97_163
        · exact ck_97_167
        · exact ck_97_173
        · exact ck_97_179
        · exact ck_97_181
        · exact ck_97_191
        · exact ck_97_193
        · exact ck_97_197
        · exact ck_97_199
        · exact ck_97_211
        · exact ck_97_223
        · exact ck_97_227
        · exact ck_97_229
        · exact ck_97_233
        · exact ck_97_239
        · exact ck_97_241
        · exact ck_97_251
        · exact ck_97_257
        · exact ck_97_263
        · exact ck_97_269
        · exact ck_97_271
        · exact ck_97_277
        · exact ck_97_281
        · exact ck_97_283
        · exact ck_97_293
        · exact ck_97_307
        · exact ck_97_311
        · exact ck_97_313
        · exact ck_97_317
        · exact ck_97_331
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 97 x)).filter (fun y => !([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_97 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ)
      · have hp2_eqs : p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_101_137
        · exact ck_101_139
        · exact ck_101_149
        · exact ck_101_151
        · exact ck_101_157
        · exact ck_101_163
        · exact ck_101_167
        · exact ck_101_173
        · exact ck_101_179
        · exact ck_101_181
        · exact ck_101_191
        · exact ck_101_193
        · exact ck_101_197
        · exact ck_101_199
        · exact ck_101_211
        · exact ck_101_223
        · exact ck_101_227
        · exact ck_101_229
        · exact ck_101_233
        · exact ck_101_239
        · exact ck_101_241
        · exact ck_101_251
        · exact ck_101_257
        · exact ck_101_263
        · exact ck_101_269
        · exact ck_101_271
        · exact ck_101_277
        · exact ck_101_281
        · exact ck_101_283
        · exact ck_101_293
        · exact ck_101_307
        · exact ck_101_311
        · exact ck_101_313
        · exact ck_101_317
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 101 x)).filter (fun y => !([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_101 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ)
      · have hp2_eqs : p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 ∨ p2 = 311 ∨ p2 = 313 ∨ p2 = 317 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_103_131
        · exact ck_103_137
        · exact ck_103_139
        · exact ck_103_149
        · exact ck_103_151
        · exact ck_103_157
        · exact ck_103_163
        · exact ck_103_167
        · exact ck_103_173
        · exact ck_103_179
        · exact ck_103_181
        · exact ck_103_191
        · exact ck_103_193
        · exact ck_103_197
        · exact ck_103_199
        · exact ck_103_211
        · exact ck_103_223
        · exact ck_103_227
        · exact ck_103_229
        · exact ck_103_233
        · exact ck_103_239
        · exact ck_103_241
        · exact ck_103_251
        · exact ck_103_257
        · exact ck_103_263
        · exact ck_103_269
        · exact ck_103_271
        · exact ck_103_277
        · exact ck_103_281
        · exact ck_103_283
        · exact ck_103_293
        · exact ck_103_307
        · exact ck_103_311
        · exact ck_103_313
        · exact ck_103_317
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 103 x)).filter (fun y => !([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_103 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ)
      · have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 ∨ p2 = 307 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_107_127
        · exact ck_107_131
        · exact ck_107_137
        · exact ck_107_139
        · exact ck_107_149
        · exact ck_107_151
        · exact ck_107_157
        · exact ck_107_163
        · exact ck_107_167
        · exact ck_107_173
        · exact ck_107_179
        · exact ck_107_181
        · exact ck_107_191
        · exact ck_107_193
        · exact ck_107_197
        · exact ck_107_199
        · exact ck_107_211
        · exact ck_107_223
        · exact ck_107_227
        · exact ck_107_229
        · exact ck_107_233
        · exact ck_107_239
        · exact ck_107_241
        · exact ck_107_251
        · exact ck_107_257
        · exact ck_107_263
        · exact ck_107_269
        · exact ck_107_271
        · exact ck_107_277
        · exact ck_107_281
        · exact ck_107_283
        · exact ck_107_293
        · exact ck_107_307
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 107 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_107 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ)
      · have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_109_127
        · exact ck_109_131
        · exact ck_109_137
        · exact ck_109_139
        · exact ck_109_149
        · exact ck_109_151
        · exact ck_109_157
        · exact ck_109_163
        · exact ck_109_167
        · exact ck_109_173
        · exact ck_109_179
        · exact ck_109_181
        · exact ck_109_191
        · exact ck_109_193
        · exact ck_109_197
        · exact ck_109_199
        · exact ck_109_211
        · exact ck_109_223
        · exact ck_109_227
        · exact ck_109_229
        · exact ck_109_233
        · exact ck_109_239
        · exact ck_109_241
        · exact ck_109_251
        · exact ck_109_257
        · exact ck_109_263
        · exact ck_109_269
        · exact ck_109_271
        · exact ck_109_277
        · exact ck_109_281
        · exact ck_109_283
        · exact ck_109_293
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 109 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_109 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ)
      · have hp2_eqs : p2 = 127 ∨ p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 ∨ p2 = 277 ∨ p2 = 281 ∨ p2 = 283 ∨ p2 = 293 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_113_127
        · exact ck_113_131
        · exact ck_113_137
        · exact ck_113_139
        · exact ck_113_149
        · exact ck_113_151
        · exact ck_113_157
        · exact ck_113_163
        · exact ck_113_167
        · exact ck_113_173
        · exact ck_113_179
        · exact ck_113_181
        · exact ck_113_191
        · exact ck_113_193
        · exact ck_113_197
        · exact ck_113_199
        · exact ck_113_211
        · exact ck_113_223
        · exact ck_113_227
        · exact ck_113_229
        · exact ck_113_233
        · exact ck_113_239
        · exact ck_113_241
        · exact ck_113_251
        · exact ck_113_257
        · exact ck_113_263
        · exact ck_113_269
        · exact ck_113_271
        · exact ck_113_277
        · exact ck_113_281
        · exact ck_113_283
        · exact ck_113_293
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 113 x)).filter (fun y => !([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_113 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ)
      · have hp2_eqs : p2 = 131 ∨ p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_127_131
        · exact ck_127_137
        · exact ck_127_139
        · exact ck_127_149
        · exact ck_127_151
        · exact ck_127_157
        · exact ck_127_163
        · exact ck_127_167
        · exact ck_127_173
        · exact ck_127_179
        · exact ck_127_181
        · exact ck_127_191
        · exact ck_127_193
        · exact ck_127_197
        · exact ck_127_199
        · exact ck_127_211
        · exact ck_127_223
        · exact ck_127_227
        · exact ck_127_229
        · exact ck_127_233
        · exact ck_127_239
        · exact ck_127_241
        · exact ck_127_251
        · exact ck_127_257
        · exact ck_127_263
        · exact ck_127_269
        · exact ck_127_271
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 127 x)).filter (fun y => !([131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_127 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ)
      · have hp2_eqs : p2 = 137 ∨ p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 ∨ p2 = 269 ∨ p2 = 271 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_131_137
        · exact ck_131_139
        · exact ck_131_149
        · exact ck_131_151
        · exact ck_131_157
        · exact ck_131_163
        · exact ck_131_167
        · exact ck_131_173
        · exact ck_131_179
        · exact ck_131_181
        · exact ck_131_191
        · exact ck_131_193
        · exact ck_131_197
        · exact ck_131_199
        · exact ck_131_211
        · exact ck_131_223
        · exact ck_131_227
        · exact ck_131_229
        · exact ck_131_233
        · exact ck_131_239
        · exact ck_131_241
        · exact ck_131_251
        · exact ck_131_257
        · exact ck_131_263
        · exact ck_131_269
        · exact ck_131_271
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 131 x)).filter (fun y => !([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_131 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ)
      · have hp2_eqs : p2 = 139 ∨ p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_137_139
        · exact ck_137_149
        · exact ck_137_151
        · exact ck_137_157
        · exact ck_137_163
        · exact ck_137_167
        · exact ck_137_173
        · exact ck_137_179
        · exact ck_137_181
        · exact ck_137_191
        · exact ck_137_193
        · exact ck_137_197
        · exact ck_137_199
        · exact ck_137_211
        · exact ck_137_223
        · exact ck_137_227
        · exact ck_137_229
        · exact ck_137_233
        · exact ck_137_239
        · exact ck_137_241
        · exact ck_137_251
        · exact ck_137_257
        · exact ck_137_263
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 137 x)).filter (fun y => !([139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_137 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ)
      · have hp2_eqs : p2 = 149 ∨ p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 ∨ p2 = 257 ∨ p2 = 263 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_139_149
        · exact ck_139_151
        · exact ck_139_157
        · exact ck_139_163
        · exact ck_139_167
        · exact ck_139_173
        · exact ck_139_179
        · exact ck_139_181
        · exact ck_139_191
        · exact ck_139_193
        · exact ck_139_197
        · exact ck_139_199
        · exact ck_139_211
        · exact ck_139_223
        · exact ck_139_227
        · exact ck_139_229
        · exact ck_139_233
        · exact ck_139_239
        · exact ck_139_241
        · exact ck_139_251
        · exact ck_139_257
        · exact ck_139_263
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 139 x)).filter (fun y => !([149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_139 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ)
      · have hp2_eqs : p2 = 151 ∨ p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_149_151
        · exact ck_149_157
        · exact ck_149_163
        · exact ck_149_167
        · exact ck_149_173
        · exact ck_149_179
        · exact ck_149_181
        · exact ck_149_191
        · exact ck_149_193
        · exact ck_149_197
        · exact ck_149_199
        · exact ck_149_211
        · exact ck_149_223
        · exact ck_149_227
        · exact ck_149_229
        · exact ck_149_233
        · exact ck_149_239
        · exact ck_149_241
        · exact ck_149_251
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 149 x)).filter (fun y => !([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_149 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ)
      · have hp2_eqs : p2 = 157 ∨ p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 ∨ p2 = 251 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_151_157
        · exact ck_151_163
        · exact ck_151_167
        · exact ck_151_173
        · exact ck_151_179
        · exact ck_151_181
        · exact ck_151_191
        · exact ck_151_193
        · exact ck_151_197
        · exact ck_151_199
        · exact ck_151_211
        · exact ck_151_223
        · exact ck_151_227
        · exact ck_151_229
        · exact ck_151_233
        · exact ck_151_239
        · exact ck_151_241
        · exact ck_151_251
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 151 x)).filter (fun y => !([157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_151 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ)
      · have hp2_eqs : p2 = 163 ∨ p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_157_163
        · exact ck_157_167
        · exact ck_157_173
        · exact ck_157_179
        · exact ck_157_181
        · exact ck_157_191
        · exact ck_157_193
        · exact ck_157_197
        · exact ck_157_199
        · exact ck_157_211
        · exact ck_157_223
        · exact ck_157_227
        · exact ck_157_229
        · exact ck_157_233
        · exact ck_157_239
        · exact ck_157_241
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 157 x)).filter (fun y => !([163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_157 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ)
      · have hp2_eqs : p2 = 167 ∨ p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_163_167
        · exact ck_163_173
        · exact ck_163_179
        · exact ck_163_181
        · exact ck_163_191
        · exact ck_163_193
        · exact ck_163_197
        · exact ck_163_199
        · exact ck_163_211
        · exact ck_163_223
        · exact ck_163_227
        · exact ck_163_229
        · exact ck_163_233
        · exact ck_163_239
        · exact ck_163_241
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 163 x)).filter (fun y => !([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_163 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ)
      · have hp2_eqs : p2 = 173 ∨ p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_167_173
        · exact ck_167_179
        · exact ck_167_181
        · exact ck_167_191
        · exact ck_167_193
        · exact ck_167_197
        · exact ck_167_199
        · exact ck_167_211
        · exact ck_167_223
        · exact ck_167_227
        · exact ck_167_229
        · exact ck_167_233
        · exact ck_167_239
        · exact ck_167_241
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 167 x)).filter (fun y => !([173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_167 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ)
      · have hp2_eqs : p2 = 179 ∨ p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 ∨ p2 = 239 ∨ p2 = 241 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_173_179
        · exact ck_173_181
        · exact ck_173_191
        · exact ck_173_193
        · exact ck_173_197
        · exact ck_173_199
        · exact ck_173_211
        · exact ck_173_223
        · exact ck_173_227
        · exact ck_173_229
        · exact ck_173_233
        · exact ck_173_239
        · exact ck_173_241
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 173 x)).filter (fun y => !([179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_173 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ)
      · have hp2_eqs : p2 = 181 ∨ p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_179_181
        · exact ck_179_191
        · exact ck_179_193
        · exact ck_179_197
        · exact ck_179_199
        · exact ck_179_211
        · exact ck_179_223
        · exact ck_179_227
        · exact ck_179_229
        · exact ck_179_233
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 179 x)).filter (fun y => !([181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_179 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ)
      · have hp2_eqs : p2 = 191 ∨ p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_181_191
        · exact ck_181_193
        · exact ck_181_197
        · exact ck_181_199
        · exact ck_181_211
        · exact ck_181_223
        · exact ck_181_227
        · exact ck_181_229
        · exact ck_181_233
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 181 x)).filter (fun y => !([191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_181 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([193, 197, 199, 211, 223, 227, 229, 233] : List ℕ)
      · have hp2_eqs : p2 = 193 ∨ p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 ∨ p2 = 233 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_191_193
        · exact ck_191_197
        · exact ck_191_199
        · exact ck_191_211
        · exact ck_191_223
        · exact ck_191_227
        · exact ck_191_229
        · exact ck_191_233
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 191 x)).filter (fun y => !([193, 197, 199, 211, 223, 227, 229, 233] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_191 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([197, 199, 211, 223, 227, 229] : List ℕ)
      · have hp2_eqs : p2 = 197 ∨ p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ck_193_197
        · exact ck_193_199
        · exact ck_193_211
        · exact ck_193_223
        · exact ck_193_227
        · exact ck_193_229
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 193 x)).filter (fun y => !([197, 199, 211, 223, 227, 229] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_193 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([199, 211, 223, 227, 229] : List ℕ)
      · have hp2_eqs : p2 = 199 ∨ p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl | rfl
        · exact ck_197_199
        · exact ck_197_211
        · exact ck_197_223
        · exact ck_197_227
        · exact ck_197_229
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 197 x)).filter (fun y => !([199, 211, 223, 227, 229] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_197 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([211, 223, 227, 229] : List ℕ)
      · have hp2_eqs : p2 = 211 ∨ p2 = 223 ∨ p2 = 227 ∨ p2 = 229 := by simpa using hp2_act
        rcases hp2_eqs with rfl | rfl | rfl | rfl
        · exact ck_199_211
        · exact ck_199_223
        · exact ck_199_227
        · exact ck_199_229
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 199 x)).filter (fun y => !([211, 223, 227, 229] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_199 p2 hmem_sk)
    · by_cases hp2_act : p2 ∈ ([223] : List ℕ)
      · have hp2_eq : p2 = 223 := by simpa using hp2_act
        subst hp2_eq; exact ck_211_223
      · have hmem_sk : p2 ∈ (primesAll.filter (fun x => Nat.blt 211 x)).filter (fun y => !([223] : List ℕ).contains y) :=
          List.mem_filter.mpr ⟨hp2_in, by rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]; exact hp2_act⟩
        exact checkP2_of_skip (List.all_eq_true.mp skip_p1_211 p2 hmem_sk)
  exact checkP2_sound hchk (primesAll_sorted.filter _)
    (fun x hx hlt => List.mem_filter.mpr ⟨hx, Nat.blt_eq.mpr hlt⟩)
    hp3_p hp4_p hp3_lo hp3_hi hp4_lo
    hp3_ge hp4_ge hp5_ge hvol hnvol hdio
