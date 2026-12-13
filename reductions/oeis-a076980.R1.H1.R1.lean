import OMAReductions.R_oeis_a076980_R1

/-! The Leyland window [10^k, 10^k + k^10) forces the exponent y into a band around k*log10/log x
(for the bases x = 3, 7, 9).  This reduces the open step H1 of the merged reduction R1 -- which knew
only k <= y -- to three strictly narrower holes, one per base.  All estimates are elementary. -/

-- Credit: @MBimrose
open OMA.R_oeis_a076980_R1

namespace OMA.R_oeis_a076980_R1_H1_R1
lemma pow_succ_ten_le (k : ℕ) (hk : 100 ≤ k) : (k + 1) ^ 10 ≤ 10 * k ^ 10 := by
  have h1 : 100 * (k + 1) ≤ 101 * k := by omega
  have h2 : (100 * (k + 1)) ^ 10 ≤ (101 * k) ^ 10 := Nat.pow_le_pow_left h1 10
  rw [mul_pow, mul_pow] at h2
  have h3 : (101 : ℕ) ^ 10 ≤ 10 * 100 ^ 10 := by norm_num
  have h5 : (101 : ℕ) ^ 10 * k ^ 10 ≤ (10 * 100 ^ 10) * k ^ 10 := Nat.mul_le_mul_right _ h3
  have h6 : 100 ^ 10 * (k + 1) ^ 10 ≤ (10 * 100 ^ 10) * k ^ 10 := le_trans h2 h5
  have h7 : (10 * 100 ^ 10) * k ^ 10 = 100 ^ 10 * (10 * k ^ 10) := by ring
  rw [h7] at h6
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)

lemma ten_mul_pow_ten : ∀ k, 100 ≤ k → 10 * k ^ 10 ≤ 10 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := pow_succ_ten_le n (by omega)
    calc 10 * (n + 1) ^ 10 ≤ 10 * (10 * n ^ 10) := Nat.mul_le_mul_left 10 h
      _ = 100 * n ^ 10 := by ring
      _ ≤ 10 * 10 ^ n := by
            rw [show (100:ℕ) * n ^ 10 = 10 * (10 * n ^ 10) from by ring]
            exact Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (n + 1) := by rw [pow_succ]; ring

lemma two_mul_nine_pow : ∀ k, 7 ≤ k → 2 * 9 ^ k ≤ 10 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc 2 * 9 ^ (n + 1) = 9 * (2 * 9 ^ n) := by rw [pow_succ]; ring
      _ ≤ 9 * 10 ^ n := Nat.mul_le_mul_left 9 ih
      _ ≤ 10 * 10 ^ n := Nat.mul_le_mul_right _ (by norm_num)
      _ = 10 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

lemma cube_le (k : ℕ) (hk : 20 ≤ k) : 16 * k ^ 3 ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hc : (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hc' : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
    calc 16 * (n + 1) ^ 3 ≤ 16 * (8 * n ^ 3) := by
            rw [hc'] at hc; exact Nat.mul_le_mul_left 16 hc
      _ = 128 * n ^ 3 := by ring
      _ ≤ 10 * (16 * n ^ 3) := by nlinarith
      _ ≤ 10 * 10 ^ n := Nat.mul_le_mul_left 10 ih
      _ = 10 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

/-- The band: a Leyland value 3^y + y^3 in the window [10^k, 10^k + k^10) forces y into [2k, 2.1k]. -/
lemma band_three {k y : ℕ} (hk : 100 ≤ k) (h1 : 10 ^ k ≤ 3 ^ y + y ^ 3)
    (h2 : 3 ^ y + y ^ 3 < 10 ^ k + k ^ 10) : 20 * k ≤ 10 * y ∧ 10 * y ≤ 21 * k := by
  have hk10 : 10 * k ^ 10 ≤ 10 ^ k := ten_mul_pow_ten k hk
  have hk10' : k ^ 10 ≤ 10 ^ k := by nlinarith
  constructor
  · -- lower end: 10 y ≥ 20 k
    by_contra hcon
    have hy : 10 * y < 20 * k := by omega
    have hy2 : y < 2 * k := by omega
    have h3 : 2 * 3 ^ (y + 1) ≤ 10 ^ k := by
      have hle : 3 ^ (y + 1) ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h9 : 2 * 3 ^ (2 * k) ≤ 10 ^ k := by
        have : 3 ^ (2 * k) = 9 ^ k := by
          have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
          rw [h9, pow_mul]
        rw [this]
        exact two_mul_nine_pow k (by omega)
      calc 2 * 3 ^ (y + 1) ≤ 2 * 3 ^ (2 * k) := Nat.mul_le_mul_left 2 hle
        _ ≤ 10 ^ k := h9
    have hcube : 16 * k ^ 3 ≤ 10 ^ k := cube_le k (by omega)
    have hy3 : 2 * y ^ 3 < 10 ^ k := by
      have : y ^ 3 < (2 * k) ^ 3 := Nat.pow_lt_pow_left hy2 (by norm_num)
      have : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
      nlinarith [this]
    have hs : 2 * 3 ^ y = 6 * 3 ^ y / 3 := by omega
    have hsum : 2 * (3 ^ y + y ^ 3) < 2 * 10 ^ k := by
      have h6 : 6 * 3 ^ y ≤ 10 ^ k := by
        have e : 2 * 3 ^ (y + 1) = 6 * 3 ^ y := by rw [pow_succ]; ring
        rw [e] at h3; exact h3
      nlinarith [h6, hy3]
    omega
  · -- upper end: 10 y ≤ 21 k
    by_contra hcon
    have hy : 21 * k < 10 * y := by omega
    have hA : 10 * (10 ^ k + k ^ 10) ≤ 11 * 10 ^ k := by nlinarith [hk10]
    have hA2 : (10 * (10 ^ k + k ^ 10)) ^ 10 ≤ (11 * 10 ^ k) ^ 10 := Nat.pow_le_pow_left hA 10
    rw [mul_pow, mul_pow] at hA2
    have hle1 : (11 : ℕ) ^ 10 ≤ 3 * 10 ^ 10 := by norm_num
    have hle2 : (10 : ℕ) ^ 10 ≤ 3 ^ 21 := by norm_num
    -- 11^10 * (10^k)^10 ≤ 10^10 * 3^(21k+1)
    have hkey : (11 : ℕ) ^ 10 * (10 ^ k) ^ 10 ≤ 10 ^ 10 * 3 ^ (21 * k + 1) := by
      have hpk : (10 : ℕ) ^ (10 * k) ≤ (3 ^ 21) ^ k := by
        rw [show (10 : ℕ) ^ (10 * k) = (10 ^ 10) ^ k from pow_mul ..]
        exact Nat.pow_le_pow_left hle2 k
      have hpk' : (10 ^ k) ^ 10 = 10 ^ (10 * k) := by
        rw [← pow_mul]; ring_nf
      have h3k : (3 : ℕ) ^ (21 * k + 1) = 3 * (3 ^ 21) ^ k := by
        rw [pow_add, pow_mul]
        ring
      rw [hpk', h3k]
      calc (11 : ℕ) ^ 10 * 10 ^ (10 * k) ≤ (3 * 10 ^ 10) * 10 ^ (10 * k) :=
              Nat.mul_le_mul_right _ hle1
        _ = 3 * 10 ^ 10 * 10 ^ (10 * k) := by ring
        _ ≤ 3 * 10 ^ 10 * (3 ^ 21) ^ k := Nat.mul_le_mul_left _ hpk
        _ = 10 ^ 10 * (3 * (3 ^ 21) ^ k) := by ring
    have hA10 : 10 ^ 10 * (10 ^ k + k ^ 10) ^ 10 ≤ 10 ^ 10 * 3 ^ (21 * k + 1) :=
      le_trans hA2 hkey
    have hAB : (10 ^ k + k ^ 10) ^ 10 ≤ 3 ^ (21 * k + 1) :=
      Nat.le_of_mul_le_mul_left hA10 (by positivity)
    have hlt : 3 ^ (10 * y) < (10 ^ k + k ^ 10) ^ 10 := by
      have e : 3 ^ (10 * y) = (3 ^ y) ^ 10 := by
        rw [mul_comm 10 y, pow_mul]
      rw [e]
      exact Nat.pow_lt_pow_left (by omega : 3 ^ y < 10 ^ k + k ^ 10) (by norm_num)
    have hge : 3 ^ (21 * k + 1) ≤ 3 ^ (10 * y) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma succ_pow_le (k m : ℕ) (hk : 100 ≤ k) (hm : 101 ^ m ≤ 2 * 100 ^ m) : (k + 1) ^ m ≤ 2 * k ^ m := by
  have h1 : 100 * (k + 1) ≤ 101 * k := by omega
  have h2 : (100 * (k + 1)) ^ m ≤ (101 * k) ^ m := Nat.pow_le_pow_left h1 m
  rw [mul_pow, mul_pow] at h2
  have h5 : (101 : ℕ) ^ m * k ^ m ≤ (2 * 100 ^ m) * k ^ m := Nat.mul_le_mul_right _ hm
  have h6 : 100 ^ m * (k + 1) ^ m ≤ (2 * 100 ^ m) * k ^ m := le_trans h2 h5
  have h7 : (2 * 100 ^ m) * k ^ m = 100 ^ m * (2 * k ^ m) := by ring
  rw [h7] at h6
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)

lemma pow_bound (m : ℕ) (hm : 101 ^ m ≤ 2 * 100 ^ m) (hb : 2 ^ (m + 1) * 100 ^ m ≤ 10 ^ 100) :
    ∀ k, 100 ≤ k → 2 ^ (m + 1) * k ^ m ≤ 10 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hb
  | succ n hn ih =>
    have hs := succ_pow_le n m (by omega) hm
    calc 2 ^ (m + 1) * (n + 1) ^ m ≤ 2 ^ (m + 1) * (2 * n ^ m) := Nat.mul_le_mul_left _ hs
      _ = 2 * (2 ^ (m + 1) * n ^ m) := by ring
      _ ≤ 2 * 10 ^ n := Nat.mul_le_mul_left 2 ih
      _ ≤ 10 * 10 ^ n := Nat.mul_le_mul_right _ (by norm_num)
      _ = 10 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

lemma pow7_bound (k : ℕ) (hk : 100 ≤ k) : 256 * k ^ 7 ≤ 10 ^ k := by
  have hm : (101:ℕ) ^ 7 ≤ 2 * 100 ^ 7 := by norm_num
  have hb : (2:ℕ) ^ (7 + 1) * 100 ^ 7 ≤ 10 ^ 100 := by norm_num
  have h := pow_bound 7 hm hb k hk
  norm_num at h
  exact h

lemma pow9_bound (k : ℕ) (hk : 100 ≤ k) : 1024 * k ^ 9 ≤ 10 ^ k := by
  have hm : (101:ℕ) ^ 9 ≤ 2 * 100 ^ 9 := by norm_num
  have hb : (2:ℕ) ^ (9 + 1) * 100 ^ 9 ≤ 10 ^ 100 := by norm_num
  have h := pow_bound 9 hm hb k hk
  norm_num at h
  exact h

lemma pow369 (k : ℕ) (hk : 100 ≤ k) : 20000 * 100 ^ k ≤ 369 ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h300 : (300:ℕ) ^ 100 = 3 ^ 100 * 100 ^ 100 := by
      rw [show (300:ℕ) = 3 * 100 from by norm_num, mul_pow]
    have hle : (300:ℕ) ^ 100 ≤ 369 ^ 100 := Nat.pow_le_pow_left (by norm_num) 100
    have h3 : (20000:ℕ) ≤ 3 ^ 100 := by decide
    calc 20000 * 100 ^ 100 ≤ 3 ^ 100 * 100 ^ 100 := Nat.mul_le_mul_right _ h3
      _ = 300 ^ 100 := h300.symm
      _ ≤ 369 ^ 100 := hle
  | succ n hn ih =>
    calc 20000 * 100 ^ (n + 1) = 100 * (20000 * 100 ^ n) := by rw [pow_succ]; ring
      _ ≤ 100 * 369 ^ n := Nat.mul_le_mul_left 100 ih
      _ ≤ 369 * 369 ^ n := Nat.mul_le_mul_right _ (by norm_num)
      _ = 369 ^ (n + 1) := by rw [pow_succ]; ring

/-- Step 1: base 3 on the forced band 2k <= y <= 2.1k. -/
def H1 : Prop :=
  ∀ k y : ℕ, 100 ≤ k → 3 ≤ y → Nat.Coprime y k →
    20 * k ≤ 10 * y → 10 * y ≤ 21 * k →
    10 ^ k ≤ 3 ^ y + y ^ 3 → 10 ^ k + k ^ 10 ≤ 3 ^ y + y ^ 3

/-- Step 2: base 7 on the forced band 1.17k <= y <= 1.2k. -/
def H2 : Prop :=
  ∀ k y : ℕ, 100 ≤ k → 7 ≤ y → Nat.Coprime y k →
    117 * k ≤ 100 * y → 10 * y ≤ 12 * k →
    10 ^ k ≤ 7 ^ y + y ^ 7 → 10 ^ k + k ^ 10 ≤ 7 ^ y + y ^ 7

/-- Step 3: base 9 on the forced band 1.04k <= y <= 1.1k. -/
def H3 : Prop :=
  ∀ k y : ℕ, 100 ≤ k → 9 ≤ y → Nat.Coprime y k →
    104 * k ≤ 100 * y → 10 * y ≤ 11 * k →
    10 ^ k ≤ 9 ^ y + y ^ 9 → 10 ^ k + k ^ 10 ≤ 9 ^ y + y ^ 9

/-- Additional numeric bounds (all by `decide`). -/
lemma num_seven_lower : (2:ℕ) * 7 ^ 117 ≤ 10 ^ 100 := by decide
lemma num_seven_upper : (368:ℕ) * 10 ^ 98 ≤ 7 ^ 119 := by decide
lemma num_eleven : (11:ℕ) ^ 100 ≤ 99000 * 10 ^ 100 := by decide
lemma num_nine_lower : (2:ℕ) * 9 ^ 104 ≤ 10 ^ 100 := by decide
lemma num_nine_upper : (1560:ℕ) * 10 ^ 97 ≤ 9 ^ 105 := by decide

lemma band_seven {k y : ℕ} (hk : 100 ≤ k) (h1 : 10 ^ k ≤ 7 ^ y + y ^ 7)
    (h2 : 7 ^ y + y ^ 7 < 10 ^ k + k ^ 10) : 117 * k ≤ 100 * y ∧ 10 * y ≤ 12 * k := by
  have hk10 : 10 * k ^ 10 ≤ 10 ^ k := ten_mul_pow_ten k hk
  have hk7 : 256 * k ^ 7 ≤ 10 ^ k := pow7_bound k hk
  constructor
  · by_contra hcon
    have hy : 100 * y < 117 * k := by omega
    have hlt : (7 ^ y) ^ 100 < (7 ^ 117) ^ k := by
      have hp : 7 ^ (100 * y) < 7 ^ (117 * k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e1 : 7 ^ (100 * y) = (7 ^ y) ^ 100 := by rw [mul_comm 100 y, pow_mul]
      have e2 : 7 ^ (117 * k) = (7 ^ 117) ^ k := pow_mul ..
      rwa [e1, e2] at hp
    have hnum : 2 ^ 100 * (7 ^ 117) ^ k ≤ 10 ^ (100 * k) := by
      have hbase : 2 * 7 ^ 117 ≤ 10 ^ 100 := by decide
      have hp : (2 * 7 ^ 117) ^ k ≤ (10 ^ 100) ^ k := Nat.pow_le_pow_left hbase k
      have e : (10:ℕ) ^ (100 * k) = (10 ^ 100) ^ k := pow_mul ..
      rw [e]
      calc 2 ^ 100 * (7 ^ 117) ^ k ≤ 2 ^ k * (7 ^ 117) ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = (2 * 7 ^ 117) ^ k := (mul_pow 2 (7 ^ 117) k).symm
        _ ≤ (10 ^ 100) ^ k := hp
    have h100 : 2 ^ 100 * (7 ^ y) ^ 100 < (10 ^ k) ^ 100 := by
      have e : (10:ℕ) ^ (100 * k) = (10 ^ k) ^ 100 := by rw [mul_comm 100 k, pow_mul]
      rw [e] at hnum
      exact (Nat.mul_lt_mul_of_pos_left hlt (by positivity)).trans_le hnum
    have h7y : 2 * 7 ^ y < 10 ^ k := by
      by_contra hc
      push_neg at hc
      have hp := Nat.pow_le_pow_left hc 100
      rw [mul_pow] at hp
      exact absurd hp (not_le.mpr h100)
    have hy7 : 2 * y ^ 7 < 10 ^ k := by
      have hy2 : y < 2 * k := by omega
      have hlt2 : y ^ 7 < (2 * k) ^ 7 := Nat.pow_lt_pow_left hy2 (by norm_num)
      have e : (2 * k) ^ 7 = 128 * k ^ 7 := by ring
      rw [e] at hlt2
      omega
    have hsum : 2 * (7 ^ y + y ^ 7) < 2 * 10 ^ k := by omega
    have hsmall : 7 ^ y + y ^ 7 < 10 ^ k := by omega
    omega
  · by_contra hcon
    have hy : 12 * k < 10 * y := by omega
    have hA : 10 * (10 ^ k + k ^ 10) ≤ 11 * 10 ^ k := by nlinarith [hk10]
    have hA3 : (10 ^ k + k ^ 10) ^ 10 ≤ 3 * 10 ^ (10 * k) := by
      have hp := Nat.pow_le_pow_left hA 10
      rw [mul_pow] at hp
      have e1 : (11 * 10 ^ k) ^ 10 = 11 ^ 10 * (10 ^ k) ^ 10 := mul_pow ..
      have e2 : (10:ℕ) ^ (10 * k) = (10 ^ k) ^ 10 := by rw [mul_comm 10 k, pow_mul]
      rw [e1] at hp
      rw [← e2] at hp
      have h11 : (11:ℕ) ^ 10 ≤ 3 * 10 ^ 10 := by decide
      have hp2 : 10 ^ 10 * (10 ^ k + k ^ 10) ^ 10 ≤ 10 ^ 10 * (3 * 10 ^ (10 * k)) := by
        calc 10 ^ 10 * (10 ^ k + k ^ 10) ^ 10 ≤ 11 ^ 10 * 10 ^ (10 * k) := hp
          _ ≤ (3 * 10 ^ 10) * 10 ^ (10 * k) := Nat.mul_le_mul_right _ h11
          _ = 10 ^ 10 * (3 * 10 ^ (10 * k)) := by ring
      exact Nat.le_of_mul_le_mul_left hp2 (by positivity)
    have hlt : (7 ^ y) ^ 10 < (10 ^ k + k ^ 10) ^ 10 := by
      have hp : 7 ^ y < 10 ^ k + k ^ 10 := by omega
      exact Nat.pow_lt_pow_left hp (by norm_num)
    have h12k : 10 ^ (10 * k) ≤ (7 ^ 12) ^ k := by
      have h10 : (10:ℕ) ^ 10 ≤ 7 ^ 12 := by decide
      have hp := Nat.pow_le_pow_left h10 k
      rw [← pow_mul] at hp
      exact hp
    have hge : 7 * (7 ^ 12) ^ k ≤ (7 ^ y) ^ 10 := by
      have hp : 7 ^ (12 * k + 1) ≤ 7 ^ (10 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 7 ^ (12 * k + 1) = 7 * (7 ^ 12) ^ k := by rw [pow_add, pow_mul]; ring
      have e2 : 7 ^ (10 * y) = (7 ^ y) ^ 10 := by rw [mul_comm 10 y, pow_mul]
      rwa [e, e2] at hp
    have h3 : 3 * 10 ^ (10 * k) ≤ 7 * (7 ^ 12) ^ k := by
      calc 3 * 10 ^ (10 * k) ≤ 3 * (7 ^ 12) ^ k := Nat.mul_le_mul_left 3 h12k
        _ ≤ 7 * (7 ^ 12) ^ k := Nat.mul_le_mul_right _ (by norm_num)
    have hfin : (7 ^ y) ^ 10 < (7 ^ y) ^ 10 :=
      lt_of_lt_of_le hlt (le_trans hA3 (le_trans h3 hge))
    exact absurd hfin (lt_irrefl _)

lemma band_nine {k y : ℕ} (hk : 100 ≤ k) (h1 : 10 ^ k ≤ 9 ^ y + y ^ 9)
    (h2 : 9 ^ y + y ^ 9 < 10 ^ k + k ^ 10) : 104 * k ≤ 100 * y ∧ 10 * y ≤ 11 * k := by
  have hk10 : 10 * k ^ 10 ≤ 10 ^ k := ten_mul_pow_ten k hk
  have hk9 : 1024 * k ^ 9 ≤ 10 ^ k := pow9_bound k hk
  constructor
  · by_contra hcon
    have hy : 100 * y < 104 * k := by omega
    have hlt : (9 ^ y) ^ 100 < (9 ^ 104) ^ k := by
      have hp : 9 ^ (100 * y) < 9 ^ (104 * k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have e1 : 9 ^ (100 * y) = (9 ^ y) ^ 100 := by rw [mul_comm 100 y, pow_mul]
      have e2 : 9 ^ (104 * k) = (9 ^ 104) ^ k := pow_mul ..
      rwa [e1, e2] at hp
    have hnum : 2 ^ 100 * (9 ^ 104) ^ k ≤ 10 ^ (100 * k) := by
      have hbase : 2 * 9 ^ 104 ≤ 10 ^ 100 := by decide
      have hp : (2 * 9 ^ 104) ^ k ≤ (10 ^ 100) ^ k := Nat.pow_le_pow_left hbase k
      have e : (10:ℕ) ^ (100 * k) = (10 ^ 100) ^ k := pow_mul ..
      rw [e]
      calc 2 ^ 100 * (9 ^ 104) ^ k ≤ 2 ^ k * (9 ^ 104) ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = (2 * 9 ^ 104) ^ k := (mul_pow 2 (9 ^ 104) k).symm
        _ ≤ (10 ^ 100) ^ k := hp
    have h100 : 2 ^ 100 * (9 ^ y) ^ 100 < (10 ^ k) ^ 100 := by
      have e : (10:ℕ) ^ (100 * k) = (10 ^ k) ^ 100 := by rw [mul_comm 100 k, pow_mul]
      rw [e] at hnum
      exact (Nat.mul_lt_mul_of_pos_left hlt (by positivity)).trans_le hnum
    have h9y : 2 * 9 ^ y < 10 ^ k := by
      by_contra hc
      push_neg at hc
      have hp := Nat.pow_le_pow_left hc 100
      rw [mul_pow] at hp
      exact absurd hp (not_le.mpr h100)
    have hy9 : 2 * y ^ 9 < 10 ^ k := by
      have hy2 : y < 2 * k := by omega
      have hlt2 : y ^ 9 < (2 * k) ^ 9 := Nat.pow_lt_pow_left hy2 (by norm_num)
      have e : (2 * k) ^ 9 = 512 * k ^ 9 := by ring
      rw [e] at hlt2
      omega
    have hsum : 2 * (9 ^ y + y ^ 9) < 2 * 10 ^ k := by omega
    have hsmall : 9 ^ y + y ^ 9 < 10 ^ k := by omega
    omega
  · by_contra hcon
    have hy : 11 * k < 10 * y := by omega
    have hA : 10 * (10 ^ k + k ^ 10) ≤ 11 * 10 ^ k := by nlinarith [hk10]
    have hA3 : (10 ^ k + k ^ 10) ^ 10 ≤ 3 * 10 ^ (10 * k) := by
      have hp := Nat.pow_le_pow_left hA 10
      rw [mul_pow] at hp
      have e1 : (11 * 10 ^ k) ^ 10 = 11 ^ 10 * (10 ^ k) ^ 10 := mul_pow ..
      have e2 : (10:ℕ) ^ (10 * k) = (10 ^ k) ^ 10 := by rw [mul_comm 10 k, pow_mul]
      rw [e1] at hp
      rw [← e2] at hp
      have h11 : (11:ℕ) ^ 10 ≤ 3 * 10 ^ 10 := by decide
      have hp2 : 10 ^ 10 * (10 ^ k + k ^ 10) ^ 10 ≤ 10 ^ 10 * (3 * 10 ^ (10 * k)) := by
        calc 10 ^ 10 * (10 ^ k + k ^ 10) ^ 10 ≤ 11 ^ 10 * 10 ^ (10 * k) := hp
          _ ≤ (3 * 10 ^ 10) * 10 ^ (10 * k) := Nat.mul_le_mul_right _ h11
          _ = 10 ^ 10 * (3 * 10 ^ (10 * k)) := by ring
      exact Nat.le_of_mul_le_mul_left hp2 (by positivity)
    have hlt : (9 ^ y) ^ 10 < (10 ^ k + k ^ 10) ^ 10 := by
      have hp : 9 ^ y < 10 ^ k + k ^ 10 := by omega
      exact Nat.pow_lt_pow_left hp (by norm_num)
    have h11k : 10 ^ (10 * k) ≤ (9 ^ 11) ^ k := by
      have h10 : (10:ℕ) ^ 10 ≤ 9 ^ 11 := by decide
      have hp := Nat.pow_le_pow_left h10 k
      rw [← pow_mul] at hp
      exact hp
    have hge : 9 * (9 ^ 11) ^ k ≤ (9 ^ y) ^ 10 := by
      have hp : 9 ^ (11 * k + 1) ≤ 9 ^ (10 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 9 ^ (11 * k + 1) = 9 * (9 ^ 11) ^ k := by rw [pow_add, pow_mul]; ring
      have e2 : 9 ^ (10 * y) = (9 ^ y) ^ 10 := by rw [mul_comm 10 y, pow_mul]
      rwa [e, e2] at hp
    have h3 : 3 * 10 ^ (10 * k) ≤ 9 * (9 ^ 11) ^ k := by
      calc 3 * 10 ^ (10 * k) ≤ 3 * (9 ^ 11) ^ k := Nat.mul_le_mul_left 3 h11k
        _ ≤ 9 * (9 ^ 11) ^ k := Nat.mul_le_mul_right _ (by norm_num)
    have hfin : (9 ^ y) ^ 10 < (9 ^ y) ^ 10 :=
      lt_of_lt_of_le hlt (le_trans hA3 (le_trans h3 hge))
    exact absurd hfin (lt_irrefl _)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076980_R1.H1 := by
  intro h1 h2 h3 k x y hk hx hxy hcop hl
  by_cases hc : 10 ^ k + k ^ 10 ≤ x ^ y + y ^ x
  · exact hc
  · push_neg at hc
    rcases hx with rfl | rfl | rfl
    · obtain ⟨hb1, hb2⟩ := band_three hk hl hc
      exact h1 k y hk (by omega) hcop hb1 hb2 hl
    · obtain ⟨hb1, hb2⟩ := band_seven hk hl hc
      exact h2 k y hk (by omega) hcop hb1 hb2 hl
    · obtain ⟨hb1, hb2⟩ := band_nine hk hl hc
      exact h3 k y hk (by omega) hcop hb1 hb2 hl

end OMA.R_oeis_a076980_R1_H1_R1
