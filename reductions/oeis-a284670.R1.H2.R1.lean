import OMAReductions.R_oeis_a284670_R1

/-!
After exponent 14 the last fourteen digits repeat with period 4096.
For each representative in the verified tables those digits already
contain 0 through 9; the tables therefore certify infinite progressions
rather than an enlarged finite prefix.
-/

namespace OMA.R_oeis_a284670_R1_H2_R1

open OMA.S_oeis_a284670

private def rep (k : ℕ) : ℕ := 14 + (k - 14) % 4096

private def rem14 (e : ℕ) : ℕ :=
  ((5 ^ (e / 16)) ^ 16 * 5 ^ (e % 16)) % 10 ^ 14

private theorem rem14_eq (e : ℕ) : rem14 e = 5 ^ e % 10 ^ 14 := by
  unfold rem14
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

private theorem digits_suffix (n k d : ℕ) (hd : d ∈ Nat.digits 10 (n % 10 ^ k)) :
    d ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one, Nat.digits_zero] at hd
  | succ k ih =>
    by_cases hz : n % 10 ^ (k + 1) = 0
    · simp [hz] at hd
    have hn : n ≠ 0 := by
      intro h
      exact hz (by simp [h])
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.mem_cons] at hd
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.mem_cons]
    rcases hd with hd | hd
    · left
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))] at hd
    · right
      have he : n % 10 ^ (k + 1) / 10 = (n / 10) % 10 ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [he] at hd
      exact ih _ hd

set_option maxRecDepth 8192 in
private theorem period : 5 ^ 4096 ≡ 1 [MOD 2 ^ 14] := by
  change 5 ^ (256 * 16) ≡ 1 [MOD 2 ^ 14]
  rw [pow_mul]
  decide +kernel

private theorem same_suffix (k : ℕ) (hk : 14 ≤ k) :
    5 ^ k % 10 ^ 14 = rem14 (rep k) := by
  let b := rep k
  let j := (k - 14) / 4096
  have hj : k = b + 4096 * j := by
    dsimp [b, j, rep]
    have he := Nat.mod_add_div (k - 14) 4096
    omega
  have hb : 14 ≤ b := by dsimp [b, rep]; omega
  have hp : ((5 : ℕ) ^ 4096) ^ j ≡ 1 [MOD 2 ^ 14] := by
    simpa only [one_pow] using period.pow j
  have hu : 1 ≤ ((5 : ℕ) ^ 4096) ^ j := by
    exact Nat.succ_le_of_lt (pow_pos (pow_pos (by decide : 0 < 5) _) _)
  have hd : 2 ^ 14 ∣ ((5 : ℕ) ^ 4096) ^ j - 1 :=
    (Nat.modEq_iff_dvd' hu).mp hp.symm
  have hbdiv : 5 ^ 14 ∣ 5 ^ b := Nat.pow_dvd_pow 5 hb
  have hh : 10 ^ 14 ∣ 5 ^ b * (((5 : ℕ) ^ 4096) ^ j - 1) := by
    rw [show 10 ^ 14 = 5 ^ 14 * 2 ^ 14 by decide]
    exact Nat.mul_dvd_mul hbdiv hd
  have hle : (5 : ℕ) ^ b ≤ 5 ^ b * (5 ^ 4096) ^ j := by
    simpa only [mul_one] using Nat.mul_le_mul_left (5 ^ b) hu
  have hcong : (5 : ℕ) ^ b ≡ 5 ^ b * (5 ^ 4096) ^ j [MOD 10 ^ 14] :=
    (Nat.modEq_iff_dvd' hle).mpr (by simpa [Nat.mul_sub_left_distrib] using hh)
  rw [rem14_eq]
  change (5 : ℕ) ^ k ≡ 5 ^ b [MOD 10 ^ 14]
  conv_lhs => rw [hj, pow_add, pow_mul]
  exact hcong.symm

private theorem read_suffix {k : ℕ} (hk : 14 ≤ k)
    (h : (Nat.digits 10 (rem14 (rep k))).toFinset = Finset.range 10) : P k := by
  unfold P
  ext d
  simp only [List.mem_toFinset, Finset.mem_range]
  constructor
  · exact Nat.digits_lt_base (by decide)
  · intro hd
    apply digits_suffix _ 14 d
    rw [same_suffix k hk]
    have hmem : d ∈ (Nat.digits 10 (rem14 (rep k))).toFinset := by
      rw [h]
      exact Finset.mem_range.mpr hd
    exact List.mem_toFinset.mp hmem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem even_checked : ∀ e ∈ ([
    72, 116, 188, 250, 252, 300, 432, 444, 448, 470, 560, 716,
    784, 826, 862, 956, 1136, 1236, 1248, 1328, 1468, 1576, 1594, 1694,
    1816, 1872, 1980, 2006, 2036, 2070, 2164, 2236, 2240, 2300, 2324, 2352,
    2364, 2432, 2480, 2492, 2736, 2874, 2910, 3004, 3284, 3312, 3376, 3516,
    3620, 3624, 3740, 3742, 3924, 4026, 4028, 4084] : List ℕ),
    (Nat.digits 10 (rem14 e)).toFinset = Finset.range 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem odd_checked : ∀ e ∈ ([
    19, 49, 61, 77, 253, 315, 317, 719, 855, 981, 1011, 1043,
    1083, 1199, 1339, 1351, 1437, 1479, 1597, 1689, 1757, 1873, 1879, 2005,
    2067, 2109, 2247, 2345, 2363, 2561, 2875, 2903, 3017, 3059, 3131, 3387,
    3667, 3805, 4053] : List ℕ),
    (Nat.digits 10 (rem14 e)).toFinset = Finset.range 10 := by decide +kernel

/-- Even exponents other than the certified progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → Even k →
    14 + (k - 14) % 4096 ∉ ([
    72, 116, 188, 250, 252, 300, 432, 444, 448, 470, 560, 716,
    784, 826, 862, 956, 1136, 1236, 1248, 1328, 1468, 1576, 1594, 1694,
    1816, 1872, 1980, 2006, 2036, 2070, 2164, 2236, 2240, 2300, 2324, 2352,
    2364, 2432, 2480, 2492, 2736, 2874, 2910, 3004, 3284, 3312, 3376, 3516,
    3620, 3624, 3740, 3742, 3924, 4026, 4028, 4084] : List ℕ) → P k

/-- Odd exponents other than the certified progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → Odd k →
    14 + (k - 14) % 4096 ∉ ([
    19, 49, 61, 77, 253, 315, 317, 719, 855, 981, 1011, 1043,
    1083, 1199, 1339, 1351, 1437, 1479, 1597, 1689, 1757, 1873, 1879, 2005,
    2067, 2109, 2247, 2345, 2363, 2561, 2875, 2903, 3017, 3059, 3131, 3387,
    3667, 3805, 4053] : List ℕ) → P k

theorem main : H1 → H2 → OMA.R_oeis_a284670_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with he | ho
  · by_cases hw : rep k ∈ ([
    72, 116, 188, 250, 252, 300, 432, 444, 448, 470, 560, 716,
    784, 826, 862, 956, 1136, 1236, 1248, 1328, 1468, 1576, 1594, 1694,
    1816, 1872, 1980, 2006, 2036, 2070, 2164, 2236, 2240, 2300, 2324, 2352,
    2364, 2432, 2480, 2492, 2736, 2874, 2910, 3004, 3284, 3312, 3376, 3516,
    3620, 3624, 3740, 3742, 3924, 4026, 4028, 4084] : List ℕ)
    · exact read_suffix (by omega) (even_checked _ hw)
    · exact h1 k hk he hw
  · by_cases hw : rep k ∈ ([
    19, 49, 61, 77, 253, 315, 317, 719, 855, 981, 1011, 1043,
    1083, 1199, 1339, 1351, 1437, 1479, 1597, 1689, 1757, 1873, 1879, 2005,
    2067, 2109, 2247, 2345, 2363, 2561, 2875, 2903, 3017, 3059, 3131, 3387,
    3667, 3805, 4053] : List ℕ)
    · exact read_suffix (by omega) (odd_checked _ hw)
    · exact h2 k hk ho hw

end OMA.R_oeis_a284670_R1_H2_R1
