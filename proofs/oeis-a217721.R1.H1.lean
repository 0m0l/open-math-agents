import OMAReductions.R_oeis_a217721_R1

-- Step oeis-a217721.R1.H1: hypothesis H1 of reduction oeis-a217721.R1
-- Credit: @58trgrgy2s-oss
-- For 2 <= n <= 3000: with 2^k <= n, logb 2 n >= k, and an explicit prime n^2 - d with d <= k^2
-- (wheel trial division, chunked by k); n = 3, 6 use logb 2 9 >= 3, logb 2 36 >= 5.

namespace OMA.P_oeis_a217721_R1_H1

/-- trial division by `d, d + 2, d + 6, d + 8, …` (the numbers `≡ ±1 mod 6` from `d ≡ 5`) -/
def pw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt n (d * d) ||
      (!(Nat.beq (n % d) 0) && !(Nat.beq (n % (d + 2)) 0) && pw n f (d + 6))
theorem pw_sound (n : ℕ) : ∀ (f d : ℕ), d % 6 = 5 → pw n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → (e % 6 = 1 ∨ e % 6 = 5) → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [pw] at h
  | succ f ih =>
    intro d hd h e hde hen he6
    simp only [pw, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.beq_eq, ne_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · have hc : e = d ∨ e = d + 2 ∨ d + 6 ≤ e := by omega
      rcases hc with rfl | rfl | hc
      · exact h1
      · exact h2
      · exact ih (d + 6) (by omega) h3 e hc hen he6

/-- primality from the 6-wheel trial division -/
def pt (n : ℕ) : Bool :=
  Nat.ble 5 n && !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && pw n 1000 5

theorem pt_sound (n : ℕ) (h : pt n = true) : n.Prime := by
  simp only [pt, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, Nat.beq_eq,
    ne_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hw⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm5 : 5 ≤ n.minFac := by
    have := hmp.two_le
    rcases (show n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ 5 ≤ n.minFac by omega) with
      h | h | h | h
    · exact absurd h hm2
    · exact absurd h hm3
    · exfalso; rw [h] at hmp; norm_num at hmp
    · exact h
  have h6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by
    have a2 : ¬ 2 ∣ n.minFac := fun hd =>
      hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd).symm
    have a3 : ¬ 3 ∣ n.minFac := fun hd =>
      hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd).symm
    omega
  exact pw_sound n 1000 5 rfl hw n.minFac hm5 (by nlinarith) h6
    (Nat.mod_eq_zero_of_dvd hdvd)

def go (k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: l => Nat.ble d (k * k) && Nat.ble d (n * n) && pt (n * n - d) && go k (n + 1) l

theorem go_sound (k : ℕ) : ∀ (l : List ℕ) (n b : ℕ), go k n l = true → n + l.length = b →
    ∀ m, n ≤ m → m < b → ∃ d, d ≤ k * k ∧ d ≤ m * m ∧ (m * m - d).Prime := by
  intro l
  induction l with
  | nil => intro n b _ hb m h1 h2; simp at hb; omega
  | cons d l ih =>
    intro n b h hb m h1 h2
    simp only [go, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨hk, hn⟩, hp⟩, hg⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨d, hk, hn, pt_sound _ hp⟩
    · exact ih (n + 1) b hg (by simp at hb; omega) m hlt h2

theorem key (n d : ℕ) (hL : (d : ℝ) ≤ Real.logb 2 n ^ 2) (hdn : d ≤ n * n)
    (hp : (n * n - d).Prime) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2 := by
  refine ⟨n * n - d, hp, ?_, by rw [sq]; omega⟩
  rw [Nat.cast_sub hdn]
  push_cast
  nlinarith

theorem keyk (n k d : ℕ) (hn : 0 < n) (hk : 2 ^ k ≤ n) (hd : d ≤ k * k) (hdn : d ≤ n * n)
    (hp : (n * n - d).Prime) :
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2 := by
  apply key n d _ hdn hp
  have h1 : (k : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
    exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ k := by positivity
  have : (d : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast hd
  nlinarith

theorem sp3 : ∃ p : ℕ, p.Prime ∧ ((3 : ℕ) : ℝ) ^ 2 - Real.logb 2 (3 : ℕ) ^ 2 ≤ p ∧ p ≤ 3 ^ 2 := by
  apply key 3 2 _ (by norm_num) (by norm_num)
  have h9 : Real.logb 2 (9 : ℝ) = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
  have h8 : (3 : ℝ) ≤ Real.logb 2 9 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  push_cast
  nlinarith

theorem sp6 : ∃ p : ℕ, p.Prime ∧ ((6 : ℕ) : ℝ) ^ 2 - Real.logb 2 (6 : ℕ) ^ 2 ≤ p ∧ p ≤ 6 ^ 2 := by
  apply key 6 5 _ (by norm_num) (by norm_num)
  have h9 : Real.logb 2 (36 : ℝ) = 2 * Real.logb 2 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
  have h8 : (5 : ℝ) ≤ Real.logb 2 36 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  push_cast
  nlinarith

set_option maxHeartbeats 2000000 in
theorem ch0 : ∀ m, 8 ≤ m → m < 16 → ∃ d, d ≤ 3 * 3 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 3 [3, 2, 3, 8, 5, 2, 3, 2] 8 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch1 : ∀ m, 16 ≤ m → m < 32 → ∃ d, d ≤ 4 * 4 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 4 [5, 6, 7, 2, 3, 2, 5, 6, 5, 6, 3, 2, 11, 2, 13, 8] 16 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch2 : ∀ m, 32 ≤ m → m < 64 → ∃ d, d ≤ 5 * 5 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 5 [3, 2, 3, 2, 5, 2, 5, 10, 3, 12, 5, 2, 3, 8, 3, 2, 7, 2, 23, 8, 5, 6, 7, 2, 15, 20, 3, 12, 7, 2, 11, 2] 32 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch3 : ∀ m, 64 ≤ m → m < 128 → ∃ d, d ≤ 6 * 6 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 6 [3, 6, 7, 6, 3, 2, 11, 2, 5, 6, 5, 2, 27, 2, 5, 12, 3, 8, 5, 6, 13, 6, 3, 8, 3, 2, 7, 8, 3, 2, 5, 12, 7, 6, 3, 10, 27, 8, 5, 2, 17, 22, 23, 2, 7, 14, 3, 20, 3, 6, 13, 6, 5, 2, 3, 2, 11, 2, 5, 8, 3, 6, 17, 2] 64 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch4 : ∀ m, 128 ≤ m → m < 256 → ∃ d, d ≤ 7 * 7 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 7 [3, 8, 11, 2, 5, 6, 17, 2, 3, 12, 7, 2, 3, 14, 3, 6, 5, 2, 3, 8, 11, 8, 17, 14, 5, 10, 27, 2, 7, 18, 11, 20, 11, 2, 7, 8, 3, 14, 5, 6, 5, 2, 21, 10, 3, 2, 5, 32, 5, 2, 17, 12, 19, 12, 5, 2, 5, 8, 5, 6, 5, 44, 3, 2, 7, 6, 3, 14, 23, 6, 5, 20, 11, 14, 3, 6, 5, 2, 3, 8, 3, 12, 11, 2, 5, 8, 17, 6, 7, 2, 3, 10, 3, 18, 5, 2, 17, 26, 5, 8, 7, 8, 11, 2, 5, 2, 5, 6, 5, 2, 11, 2, 7, 8, 15, 20, 23, 8, 7, 2, 11, 10, 3, 12, 5, 2, 3, 14] 128 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch5 : ∀ m, 256 ≤ m → m < 512 → ∃ d, d ≤ 8 * 8 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 8 [15, 2, 11, 2, 11, 8, 5, 6, 5, 2, 3, 2, 3, 8, 7, 8, 11, 2, 35, 6, 13, 12, 5, 2, 33, 20, 31, 12, 5, 2, 23, 8, 5, 24, 11, 8, 5, 2, 13, 12, 3, 32, 3, 2, 11, 2, 5, 2, 3, 24, 7, 20, 15, 2, 3, 18, 17, 2, 23, 2, 17, 6, 5, 12, 3, 34, 3, 2, 5, 6, 3, 8, 3, 8, 7, 14, 3, 8, 17, 2, 19, 2, 15, 8, 3, 2, 5, 6, 39, 52, 15, 8, 23, 12, 3, 10, 17, 8, 5, 2, 3, 2, 5, 2, 7, 14, 3, 10, 5, 12, 7, 6, 15, 22, 3, 2, 11, 6, 5, 8, 5, 6, 11, 12, 17, 22, 21, 6, 5, 18, 5, 2, 11, 18, 7, 2, 15, 10, 5, 6, 17, 30, 11, 2, 21, 12, 5, 18, 5, 2, 5, 32, 7, 12, 11, 8, 11, 12, 13, 2, 3, 22, 3, 18, 11, 2, 15, 8, 27, 2, 17, 20, 17, 2, 21, 8, 5, 12, 5, 2, 3, 48, 7, 24, 3, 2, 5, 2, 13, 8, 15, 2, 5, 2, 7, 8, 3, 8, 33, 8, 5, 6, 21, 10, 3, 14, 37, 6, 17, 8, 35, 2, 5, 2, 3, 10, 5, 18, 7, 6, 5, 10, 5, 8, 7, 2, 17, 10, 17, 14, 29, 6, 3, 2, 11, 2, 5, 18, 3, 2, 5, 2, 5, 14, 11, 8, 3, 6, 13, 2, 3, 32, 3, 48, 11, 20] 256 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch6 : ∀ m, 512 ≤ m → m < 1024 → ∃ d, d ≤ 9 * 9 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 9 [5, 2, 17, 18, 17, 12, 27, 10, 21, 12, 7, 2, 47, 2, 3, 26, 17, 18, 3, 2, 15, 6, 5, 26, 5, 8, 5, 12, 31, 2, 15, 20, 27, 2, 17, 12, 3, 20, 17, 8, 17, 6, 3, 8, 5, 6, 5, 12, 3, 2, 15, 8, 19, 2, 17, 20, 11, 2, 7, 18, 5, 2, 3, 2, 7, 8, 15, 20, 3, 18, 7, 2, 15, 14, 3, 2, 5, 18, 3, 40, 5, 6, 5, 2, 5, 10, 11, 8, 13, 18, 11, 20, 15, 6, 5, 2, 3, 2, 33, 20, 7, 8, 27, 2, 5, 32, 7, 8, 17, 2, 33, 12, 7, 44, 3, 8, 15, 14, 13, 12, 15, 8, 3, 6, 7, 2, 21, 10, 3, 24, 7, 6, 5, 2, 5, 6, 11, 12, 21, 10, 3, 2, 5, 8, 3, 28, 3, 14, 7, 8, 3, 2, 3, 8, 5, 2, 3, 20, 17, 2, 5, 6, 23, 22, 17, 2, 7, 24, 23, 8, 5, 6, 23, 6, 3, 10, 17, 12, 11, 12, 3, 40, 3, 8, 5, 32, 17, 28, 11, 24, 5, 18, 3, 8, 27, 30, 7, 12, 27, 8, 3, 2, 13, 2, 15, 8, 5, 2, 11, 24, 3, 10, 5, 18, 5, 2, 3, 58, 33, 20, 13, 2, 5, 8, 3, 6, 13, 12, 17, 10, 11, 2, 7, 48, 3, 2, 21, 24, 7, 2, 15, 10, 23, 12, 5, 2, 17, 32, 11, 2, 5, 2, 23, 8, 15, 12, 13, 20, 3, 14, 3, 6, 7, 2, 23, 10, 23, 2, 7, 32, 27, 28, 17, 2, 5, 6, 11, 2, 3, 18, 7, 8, 3, 32, 3, 2, 23, 30, 3, 20, 5, 8, 5, 6, 3, 2, 11, 42, 23, 2, 11, 20, 5, 14, 13, 2, 3, 22, 21, 24, 41, 6, 5, 2, 17, 6, 37, 8, 11, 8, 3, 8, 47, 8, 5, 8, 5, 14, 41, 2, 5, 8, 5, 38, 17, 12, 3, 8, 11, 14, 7, 20, 15, 26, 5, 6, 5, 8, 21, 38, 17, 2, 13, 6, 15, 20, 3, 14, 13, 8, 11, 8, 17, 2, 17, 6, 3, 10, 23, 2, 5, 26, 3, 28, 15, 6, 7, 30, 27, 14, 3, 20, 13, 6, 5, 2, 15, 14, 7, 2, 3, 8, 5, 8, 43, 18, 5, 10, 29, 38, 5, 6, 5, 22, 5, 26, 23, 8, 3, 14, 3, 30, 13, 6, 5, 8, 17, 24, 13, 2, 11, 10, 3, 8, 17, 20, 5, 10, 21, 8, 31, 2, 3, 2, 23, 6, 13, 8, 17, 2, 11, 12, 7, 18, 3, 10, 5, 2, 11, 8, 21, 8, 3, 12, 5, 18, 15, 8, 11, 14, 7, 2, 5, 8, 3, 12, 7, 2, 11, 20, 15, 18, 5, 6, 33, 2, 17, 8, 19, 14, 5, 2, 3, 2, 5, 12, 3, 10, 17, 12, 41, 2, 3, 22, 5, 12, 11, 24, 21, 8, 41, 2, 5, 6, 23, 8, 5, 24, 13, 2, 5, 2] 512 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch7 : ∀ m, 1024 ≤ m → m < 1536 → ∃ d, d ≤ 10 * 10 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 10 [3, 14, 13, 6, 5, 2, 17, 12, 5, 6, 15, 2, 17, 12, 23, 12, 17, 22, 11, 6, 17, 2, 15, 8, 3, 14, 17, 2, 15, 8, 3, 6, 5, 2, 5, 28, 3, 8, 7, 6, 5, 32, 17, 6, 5, 2, 11, 2, 17, 2, 13, 6, 3, 10, 3, 20, 7, 8, 3, 22, 17, 2, 7, 6, 5, 14, 27, 2, 11, 18, 23, 26, 15, 48, 41, 32, 21, 2, 3, 6, 29, 6, 5, 40, 5, 8, 11, 12, 3, 2, 5, 14, 5, 26, 3, 2, 23, 20, 7, 8, 3, 2, 3, 6, 5, 8, 3, 20, 17, 6, 13, 12, 5, 32, 11, 8, 17, 2, 27, 2, 5, 24, 5, 2, 17, 2, 17, 18, 5, 2, 5, 26, 3, 2, 5, 18, 17, 2, 15, 12, 7, 24, 27, 10, 3, 12, 31, 12, 21, 8, 5, 2, 17, 2, 3, 14, 21, 8, 5, 12, 33, 14, 3, 6, 13, 30, 3, 28, 17, 6, 7, 12, 3, 2, 3, 20, 11, 8, 3, 20, 5, 56, 17, 12, 3, 10, 21, 2, 5, 8, 3, 8, 17, 18, 5, 14, 21, 8, 3, 2, 23, 6, 17, 8, 63, 12, 23, 2, 5, 2, 23, 6, 7, 12, 5, 2, 39, 2, 13, 6, 15, 28, 3, 20, 5, 12, 29, 2, 5, 2, 5, 14, 3, 8, 15, 48, 13, 2, 5, 20, 3, 2, 5, 2, 3, 8, 41, 8, 7, 6, 5, 38, 3, 8, 7, 14, 47, 8, 11, 56, 43, 6, 5, 2, 3, 2, 17, 24, 5, 68, 3, 6, 7, 2, 3, 8, 33, 12, 13, 6, 33, 32, 35, 2, 7, 12, 11, 2, 5, 8, 5, 18, 3, 26, 21, 14, 7, 2, 23, 10, 23, 26, 7, 6, 5, 10, 27, 2, 7, 8, 15, 14, 5, 8, 11, 8, 17, 8, 3, 2, 5, 32, 33, 26, 5, 20, 7, 8, 3, 10, 47, 14, 17, 2, 11, 2, 21, 14, 5, 2, 17, 2, 17, 2, 7, 8, 41, 20, 15, 60, 19, 8, 3, 20, 3, 2, 89, 8, 15, 8, 5, 6, 5, 6, 3, 10, 11, 2, 5, 2, 5, 8, 15, 6, 13, 14, 27, 14, 27, 6, 7, 26, 5, 32, 17, 2, 11, 14, 15, 10, 17, 2, 17, 6, 3, 8, 3, 18, 7, 12, 17, 8, 15, 6, 5, 2, 17, 20, 3, 30, 13, 2, 5, 8, 21, 12, 37, 12, 11, 2, 3, 12, 43, 2, 11, 8, 3, 20, 5, 20, 3, 28, 15, 6, 7, 12, 27, 2, 3, 2, 17, 6, 5, 10, 15, 38, 17, 12, 21, 22, 3, 24, 5, 26, 11, 20, 11, 8, 17, 12, 3, 26, 65, 8, 7, 8, 11, 2, 23, 6, 13, 32, 3, 32, 17, 2, 13, 18, 5, 22, 23, 6, 5, 8, 15, 10, 3, 12, 5, 6, 3, 46, 33, 2, 5, 54, 11, 2, 3, 8, 5, 2, 23, 32, 3, 20, 7, 12, 23, 8, 27, 6] 1024 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch8 : ∀ m, 1536 ≤ m → m < 2048 → ∃ d, d ≤ 10 * 10 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 10 [29, 6, 5, 10, 57, 32, 7, 8, 3, 2, 5, 20, 47, 2, 3, 10, 15, 12, 5, 18, 17, 8, 15, 12, 31, 2, 5, 2, 5, 6, 13, 2, 15, 28, 3, 14, 5, 8, 5, 8, 23, 56, 5, 8, 17, 10, 5, 26, 19, 6, 17, 8, 11, 8, 23, 14, 5, 22, 5, 14, 5, 2, 3, 8, 11, 2, 37, 2, 5, 22, 15, 6, 5, 12, 11, 2, 21, 6, 19, 6, 17, 2, 17, 2, 13, 14, 5, 10, 3, 44, 5, 18, 3, 8, 11, 24, 31, 6, 5, 8, 3, 6, 31, 2, 27, 10, 27, 20, 13, 8, 3, 22, 5, 8, 23, 18, 3, 2, 3, 8, 13, 6, 11, 10, 33, 20, 11, 18, 3, 26, 5, 12, 7, 48, 11, 22, 17, 2, 19, 6, 17, 10, 15, 2, 13, 2, 3, 32, 5, 8, 5, 2, 5, 10, 3, 8, 5, 2, 15, 2, 5, 6, 7, 8, 21, 2, 5, 2, 13, 12, 3, 38, 3, 32, 13, 48, 33, 8, 3, 2, 19, 2, 11, 14, 17, 2, 31, 12, 5, 32, 3, 2, 5, 12, 21, 14, 5, 8, 19, 6, 5, 2, 27, 20, 61, 2, 3, 10, 5, 6, 5, 6, 3, 2, 3, 2, 5, 26, 5, 8, 17, 18, 13, 8, 53, 52, 3, 6, 17, 24, 15, 8, 3, 38, 13, 8, 5, 52, 15, 6, 23, 18, 11, 14, 29, 14, 7, 2, 3, 2, 3, 6, 5, 14, 27, 38, 51, 12, 5, 18, 77, 2, 5, 24, 11, 12, 5, 8, 23, 24, 5, 2, 3, 8, 17, 12, 5, 12, 3, 34, 15, 8, 5, 2, 11, 34, 45, 18, 5, 8, 3, 2, 5, 8, 7, 24, 15, 20, 15, 12, 13, 12, 15, 2, 11, 2, 5, 30, 3, 26, 23, 18, 5, 2, 17, 32, 3, 12, 17, 6, 23, 10, 21, 8, 13, 2, 5, 26, 17, 24, 19, 2, 11, 10, 23, 48, 7, 18, 15, 2, 15, 18, 17, 12, 3, 10, 3, 60, 19, 2, 5, 10, 15, 14, 23, 14, 15, 32, 33, 2, 19, 2, 11, 34, 3, 12, 5, 6, 3, 34, 3, 18, 13, 2, 21, 2, 3, 2, 13, 6, 29, 26, 11, 18, 13, 8, 21, 2, 3, 2, 19, 6, 11, 8, 17, 2, 37, 12, 17, 8, 17, 50, 7, 8, 11, 10, 17, 48, 5, 18, 17, 2, 57, 8, 7, 54, 5, 2, 23, 8, 5, 6, 17, 20, 27, 24, 7, 48, 29, 2, 3, 20, 13, 2, 3, 8, 21, 32, 19, 2, 29, 26, 3, 2, 17, 8, 5, 8, 15, 8, 7, 6, 17, 2, 17, 20, 11, 12, 5, 8, 17, 2, 7, 12, 29, 2, 3, 18, 13, 8, 15, 40, 5, 12, 7, 44, 15, 62, 3, 6, 13, 6, 15, 10, 41, 2, 13, 6, 39, 14, 3, 12, 7, 18, 11, 2, 17, 20, 7, 2, 3, 2, 11, 8, 7, 20, 17, 2, 5, 6, 13, 20] 1536 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch9 : ∀ m, 2048 ≤ m → m < 2524 → ∃ d, d ≤ 11 * 11 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 11 [3, 22, 11, 8, 11, 2, 15, 22, 27, 2, 13, 2, 3, 14, 15, 6, 19, 6, 17, 8, 3, 14, 7, 30, 11, 2, 15, 6, 19, 2, 3, 20, 17, 2, 5, 6, 27, 28, 39, 2, 5, 24, 17, 2, 3, 2, 13, 2, 15, 10, 3, 12, 19, 2, 15, 10, 3, 2, 53, 2, 11, 2, 27, 20, 7, 2, 17, 14, 3, 6, 17, 14, 17, 8, 5, 30, 7, 18, 5, 32, 15, 2, 7, 8, 21, 2, 5, 8, 77, 2, 11, 32, 33, 12, 5, 20, 5, 14, 5, 12, 11, 18, 11, 2, 11, 6, 7, 14, 3, 26, 17, 18, 47, 8, 5, 2, 33, 8, 17, 8, 5, 10, 11, 2, 7, 18, 15, 22, 27, 2, 7, 2, 21, 10, 3, 2, 67, 24, 3, 8, 5, 68, 11, 30, 23, 40, 15, 12, 23, 12, 11, 28, 3, 14, 17, 6, 47, 22, 35, 6, 5, 12, 3, 2, 3, 6, 23, 18, 5, 22, 17, 8, 11, 14, 3, 20, 45, 2, 17, 2, 17, 14, 3, 20, 13, 6, 3, 22, 3, 12, 37, 2, 11, 2, 33, 8, 7, 26, 3, 2, 3, 12, 11, 8, 3, 10, 33, 6, 17, 6, 5, 10, 51, 2, 17, 8, 3, 46, 5, 18, 17, 2, 23, 20, 17, 2, 5, 38, 5, 2, 15, 24, 13, 44, 5, 2, 33, 8, 5, 2, 17, 10, 23, 44, 47, 20, 57, 28, 3, 2, 5, 12, 21, 10, 11, 2, 37, 26, 17, 22, 17, 2, 43, 14, 21, 22, 15, 2, 7, 6, 5, 14, 17, 8, 5, 30, 3, 26, 17, 42, 11, 8, 17, 8, 5, 30, 13, 8, 17, 2, 11, 12, 29, 12, 11, 10, 35, 2, 55, 8, 11, 22, 21, 12, 11, 6, 5, 26, 3, 48, 7, 2, 11, 8, 11, 6, 5, 6, 3, 10, 15, 12, 7, 24, 11, 8, 3, 2, 29, 8, 3, 14, 3, 2, 13, 20, 3, 34, 33, 8, 5, 2, 39, 10, 5, 2, 29, 14, 17, 10, 5, 14, 19, 2, 17, 22, 17, 6, 7, 12, 5, 14, 3, 14, 11, 2, 23, 8, 3, 6, 7, 18, 21, 2, 11, 2, 13, 6, 27, 8, 3, 44, 37, 2, 15, 22, 5, 14, 5, 12, 3, 8, 11, 8, 13, 18, 3, 22, 33, 6, 7, 2, 11, 14, 21, 20, 29, 2, 5, 32, 5, 12, 13, 48, 3, 28, 29, 2, 13, 26, 75, 2, 11, 12, 7, 12, 39, 26, 27, 6, 11, 12, 23, 8, 3, 6, 5, 2, 3, 10, 3, 8, 19, 2, 5, 10, 33, 12, 59, 20, 3, 32, 11, 8, 31, 8, 3, 32, 3, 2, 17, 18, 3, 2, 11, 2, 7, 2, 3, 28, 27, 14, 47, 60, 15, 8] 2048 _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem ch10 : ∀ m, 2524 ≤ m → m < 3001 → ∃ d, d ≤ 11 * 11 ∧ d ≤ m * m ∧ (m * m - d).Prime :=
  go_sound 11 [5, 8, 7, 110, 21, 2, 27, 18, 5, 2, 15, 44, 23, 8, 5, 8, 27, 2, 3, 2, 17, 6, 15, 28, 17, 2, 13, 14, 5, 8, 5, 2, 13, 30, 5, 22, 23, 14, 11, 2, 3, 8, 3, 8, 5, 2, 17, 52, 3, 20, 17, 18, 27, 2, 35, 18, 7, 8, 5, 8, 27, 2, 5, 12, 3, 2, 11, 2, 17, 6, 3, 8, 17, 2, 11, 2, 11, 20, 15, 2, 47, 56, 5, 20, 11, 44, 23, 2, 11, 10, 3, 8, 5, 30, 3, 2, 17, 8, 7, 2, 5, 34, 3, 20, 41, 8, 17, 14, 3, 20, 5, 6, 15, 2, 11, 8, 13, 14, 5, 8, 15, 6, 5, 2, 17, 38, 33, 30, 11, 2, 3, 52, 17, 18, 7, 14, 3, 14, 3, 20, 5, 2, 23, 2, 5, 12, 67, 8, 3, 26, 17, 14, 5, 8, 17, 2, 23, 2, 7, 6, 5, 14, 23, 6, 17, 12, 57, 10, 21, 12, 7, 12, 5, 8, 5, 32, 7, 2, 3, 2, 23, 48, 29, 2, 11, 40, 59, 8, 5, 6, 5, 2, 5, 2, 65, 8, 3, 2, 11, 18, 7, 2, 27, 20, 3, 2, 23, 48, 15, 10, 39, 2, 5, 2, 5, 2, 3, 8, 35, 18, 17, 28, 15, 12, 5, 2, 3, 10, 23, 6, 19, 6, 17, 10, 3, 2, 7, 8, 15, 8, 33, 6, 17, 8, 3, 28, 17, 32, 17, 2, 27, 22, 15, 6, 37, 2, 3, 10, 3, 12, 59, 2, 23, 20, 15, 12, 61, 12, 3, 10, 3, 2, 7, 6, 21, 20, 39, 14, 7, 6, 39, 26, 3, 2, 7, 2, 11, 8, 21, 18, 53, 14, 23, 22, 3, 14, 11, 2, 21, 8, 15, 8, 7, 32, 3, 10, 23, 8, 41, 6, 33, 34, 33, 2, 5, 42, 17, 14, 3, 18, 5, 8, 3, 8, 3, 2, 79, 14, 3, 20, 17, 2, 13, 12, 3, 10, 3, 20, 47, 12, 17, 26, 5, 32, 17, 2, 17, 2, 3, 8, 5, 6, 5, 10, 11, 8, 19, 14, 23, 2, 3, 12, 7, 12, 11, 2, 11, 8, 11, 8, 47, 22, 47, 2, 11, 12, 59, 8, 17, 6, 5, 18, 5, 8, 45, 18, 23, 2, 3, 52, 5, 6, 17, 8, 17, 34, 11, 8, 7, 8, 3, 2, 5, 18, 17, 38, 17, 2, 5, 2, 23, 44, 27, 8, 21, 20, 11, 2, 15, 8, 15, 6, 13, 20, 21, 20, 3, 8, 13, 18, 15, 2, 3, 6, 11, 14, 53, 10, 5, 48, 29, 6, 3, 32, 11, 20, 13, 8, 5, 2, 17, 12, 7, 2, 5, 22, 21, 14, 47, 6, 3, 22, 5, 6, 13, 38, 3, 20, 41, 8, 5, 14, 15, 2, 23, 20, 7] 2524 _ (by decide +kernel) (by decide +kernel)
end OMA.P_oeis_a217721_R1_H1

open OMA.P_oeis_a217721_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a217721_R1.H1 := by
  intro n h1 h2
  by_cases s3 : n = 3
  · subst s3; exact sp3
  by_cases s6 : n = 6
  · subst s6; exact sp6
  have small : n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ 8 ≤ n := by omega
  rcases small with rfl | rfl | rfl | rfl | h8
  · exact keyk 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyk 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyk 5 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact keyk 7 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc : ∃ k, 2 ^ k ≤ n ∧ ∃ d, d ≤ k * k ∧ d ≤ n * n ∧ (n * n - d).Prime := by
    by_cases h0 : n < 16
    · exact ⟨3, by norm_num; omega, ch0 n (by omega) h0⟩
    by_cases h1 : n < 32
    · exact ⟨4, by norm_num; omega, ch1 n (by omega) h1⟩
    by_cases h2 : n < 64
    · exact ⟨5, by norm_num; omega, ch2 n (by omega) h2⟩
    by_cases h3 : n < 128
    · exact ⟨6, by norm_num; omega, ch3 n (by omega) h3⟩
    by_cases h4 : n < 256
    · exact ⟨7, by norm_num; omega, ch4 n (by omega) h4⟩
    by_cases h5 : n < 512
    · exact ⟨8, by norm_num; omega, ch5 n (by omega) h5⟩
    by_cases h6 : n < 1024
    · exact ⟨9, by norm_num; omega, ch6 n (by omega) h6⟩
    by_cases h7 : n < 1536
    · exact ⟨10, by norm_num; omega, ch7 n (by omega) h7⟩
    by_cases h8 : n < 2048
    · exact ⟨10, by norm_num; omega, ch8 n (by omega) h8⟩
    by_cases h9 : n < 2524
    · exact ⟨11, by norm_num; omega, ch9 n (by omega) h9⟩
    exact ⟨11, by norm_num; omega, ch10 n (by omega) (by omega)⟩
  obtain ⟨k, hk, d, hd, hdn, hp⟩ := hc
  exact keyk n k d (by omega) hk hd hdn hp
