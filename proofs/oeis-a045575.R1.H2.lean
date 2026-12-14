import OMAReductions.R_oeis_a045575_R1

-- Step oeis-a045575.R1.H2: hypothesis H2 of reduction oeis-a045575.R1
-- Credit: @bobcy2015
-- H2 := ∀ d x y : ℕ, 11 < d → x = 10 → 1 < x → 1 < y →     y ^ x ≤ x ^ y →     10 ^ (d - 1) ≤ x ^ y - y ^ x →     x ^ y - y ^ x < 10 ^ d →     x ^ y - y ^ x ≤ 10 ^ d - d ^ 10

lemma pow10_step (y : ℕ) (hy : 12 ≤ y) : (y + 2) ^ 10 ≤ 100 * y ^ 10 := by
  have h : 3 * (y + 2) ≤ 4 * y := by omega
  have hp := Nat.pow_le_pow_left h 10
  rw [mul_pow, mul_pow] at hp
  have hcoef : (4 : ℕ) ^ 10 ≤ 100 * (3 : ℕ) ^ 10 := by norm_num
  have h' : (3 : ℕ) ^ 10 * (y + 2) ^ 10 ≤ (100 * (3 : ℕ) ^ 10) * y ^ 10 := by
    calc
      (3 : ℕ) ^ 10 * (y + 2) ^ 10 ≤ (4 : ℕ) ^ 10 * y ^ 10 := hp
      _ ≤ (100 * (3 : ℕ) ^ 10) * y ^ 10 := Nat.mul_le_mul_right _ hcoef
  have h'' : (3 : ℕ) ^ 10 * (y + 2) ^ 10 ≤ (3 : ℕ) ^ 10 * (100 * y ^ 10) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h'
  exact Nat.le_of_mul_le_mul_left h'' (by positivity)

lemma pow10_le (y : ℕ) (hy : 12 ≤ y) : y ^ 10 ≤ 10 ^ (y - 1) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy14 : y < 14
    · interval_cases y <;> norm_num
    · obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by omega⟩
      have hz : 12 ≤ z := by omega
      have hrec := ih z (by omega) hz
      calc
        (z + 2) ^ 10 ≤ 100 * z ^ 10 := pow10_step z hz
        _ ≤ 100 * 10 ^ (z - 1) := Nat.mul_le_mul_left 100 hrec
        _ = 10 ^ (z + 1) := by
          rw [show z + 1 = (z - 1) + 2 by omega, pow_add]
          norm_num
          ring

theorem OMA.solution : OMA.R_oeis_a045575_R1.H2 := by
  intro d x y hd hx hx1 hy hle hlo hhi
  subst x
  have hy12 : 12 ≤ y := by
    by_contra h
    have hylt : y < 12 := by omega
    have hd11 : 10 ^ 11 ≤ 10 ^ (d - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    interval_cases y <;> norm_num at hlo <;> omega
  have hbound := pow10_le y hy12
  have hpow : 10 ^ y = 10 * 10 ^ (y - 1) := by
    calc
      10 ^ y = 10 ^ ((y - 1) + 1) := by congr 1; omega
      _ = 10 ^ (y - 1) * 10 := pow_succ _ _
      _ = 10 * 10 ^ (y - 1) := Nat.mul_comm _ _
  have hval : 10 ^ (y - 1) ≤ 10 ^ y - y ^ 10 := by omega
  have hval_lt : 10 ^ y - y ^ 10 < 10 ^ y := by
    have : 0 < y ^ 10 := by positivity
    omega
  have hdy : y ≤ d := by
    by_contra h
    have hd_le : d ≤ y - 1 := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 10) hd_le
    omega
  have hdy' : d ≤ y := by
    by_contra h
    have hy_le : y ≤ d - 1 := by omega
    have hp := Nat.pow_le_pow_right (by norm_num : (0 : ℕ) < 10) hy_le
    omega
  have hdeq : d = y := by omega
  subst d
  exact le_rfl

