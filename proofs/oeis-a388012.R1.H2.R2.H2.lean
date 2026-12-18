import OMAReductions.R_oeis_a388012_R1_H2_R2
import Mathlib

-- Step oeis-a388012.R1.H2.R2.H2: u is 1 or a prime power p^k; for p=7 the ratio sigma(u^2)/u^2 is at least 57/49, too large, and for p at least 11 it is below 11/10, too small, so equality fails.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a388012_R1_H2_R2.H2 := by
  show ∀ (u a : ℕ), 2 ≤ a → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → (∀ p : ℕ, p.Prime → p ∣ u → 7 ≤ p) → ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) → ArithmeticFunction.sigma 1 (u ^ 2) * (3 ^ (2 * a + 1) - 1) ≠ 10 * 3 ^ (2 * a - 1) * u ^ 2
  intro u a ha hodd _ _ hbig hone heq
  have geo : ∀ p : ℕ, 11 ≤ p → ∀ m : ℕ, 10 * (∑ k ∈ Finset.range (m + 1), p ^ k) + 1 ≤ 11 * p ^ m := by
    intro p hp m
    induction m with
    | zero => simp
    | succ m ih =>
      have h11 : p ^ m * 11 ≤ p ^ m * p := Nat.mul_le_mul_left _ hp
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd 0) hodd
  have e3 : 3 ^ (2 * a + 1) = 3 ^ (2 * a - 1) * 9 := by
    have h : 2 * a + 1 = (2 * a - 1) + 2 := by omega
    rw [h]
    ring
  rw [e3] at heq
  have hX : 3 ≤ 3 ^ (2 * a - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (2 * a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = 3 ^ (2 * a - 1) := ⟨_, rfl⟩
  rw [← hXdef] at heq hX
  by_cases h1 : u = 1
  · subst h1
    simp [ArithmeticFunction.sigma_one] at heq
    omega
  · obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd h1
    have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ u → d = p := by
      intro d hd hdu
      by_contra hne
      exact hone ⟨d, p, hd, hp, hdu, hpu, hne⟩
    obtain ⟨k, hk⟩ : ∃ k, u = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hu0 huniq⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact h1 (by simpa using hk)
    rw [hk, ← pow_mul, ArithmeticFunction.sigma_one_apply_prime_pow hp] at heq
    by_cases hp7 : p = 7
    · subst hp7
      obtain ⟨j, hj⟩ : ∃ j, k * 2 = j + 2 := ⟨k * 2 - 2, by omega⟩
      rw [hj] at heq
      have hS : ∑ x ∈ Finset.range (j + 2 + 1), (7 : ℕ) ^ x = ∑ x ∈ Finset.range j, (7 : ℕ) ^ x + 7 ^ j + 7 ^ j * 7 + 7 ^ j * 49 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have e7 : (7 : ℕ) ^ (j + 2) = 7 ^ j * 49 := by ring
      rw [hS, e7] at heq
      have hpj : 0 < (7 : ℕ) ^ j := pow_pos (by norm_num) j
      obtain ⟨Y, hY⟩ : ∃ Y, X * 9 = Y + 1 := ⟨X * 9 - 1, by omega⟩
      rw [hY, Nat.add_sub_cancel] at heq
      have hPY : 7 ^ j * (X * 9) = 7 ^ j * (Y + 1) := by rw [hY]
      have hY26 : 26 ≤ Y := by omega
      have hPY26 : 7 ^ j * 26 ≤ 7 ^ j * Y := Nat.mul_le_mul_left _ hY26
      have hSY : 0 ≤ (∑ x ∈ Finset.range j, (7 : ℕ) ^ x) * Y := Nat.zero_le _
      nlinarith [heq, hPY, hPY26, hSY, hpj]
    · have h7 := hbig p hp hpu
      have h11 : 11 ≤ p := by
        by_contra hlt
        have h4 : p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases h4 with h | h | h | h
        · exact hp7 h
        · subst h; exact absurd hp (by norm_num)
        · subst h; exact absurd hp (by norm_num)
        · subst h; exact absurd hp (by norm_num)
      have hg := geo p h11 (k * 2)
      have h1' : (∑ i ∈ Finset.range (k * 2 + 1), p ^ i) * (X * 9 - 1) ≤ (∑ i ∈ Finset.range (k * 2 + 1), p ^ i) * (X * 9) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      rw [heq] at h1'
      have h2 : (10 * (∑ i ∈ Finset.range (k * 2 + 1), p ^ i) + 1) * X ≤ 11 * p ^ (k * 2) * X := Nat.mul_le_mul_right _ hg
      have h3 : 0 ≤ X * p ^ (k * 2) := Nat.zero_le _
      nlinarith [h1', h2, h3, hX]
