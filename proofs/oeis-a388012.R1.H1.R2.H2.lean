import OMAReductions.R_oeis_a388012_R1_H1_R2
import Mathlib

-- Step oeis-a388012.R1.H1.R2.H2: u is 1 or a prime power p^k with p at least 17, so 16*sigma(u^2) is at most 17*u^2 by a geometric sum induction, and 17/16 is below 180/169, so equality is impossible.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a388012_R1_H1_R2.H2 := by
  show ∀ (u b : ℕ), 1 ≤ b → Odd u → ¬ 3 ∣ u → ¬ 5 ∣ u → ¬ 13 ∣ u → (∀ p : ℕ, p.Prime → p ∣ u → 17 ≤ p) → ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q) → ArithmeticFunction.sigma 1 (u ^ 2) * (13 ^ (2 * b + 1) - 1) ≠ 180 * 13 ^ (2 * b - 1) * u ^ 2
  intro u b hb hodd _ _ _ hbig hone heq
  have geo : ∀ p : ℕ, 17 ≤ p → ∀ m : ℕ, 16 * (∑ k ∈ Finset.range (m + 1), p ^ k) + 1 ≤ 17 * p ^ m := by
    intro p hp m
    induction m with
    | zero => simp
    | succ m ih =>
      have h17 : p ^ m * 17 ≤ p ^ m * p := Nat.mul_le_mul_left _ hp
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd 0) hodd
  have key : 16 * ArithmeticFunction.sigma 1 (u ^ 2) ≤ 17 * u ^ 2 := by
    by_cases h1 : u = 1
    · subst h1
      simp [ArithmeticFunction.sigma_one]
    · obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd h1
      have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ u → d = p := by
        intro d hd hdu
        by_contra hne
        exact hone ⟨d, p, hd, hp, hdu, hpu, hne⟩
      obtain ⟨k, hk⟩ : ∃ k, u = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hu0 huniq⟩
      have h17 := hbig p hp hpu
      rw [hk, ← pow_mul, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      have hg := geo p h17 (k * 2)
      omega
  have e3 : 13 ^ (2 * b + 1) = 13 ^ (2 * b - 1) * 169 := by
    have h : 2 * b + 1 = (2 * b - 1) + 2 := by omega
    rw [h]
    ring
  rw [e3] at heq
  have h1 : ArithmeticFunction.sigma 1 (u ^ 2) * (13 ^ (2 * b - 1) * 169 - 1) ≤ ArithmeticFunction.sigma 1 (u ^ 2) * (13 ^ (2 * b - 1) * 169) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [heq] at h1
  have h2 : 16 * ArithmeticFunction.sigma 1 (u ^ 2) * 13 ^ (2 * b - 1) ≤ 17 * u ^ 2 * 13 ^ (2 * b - 1) := Nat.mul_le_mul_right _ key
  have h3 : 0 < u ^ 2 * 13 ^ (2 * b - 1) := Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hu0) 2) (pow_pos (by norm_num) _)
  nlinarith [h1, h2, h3]
