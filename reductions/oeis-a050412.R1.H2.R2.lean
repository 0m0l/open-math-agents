import OMAReductions.R_oeis_a050412_R1

-- Reduction oeis-a050412.R1.H2.R2 of step oeis-a050412.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a050412_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, n < 509203 → Odd n → n % 3 = 1 → n ≠ 1 →
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1)

def H2 : Prop :=
  ∀ n : ℕ, n < 509203 → Odd n → n % 3 = 2 →
    ∃ j : ℕ, 1 ≤ j ∧ Nat.Prime (n * 4 ^ j - 1)

def H3 : Prop :=
  ∀ n : ℕ, n < 509203 → Odd n → n % 3 = 0 → n ≠ 3 →
    ∃ j r : ℕ, r < 4 ∧ 1 ≤ 4 * j + r ∧ (n * 2 ^ r) % 5 ≠ 1 ∧
      Nat.Prime (n * (16 ^ j * 2 ^ r) - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a050412_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a050412_R1.H2
  intro n hn hRiesel
  rcases hRiesel with ⟨hodd, hcomposite⟩
  by_cases hone : n = 1
  · subst n
    exact hcomposite 2 (by norm_num) (by norm_num)
  by_cases hthree : n = 3
  · subst n
    exact hcomposite 1 (by norm_num) (by norm_num)
  rcases (show n % 3 = 1 ∨ n % 3 = 2 ∨ n % 3 = 0 by omega) with hmod | hmod | hmod
  · obtain ⟨j, hp⟩ := h1 n hn hodd hmod hone
    have hpow : (2 : ℕ) ^ (2 * j + 1) = 4 ^ j * 2 := by
      rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    refine hcomposite (2 * j + 1) (by omega) ?_
    simpa only [hpow] using hp
  · obtain ⟨j, hj, hp⟩ := h2 n hn hodd hmod
    have hpow : (2 : ℕ) ^ (2 * j) = 4 ^ j := by
      rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    refine hcomposite (2 * j) (by omega) ?_
    simpa only [hpow] using hp
  · obtain ⟨j, r, _, hk, _, hp⟩ := h3 n hn hodd hmod hthree
    have hpow : (2 : ℕ) ^ (4 * j + r) = 16 ^ j * 2 ^ r := by
      rw [pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
    refine hcomposite (4 * j + r) hk ?_
    simpa only [hpow] using hp

end OMA.R_oeis_a050412_R1_H2_R2
