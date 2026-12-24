import OMAReductions.R_oeis_a152522_R1
import Mathlib

-- Reduction oeis-a152522.R1.H1.R1 of step oeis-a152522.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a152522_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 5) ∧
      a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (6 * k - 1) →
    ∃ a b : ℕ, Nat.Prime (6 * a + 1) ∧ Nat.Prime (6 * b + 1) ∧
      a + b = k

def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ Nat.Prime (6 * k + 1) →
    ∃ a b : ℕ, Nat.Prime (6 * a + 5) ∧ Nat.Prime (6 * b + 5) ∧
      a + b + 1 = k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a152522_R1.H1 := by
  intro h1 h2 h3
  have represent (n : ℕ) (hn : 2 < n) (he : n % 2 = 0) :
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
    by_cases hn4 : n = 4
    · subst n
      exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    by_cases hn6 : n = 6
    · subst n
      exact ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
    by_cases hThree : Nat.Prime (n - 3)
    · exact ⟨3, n - 3, Nat.prime_three, hThree, by omega⟩
    have hDivSix := Nat.mod_add_div n 6
    have hDivTwo := Nat.mod_add_div n 2
    have hRem : n % 6 < 6 := Nat.mod_lt n (by decide)
    have hResidue : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by omega
    rcases hResidue with hZero | hTwo | hFour
    · have hk : 2 ≤ n / 6 := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := h1 (n / 6) hk
      exact ⟨6 * a + 1, 6 * b + 5, ha, hb, by omega⟩
    · have hk : 1 ≤ n / 6 := by omega
      have hSub : 6 * (n / 6) - 1 = n - 3 := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := h2 (n / 6) hk (hSub ▸ hThree)
      exact ⟨6 * a + 1, 6 * b + 1, ha, hb, by omega⟩
    · have hk : 1 ≤ n / 6 := by omega
      have hSub : 6 * (n / 6) + 1 = n - 3 := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := h3 (n / 6) hk (hSub ▸ hThree)
      exact ⟨6 * a + 5, 6 * b + 5, ha, hb, by omega⟩
  unfold OMA.R_oeis_a152522_R1.H1
  intro n
  repeat' intro
  try simp only [Nat.even_iff] at *
  try simp only [Nat.dvd_iff_mod_eq_zero] at *
  first
  | obtain ⟨p, q, hp, hq, hpq⟩ := represent n (by omega) (by omega)
    refine ⟨p, q, ?_⟩
    repeat' apply And.intro
    all_goals first | assumption | omega
  | obtain ⟨p, q, hp, hq, hpq⟩ := represent (2 * n) (by omega) (by omega)
    refine ⟨p, q, ?_⟩
    repeat' apply And.intro
    all_goals first | assumption | omega

end OMA.R_oeis_a152522_R1_H1_R1
