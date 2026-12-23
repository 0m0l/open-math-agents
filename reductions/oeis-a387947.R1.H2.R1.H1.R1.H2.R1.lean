import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1

-- Reduction oeis-a387947.R1.H2.R1.H1.R1.H2.R1 of step oeis-a387947.R1.H2.R1.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1

/-- For `p = 6 * k + 1`, search for the smaller prime in the class `5 mod 6`
when the complement of `3` is composite. -/
def H1 : Prop :=
  ∀ k : ℕ, (6 * k + 1).Prime → 2000 < 6 * k + 1 → ¬ (12 * k + 1).Prime →
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

/-- For `p = 6 * k + 5`, search for the prime in the class `1 mod 6`
when `p + 2` is composite. -/
def H2 : Prop :=
  ∀ k : ℕ, (6 * k + 5).Prime → 2000 < 6 * k + 5 → ¬ (6 * k + 7).Prime →
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ p hp _ _ hpLarge
  have hNotTwo : p % 2 ≠ 0 := by
    intro h
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hNotThree : p % 3 ≠ 0 := by
    intro h
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, p = 6 * k + 1 ∨ p = 6 * k + 5 :=
    ⟨p / 6, by omega⟩
  · by_cases hThree : (12 * k + 1).Prime
    · exact ⟨12 * k + 1, 3, hThree, by decide, by omega, by omega⟩
    · obtain ⟨a, ha, hSmall, hLarge⟩ := h₁ k hp hpLarge hThree
      exact ⟨6 * (2 * k - 1 - a) + 5, 6 * a + 5, hLarge, hSmall,
        by omega, by omega⟩
  · by_cases hTwin : (6 * k + 7).Prime
    · exact ⟨6 * k + 7, 6 * k + 5, hTwin, hp, by omega, by omega⟩
    · obtain ⟨a, ha, hOne, hFive⟩ := h₂ k hp hpLarge hTwin
      let b := 2 * k + 1 - a
      have hSum : a + b = 2 * k + 1 := by
        dsimp [b]
        omega
      by_cases hOrder : 6 * a + 1 < 6 * b + 5
      · exact ⟨6 * b + 5, 6 * a + 1, hFive, hOne, hOrder, by omega⟩
      · exact ⟨6 * a + 1, 6 * b + 5, hOne, hFive, by omega, by omega⟩

end OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1
