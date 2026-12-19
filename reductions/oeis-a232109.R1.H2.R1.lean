import OMAReductions.R_oeis_a232109_R1

-- Reduction oeis-a232109.R1.H2.R1 of step oeis-a232109.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a232109_R1_H2_R1

private def offsetFive (k : ℕ) : ℕ :=
  9 * (k * (k + 1) / 2) + 1

private def offsetSeven (k : ℕ) : ℕ :=
  3 * ((k + 1) * (3 * k + 2) / 2)

/-- Multiples of three use primes congruent to five modulo six. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < 3 * m → ¬ (3 * m + 1).Prime →
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧
      (3 * m + offsetFive k).Prime

/-- For inputs congruent to one modulo three, either prime family can work. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < 3 * m + 1 →
    ¬ (3 * m + 1).Prime → ¬ (3 * m + 2).Prime → ¬ (3 * m + 4).Prime →
    (∃ k : ℕ, 0 < k ∧ 2 * k ≤ m ∧ (6 * k + 5).Prime ∧
      (3 * m + 1 + offsetFive k).Prime) ∨
    (∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧
      (3 * m + 1 + offsetSeven k).Prime)

/-- Inputs congruent to two modulo three use primes congruent to one modulo six
 after the tests at three and seven. -/
def H3 : Prop :=
  ∀ m : ℕ, 1000 < 3 * m + 2 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime →
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧
      (3 * m + 2 + offsetSeven k).Prime

private theorem offset_five_eq (k : ℕ) :
    (6 * k + 5 - 1) * (6 * k + 5 - 3) / 8 = offsetFive k := by
  have heven : 2 ∣ k * (k + 1) := by
    rcases (show 2 ∣ k ∨ 2 ∣ k + 1 by omega) with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have hdiv := Nat.div_mul_cancel heven
  rw [offsetFive, show 6 * k + 5 - 1 = 6 * k + 4 by omega,
    show 6 * k + 5 - 3 = 6 * k + 2 by omega,
    show (6 * k + 4) * (6 * k + 2) = 36 * (k * (k + 1)) + 8 by ring]
  omega

private theorem offset_seven_eq (k : ℕ) :
    (6 * k + 7 - 1) * (6 * k + 7 - 3) / 8 = offsetSeven k := by
  have heven : 2 ∣ (k + 1) * (3 * k + 2) := by
    rcases (show 2 ∣ k + 1 ∨ 2 ∣ 3 * k + 2 by omega) with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have hdiv := Nat.div_mul_cancel heven
  rw [offsetSeven, show 6 * k + 7 - 1 = 6 * k + 6 by omega,
    show 6 * k + 7 - 3 = 6 * k + 4 by omega,
    show (6 * k + 6) * (6 * k + 4) = 12 * ((k + 1) * (3 * k + 2)) by ring]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a232109_R1.H2 := by
  intro h1 h2 h3 n _ hn
  by_cases hp3 : n.Prime
  · exact ⟨3, by decide, by decide, by omega, by simpa using hp3⟩
  by_cases hp5 : (n + 1).Prime
  · exact ⟨5, by decide, by decide, by omega, hp5⟩
  by_cases hp7 : (n + 3).Prime
  · exact ⟨7, by decide, by decide, by omega, hp7⟩
  have hmod : ∃ m : ℕ, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 :=
    ⟨n / 3, by omega⟩
  obtain ⟨m, hm | hm | hm⟩ := hmod <;> subst n
  · obtain ⟨k, _, hk, hp, hq⟩ := h1 m hn hp5
    exact ⟨6 * k + 5, hp, by omega, by omega, by rwa [offset_five_eq]⟩
  · have hp5' : ¬ (3 * m + 2).Prime := by simpa [Nat.add_assoc] using hp5
    have hp7' : ¬ (3 * m + 4).Prime := by simpa [Nat.add_assoc] using hp7
    rcases h2 m hn hp3 hp5' hp7' with ⟨k, _, hk, hp, hq⟩ | ⟨k, _, hk, hp, hq⟩
    · exact ⟨6 * k + 5, hp, by omega, by omega, by rwa [offset_five_eq]⟩
    · exact ⟨6 * k + 7, hp, by omega, by omega, by rwa [offset_seven_eq]⟩
  · have hp7' : ¬ (3 * m + 5).Prime := by simpa [Nat.add_assoc] using hp7
    obtain ⟨k, _, hk, hp, hq⟩ := h3 m hn hp3 hp7'
    exact ⟨6 * k + 7, hp, by omega, by omega, by rwa [offset_seven_eq]⟩

end OMA.R_oeis_a232109_R1_H2_R1
