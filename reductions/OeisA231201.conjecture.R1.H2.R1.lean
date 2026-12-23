import OMAReductions.R_OeisA231201_conjecture_R1

-- Reduction OeisA231201.conjecture.R1.H2.R1 of step OeisA231201.conjecture.R1.H2
-- Credit: @Alewawa

/-! The two parity cases, with candidates divisible by 3 removed. -/

namespace OMA.R_OeisA231201_conjecture_R1_H2_R1

/-- Prime candidates for the even index `2 * m + 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 30 ≤ m →
    ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + 1 + (e : ℕ) ∧
      (2 * 4 ^ k + (6 * j + 3 + 2 * (e : ℕ))).Prime

/-- Prime candidates for the odd index `2 * m + 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 29 ≤ m →
    ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + (e : ℕ) ∧
      (4 ^ (k + 1) + (6 * j + 1 + 2 * (e : ℕ))).Prime

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1.H2 := by
  intro hEven hOdd n hn
  let m := n / 2 - 1
  by_cases hParity : n % 2 = 0
  · have hn' : n = 2 * m + 2 := by dsimp [m]; omega
    have hm : 30 ≤ m := by omega
    obtain ⟨k, j, e, hSum, hPrime⟩ := hEven m hm
    refine ⟨2 * k + 1, 6 * j + 3 + 2 * (e : ℕ), by omega, by omega, by omega, ?_⟩
    simpa [pow_succ', pow_mul] using hPrime
  · have hn' : n = 2 * m + 3 := by dsimp [m]; omega
    have hm : 29 ≤ m := by omega
    obtain ⟨k, j, e, hSum, hPrime⟩ := hOdd m hm
    refine ⟨2 * (k + 1), 6 * j + 1 + 2 * (e : ℕ), by omega, by omega, by omega, ?_⟩
    simpa [pow_mul] using hPrime

end OMA.R_OeisA231201_conjecture_R1_H2_R1
