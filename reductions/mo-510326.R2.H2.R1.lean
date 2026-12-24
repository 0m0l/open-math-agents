import OMAReductions.R_mo_510326_R2

namespace OMA.R_mo_510326_R2_H2_R1

/-- Exactly three prime factors with multiplicity (`Ω(n - 1) = 3`). -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n → (n - 1).primeFactorsList.length = 3 →
    ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
      (m.primeFactorsList.length : ℝ) < Real.log (Real.log m)

/-- Four or more prime factors with multiplicity (`4 ≤ Ω(n - 1)`). -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → Odd n → 4 ≤ (n - 1).primeFactorsList.length →
    ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
      (m.primeFactorsList.length : ℝ) < Real.log (Real.log m)

theorem main : H1 → H2 → OMA.R_mo_510326_R2.H2 := by
  intro h1 h2
  obtain ⟨N1, h1'⟩ := h1
  obtain ⟨N2, h2'⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn hnodd hgt
  by_cases h3 : (n - 1).primeFactorsList.length = 3
  · exact h1' n (lt_of_le_of_lt (le_max_left N1 N2) hn) hnodd h3
  · exact h2' n (lt_of_le_of_lt (le_max_right N1 N2) hn) hnodd (by omega)

end OMA.R_mo_510326_R2_H2_R1
