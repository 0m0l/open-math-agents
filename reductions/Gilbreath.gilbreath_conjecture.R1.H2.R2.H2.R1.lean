import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R2

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R2.H2.R1 of step Gilbreath.gilbreath_conjecture.R1.H2.R2.H2
-- Credit: @jeremymccartycollective-ai

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1

/-- The `m = 1` case: on rows 2 and 3, a length-2 block confined to zero and
the scheduled height is constant. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → t < 1 ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + 1 * (t + 1) ≤ (1 + 1) * ((1 + 1) ^ 2 + 2) →
    (∀ j ≤ 1, Gilbreath.d (1 + 1 * t) (i + j) = 0 ∨
      Gilbreath.d (1 + 1 * t) (i + j) = 2 * (1 ^ 2 + 3 - t)) →
    ∀ j ≤ 1, Gilbreath.d (1 + 1 * t) (i + j) = Gilbreath.d (1 + 1 * t) i

/-- The remaining scales `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ t : ℕ, 0 < t → t < m ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1) ^ 2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m ^ 2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m hm t ht0 ht i hi hbound hvals j hj
  by_cases hm1 : m = 1
  · subst hm1
    exact h1 t ht0 ht i hi hbound hvals j hj
  · exact h2 m (by omega) t ht0 ht i hi hbound hvals j hj

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1
