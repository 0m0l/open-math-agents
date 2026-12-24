import OMAReductions.R_mo_450771_R2

namespace OMA.R_mo_450771_R2_H2_R1

/-- Even case of `mo-450771.R2.H2`. -/
def H1 : Prop :=
  ∀ a : ℕ, Even a → 16 ^ 1024 < a + 1 →
    a + 1 ≤ (∏ p ∈ (a * (a + 1)).primeFactors, p) ^ 2

/-- Odd case of `mo-450771.R2.H2`. -/
def H2 : Prop :=
  ∀ a : ℕ, Odd a → 16 ^ 1024 < a + 1 →
    a + 1 ≤ (∏ p ∈ (a * (a + 1)).primeFactors, p) ^ 2

theorem main : H1 → H2 → OMA.R_mo_450771_R2.H2 := by
  intro h1 h2 a
  rcases Nat.even_or_odd a with he | ho
  · exact h1 a he
  · exact h2 a ho

end OMA.R_mo_450771_R2_H2_R1
