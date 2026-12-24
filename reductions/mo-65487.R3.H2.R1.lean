import OMAReductions.R_mo_65487_R3

namespace OMA.R_mo_65487_R3_H2_R1

/-- Residue class `z % 3 = 0` of `mo-65487.R3.H2`. -/
def H1 : Prop :=
  ∀ z : ℕ, z % 3 = 0 → 0 < z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →
    (¬ ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k) → Even z

/-- Residue class `z % 3 = 1` of `mo-65487.R3.H2`. -/
def H2 : Prop :=
  ∀ z : ℕ, z % 3 = 1 → 0 < z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →
    (¬ ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k) → Even z

/-- Residue class `z % 3 = 2` of `mo-65487.R3.H2`. -/
def H3 : Prop :=
  ∀ z : ℕ, z % 3 = 2 → 0 < z → ArithmeticFunction.sigma 1 (2 * z - 1) = 3 * z →
    (¬ ∃ p k : ℕ, p.Prime ∧ 2 * z - 1 = p ^ k) → Even z

theorem main : H1 → H2 → H3 → OMA.R_mo_65487_R3.H2 := by
  intro h1 h2 h3 z
  have hmod : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 z hm
  · exact h2 z hm
  · exact h3 z hm

end OMA.R_mo_65487_R3_H2_R1
