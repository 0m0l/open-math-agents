import OMAReductions.R_mo_311325_R1

namespace OMA.R_mo_311325_R1_H2_R1

/-- Residue class `n % 3 = 0` of `mo-311325.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → Even n → 6 ≤ n →
    ¬ ∃ w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ u : ℂ, ∃ i j : Fin n, i < j ∧ ∃ a b : Fin 3,
        ∀ r : ℝ, 0 ≤ r → w i j a b ≠ u * (r : ℂ)) ∧
      OMA.S_mo_311325.IsMonochromatic w

/-- Residue class `n % 3 = 1` of `mo-311325.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → Even n → 6 ≤ n →
    ¬ ∃ w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ u : ℂ, ∃ i j : Fin n, i < j ∧ ∃ a b : Fin 3,
        ∀ r : ℝ, 0 ≤ r → w i j a b ≠ u * (r : ℂ)) ∧
      OMA.S_mo_311325.IsMonochromatic w

/-- Residue class `n % 3 = 2` of `mo-311325.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → Even n → 6 ≤ n →
    ¬ ∃ w : Fin n → Fin n → Fin 3 → Fin 3 → ℂ,
      (∀ u : ℂ, ∃ i j : Fin n, i < j ∧ ∃ a b : Fin 3,
        ∀ r : ℝ, 0 ≤ r → w i j a b ≠ u * (r : ℂ)) ∧
      OMA.S_mo_311325.IsMonochromatic w

theorem main : H1 → H2 → H3 → OMA.R_mo_311325_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mo_311325_R1_H2_R1
