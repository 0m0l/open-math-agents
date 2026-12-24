import OMAReductions.R_mo_300832_R1_H2_R1_H2_R1

namespace OMA.R_mo_300832_R1_H2_R1_H2_R1_H2_R1

/-- Residue class `n % 3 = 0` of `mo-300832.R1.H2.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 10150 < n → Even n →
  ∃ c d : ℕ, n = 3^c+5^d ∨ ∃ k m : ℕ, 0 < k ∧ n = 2^k*m+3^c+5^d ∧ (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))

/-- Residue class `n % 3 = 1` of `mo-300832.R1.H2.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 10150 < n → Even n →
  ∃ c d : ℕ, n = 3^c+5^d ∨ ∃ k m : ℕ, 0 < k ∧ n = 2^k*m+3^c+5^d ∧ (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))

/-- Residue class `n % 3 = 2` of `mo-300832.R1.H2.R1.H2.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 10150 < n → Even n →
  ∃ c d : ℕ, n = 3^c+5^d ∨ ∃ k m : ℕ, 0 < k ∧ n = 2^k*m+3^c+5^d ∧ (m % 4 = 1 ∧ ∀ p ∈ m.primeFactors, p ≤ m.sqrt → p % 4 = 3 → Even (padicValNat p m))

theorem main : H1 → H2 → H3 → OMA.R_mo_300832_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mo_300832_R1_H2_R1_H2_R1_H2_R1
