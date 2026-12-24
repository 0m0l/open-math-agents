import OMAReductions.R_oeis_a001043_R1_H1_R1

open OMA.S_oeis_a001043
namespace OMA.R_oeis_a001043_R1_H1_R1_H2_R1

/-- Residue class `m % 3 = 0` of `oeis-a001043.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 3 = 0 → 2 < m → Even m → ∀ q : ℚ, 0 < q → HasPrimeBlockExpansion m q

/-- Residue class `m % 3 = 1` of `oeis-a001043.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 3 = 1 → 2 < m → Even m → ∀ q : ℚ, 0 < q → HasPrimeBlockExpansion m q

/-- Residue class `m % 3 = 2` of `oeis-a001043.R1.H1.R1.H2`. -/
def H3 : Prop :=
  ∀ m : ℕ, m % 3 = 2 → 2 < m → Even m → ∀ q : ℚ, 0 < q → HasPrimeBlockExpansion m q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a001043_R1_H1_R1.H2 := by
  intro h1 h2 h3 m
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 m hm
  · exact h2 m hm
  · exact h3 m hm

end OMA.R_oeis_a001043_R1_H1_R1_H2_R1
