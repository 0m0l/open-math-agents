import OMAReductions.R_oeis_a002110_R1_H1_R1

open OMA.S_oeis_a002110
namespace OMA.R_oeis_a002110_R1_H1_R1_H1_R1

/-- Residue class `n % 3 = 0` of `oeis-a002110.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 6 ≤ n → Even n → ∃ p q : ℕ, GoodPair n p q

/-- Residue class `n % 3 = 1` of `oeis-a002110.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 6 ≤ n → Even n → ∃ p q : ℕ, GoodPair n p q

/-- Residue class `n % 3 = 2` of `oeis-a002110.R1.H1.R1.H1`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 6 ≤ n → Even n → ∃ p q : ℕ, GoodPair n p q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002110_R1_H1_R1.H1 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_oeis_a002110_R1_H1_R1_H1_R1
