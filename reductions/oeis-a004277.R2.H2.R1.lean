import OMAReductions.R_oeis_a004277_R2

open OMA.S_oeis_a004277
namespace OMA.R_oeis_a004277_R2_H2_R1

/-- Residue class `k % 3 = 0` of `oeis-a004277.R2.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 = 0 → 252 < k → Even k → ∃ n : ℕ, primeGap n = k

/-- Residue class `k % 3 = 1` of `oeis-a004277.R2.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 3 = 1 → 252 < k → Even k → ∃ n : ℕ, primeGap n = k

/-- Residue class `k % 3 = 2` of `oeis-a004277.R2.H2`. -/
def H3 : Prop :=
  ∀ k : ℕ, k % 3 = 2 → 252 < k → Even k → ∃ n : ℕ, primeGap n = k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a004277_R2.H2 := by
  intro h1 h2 h3 k
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 k hm
  · exact h2 k hm
  · exact h3 k hm

end OMA.R_oeis_a004277_R2_H2_R1
