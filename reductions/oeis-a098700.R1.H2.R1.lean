import OMAReductions.R_oeis_a098700_R1

namespace OMA.R_oeis_a098700_R1_H2_R1

open OMA.S_oeis_a098700

/-- Verifies arithmetic-derivative solvability `arithDeriv x = k` for all even integers `12 < k ≤ 30` via semiprimes `p * q` and prime squares `p^2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 12 < k → k ≤ 30 → Even k → ∃ x : ℕ, arithDeriv x = k

/-- Remaining open even tail `30 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 30 < k → Even k → ∃ x : ℕ, arithDeriv x = k

theorem main : H1 → H2 → OMA.R_oeis_a098700_R1.H2 := by
  intro h1 h2 k hk he
  by_cases hle : k ≤ 30
  · exact h1 k hk hle he
  · exact h2 k (by omega) he

end OMA.R_oeis_a098700_R1_H2_R1
