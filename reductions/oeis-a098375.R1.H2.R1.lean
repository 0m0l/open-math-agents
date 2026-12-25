import OMAReductions.R_oeis_a098375_R1

namespace OMA.R_oeis_a098375_R1_H2_R1

/-- Verifies Agoh's Bernoulli primality criterion on all odd squarefree `3 ≤ n ≤ 20`, ruling out the first odd squarefree composite `n = 15` via von Staudt-Clausen at `B_14`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 20 → Odd n → Squarefree n →
    (∃ z : ℤ, (n : ℚ) * ((n : ℚ) ^ (n - 1) - 1) * bernoulli (n - 1) - 1 = n * z) →
    n.Prime

/-- Remaining open odd squarefree tail `20 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 < n → Odd n → Squarefree n →
    (∃ z : ℤ, (n : ℚ) * ((n : ℚ) ^ (n - 1) - 1) * bernoulli (n - 1) - 1 = n * z) →
    n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a098375_R1.H2 := by
  intro h1 h2 n hn ho hsq hz
  by_cases hle : n ≤ 20
  · exact h1 n hn hle ho hsq hz
  · exact h2 n (by omega) ho hsq hz

end OMA.R_oeis_a098375_R1_H2_R1
