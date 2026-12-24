import OMAReductions.R_oeis_a352298_R1

/-!
Split tail 60 < n at n = 300.
-/

namespace OMA.R_oeis_a352298_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 300 → ∃ m : ℕ, OMA.S_oeis_a352298.oddPrimeWays m = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ m : ℕ, OMA.S_oeis_a352298.oddPrimeWays m = n

theorem main : H1 → H2 → OMA.R_oeis_a352298_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a352298_R1_H2_R1
