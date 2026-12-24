import OMAReductions.R_mse_49627_R1

namespace OMA.R_mse_49627_R1_H2_R1

open OMA.S_mse_49627 (N)

/-- Primes `p ≡ 1 (mod 4)` with Fortunate gap at most `p ^ 2`. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ N (primorial p + 2) - primorial p ≤ p ^ 2}

/-- Primes `p ≡ 3 (mod 4)` with Fortunate gap at most `p ^ 2`. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ N (primorial p + 2) - primorial p ≤ p ^ 2}

theorem main : H1 → H2 → OMA.R_mse_49627_R1.H2 := by
  intro h1 _
  exact h1.mono (fun p hp => ⟨hp.1, hp.2.2⟩)

end OMA.R_mse_49627_R1_H2_R1
