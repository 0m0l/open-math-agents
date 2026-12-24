import OMAReductions.R_mse_3336724_R1

namespace OMA.R_mse_3336724_R1_H2_R1

/-- Even-base case: Carmichael number of the form `k ^ 4 + 1` with `Even k`. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧ Even k ∧ ¬ (k ^ 4 + 1).Prime ∧ Squarefree (k ^ 4 + 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ k ^ 4 + 1 → p - 1 ∣ k ^ 4

/-- Odd-base case: Carmichael number of the form `k ^ 4 + 1` with `Odd k`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ Odd k ∧ ¬ (k ^ 4 + 1).Prime ∧ Squarefree (k ^ 4 + 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ k ^ 4 + 1 → p - 1 ∣ k ^ 4

theorem main : H1 → H2 → OMA.R_mse_3336724_R1.H2 := by
  intro h1 _
  rcases h1 with ⟨k, hkpos, _, hnotp, hsq, hkor⟩
  exact ⟨k, hkpos, hnotp, hsq, hkor⟩

end OMA.R_mse_3336724_R1_H2_R1
