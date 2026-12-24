import OMAReductions.R_mse_4632595_R1

namespace OMA.R_mse_4632595_R1_H2_R1

/-- Even case of `mse-4632595.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 1500 ≤ k → ¬ 3 ∣ (2*k+1) →
    ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ Nat.Coprime (2*k+1) (i+1) ∧
      (i + 1) % 3 ≠ (2*k+1) % 3 ∧
      p.zeckendorf = (List.range k).reverse.map (fun j => i + 3 + 2*j) ++ [i]

/-- Odd case of `mse-4632595.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1500 ≤ k → ¬ 3 ∣ (2*k+1) →
    ∃ p i : ℕ, p.Prime ∧ 2 ≤ i ∧ Nat.Coprime (2*k+1) (i+1) ∧
      (i + 1) % 3 ≠ (2*k+1) % 3 ∧
      p.zeckendorf = (List.range k).reverse.map (fun j => i + 3 + 2*j) ++ [i]

theorem main : H1 → H2 → OMA.R_mse_4632595_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mse_4632595_R1_H2_R1
