import OMAReductions.R_mo_434111_R1

namespace OMA.R_mo_434111_R1_H1_R1

/-- Even case of `mo-434111.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ) ≤
      (1 + 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ))

/-- Odd case of `mo-434111.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ((((Finset.Icc 1 m).filter (fun j => Nat.Prime (OMA.S_mo_434111.s (2 * j)))).card : ℕ) : ℝ) ≤
      (1 + 1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) / Real.log (m : ℝ))

theorem main : H1 → H2 → OMA.R_mo_434111_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_434111_R1_H1_R1
