import OMAReductions.R_mo_324100_R1

namespace OMA.R_mo_324100_R1_H2_R1

/-- Even case of `mo-324100.R1.H2`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 1 ≤ k → ∃ n h : ℕ, 1 ≤ n ∧ k ≤ h ∧
    h.factorial ^ 2 * (((n + h).choose h).primeFactorsList.map
      (fun p => min (p ^ 2) (n + 1))).prod < (n + 1) ^ (h + h / k)

/-- Odd case of `mo-324100.R1.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 ≤ k → ∃ n h : ℕ, 1 ≤ n ∧ k ≤ h ∧
    h.factorial ^ 2 * (((n + h).choose h).primeFactorsList.map
      (fun p => min (p ^ 2) (n + 1))).prod < (n + 1) ^ (h + h / k)

theorem main : H1 → H2 → OMA.R_mo_324100_R1.H2 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_324100_R1_H2_R1
