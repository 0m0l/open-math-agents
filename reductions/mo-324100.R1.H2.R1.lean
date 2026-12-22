import OMAReductions.R_mo_324100_R1

namespace OMA.R_mo_324100_R1_H2_R1

/-- Initial block lengths `1 ≤ k ≤ 3`: certified by `(n, h) = (1, 1), (4, 2), (36, 3)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∃ n h : ℕ, 1 ≤ n ∧ k ≤ h ∧
    h.factorial ^ 2 * (((n + h).choose h).primeFactorsList.map
      (fun p => min (p ^ 2) (n + 1))).prod < (n + 1) ^ (h + h / k)

/-- Remaining block lengths `4 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ n h : ℕ, 1 ≤ n ∧ k ≤ h ∧
    h.factorial ^ 2 * (((n + h).choose h).primeFactorsList.map
      (fun p => min (p ^ 2) (n + 1))).prod < (n + 1) ^ (h + h / k)

theorem main : H1 → H2 → OMA.R_mo_324100_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 3
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_mo_324100_R1_H2_R1
