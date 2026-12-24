import OMAReductions.R_mo_74932_R2_H2_R1

namespace OMA.R_mo_74932_R2_H2_R1_H1_R1

/-- Even case of `mo-74932.R2.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 209 ≤ k → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = 1 ∧
      ¬ ∃ (u : ℤ) (v : Fin 3 → ℤ) (x y : Fin 4 → ℤ),
        (m : ℤ) = u^4 + 625*(∑ i, v i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

/-- Odd case of `mo-74932.R2.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 209 ≤ k → ∀ E : Finset ℕ,
    (∀ m ∈ E, 0 < m ∧ m < 2^(k+1) ∧ m % 5 = 1 ∧
      ¬ ∃ (u : ℤ) (v : Fin 3 → ℤ) (x y : Fin 4 → ℤ),
        (m : ℤ) = u^4 + 625*(∑ i, v i ^ 4) + 5*(∑ i, x i ^ 4) + 25*(∑ i, y i ^ 4)) →
    E.card < 2^(175*k/256-18)

theorem main : H1 → H2 → OMA.R_mo_74932_R2_H2_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_74932_R2_H2_R1_H1_R1
