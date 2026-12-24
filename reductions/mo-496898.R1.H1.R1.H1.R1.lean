import OMAReductions.R_mo_496898_R1_H1_R1

namespace OMA.R_mo_496898_R1_H1_R1_H1_R1

/-- Even case of `mo-496898.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → ∀ v : Fin (k + 1) → ℕ,
  (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ i : Fin (k + 1), (v i + c.val) % p ≠ 0) →
    ∀ B : ℕ, ∃ s : ℕ, B < s ∧ ∀ i : Fin (k + 1), Nat.Prime (v i + s)

/-- Odd case of `mo-496898.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∀ v : Fin (k + 1) → ℕ,
  (∀ p : ℕ, p.Prime → ∃ c : Fin p, ∀ i : Fin (k + 1), (v i + c.val) % p ≠ 0) →
    ∀ B : ℕ, ∃ s : ℕ, B < s ∧ ∀ i : Fin (k + 1), Nat.Prime (v i + s)

theorem main : H1 → H2 → OMA.R_mo_496898_R1_H1_R1.H1 := by
  intro h1 h2 k
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he
  · exact h2 k ho

end OMA.R_mo_496898_R1_H1_R1_H1_R1
