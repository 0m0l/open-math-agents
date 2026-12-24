import OMAReductions.R_mo_302507_R1_H3_R1

namespace OMA.R_mo_302507_R1_H3_R1_H1_R1

/-- Even case of `mo-302507.R1.H3.R1.H1`. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 393216 ≤ m → Squarefree m → m%8 = 7 →
    (∃ p ∈ m.primeFactors, p%3 = 2) →
    (∃ q ∈ m.primeFactors, q ≠ 3 ∧ ∀ t : ℕ, ¬ q ∣ t^2+22) →
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680*y^3*z)

/-- Odd case of `mo-302507.R1.H3.R1.H1`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 393216 ≤ m → Squarefree m → m%8 = 7 →
    (∃ p ∈ m.primeFactors, p%3 = 2) →
    (∃ q ∈ m.primeFactors, q ≠ 3 ∧ ∀ t : ℕ, ¬ q ∣ t^2+22) →
    ∃ x y z w : ℕ, m = x^2 + y^2 + z^2 + w^2 ∧ IsSquare (x^4 + 1680*y^3*z)

theorem main : H1 → H2 → OMA.R_mo_302507_R1_H3_R1.H1 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_mo_302507_R1_H3_R1_H1_R1
