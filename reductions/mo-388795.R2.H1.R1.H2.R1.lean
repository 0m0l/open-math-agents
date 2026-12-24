import OMAReductions.R_mo_388795_R2_H1_R1

namespace OMA.R_mo_388795_R2_H1_R1_H2_R1

/-- Even case of `mo-388795.R2.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ a : ℕ, Even a → a%1020=366 → a%19 ∈ ({1,18} : Finset ℕ) →
  a%23 ∈ ({10,11,22} : Finset ℕ) → ∃ j ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ), ¬ ((((a+j)^2-(a+j)+4)/2)).Prime

/-- Odd case of `mo-388795.R2.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ a : ℕ, Odd a → a%1020=366 → a%19 ∈ ({1,18} : Finset ℕ) →
  a%23 ∈ ({10,11,22} : Finset ℕ) → ∃ j ∈ ({0,1,4,9,13,16,21,24,25,28,33,36,40,45,49} : Finset ℕ), ¬ ((((a+j)^2-(a+j)+4)/2)).Prime

theorem main : H1 → H2 → OMA.R_mo_388795_R2_H1_R1.H2 := by
  intro h1 h2 a
  rcases Nat.even_or_odd a with he | ho
  · exact h1 a he
  · exact h2 a ho

end OMA.R_mo_388795_R2_H1_R1_H2_R1
