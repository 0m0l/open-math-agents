import OMAReductions.R_mo_83435_R1

namespace OMA.R_mo_83435_R1_H2_R1

/-- Even case of `mo-83435.R1.H2`. -/
def H1 : Prop :=
  ∀ q : ℕ, Even q → 2 ≤ q → LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)

/-- Odd case of `mo-83435.R1.H2`. -/
def H2 : Prop :=
  ∀ q : ℕ, Odd q → 2 ≤ q → LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)

theorem main : H1 → H2 → OMA.R_mo_83435_R1.H2 := by
  intro h1 h2 q
  rcases Nat.even_or_odd q with he | ho
  · exact h1 q he
  · exact h2 q ho

end OMA.R_mo_83435_R1_H2_R1
