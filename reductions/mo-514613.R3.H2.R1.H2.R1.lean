import OMAReductions.R_mo_514613_R3_H2_R1

namespace OMA.R_mo_514613_R3_H2_R1_H2_R1

/-- Even case of `mo-514613.R3.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 101 ≤ n → n ≠ 101 → (OMA.S_mo_514613.A n).det ≠ 0

/-- Odd case of `mo-514613.R3.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 101 ≤ n → n ≠ 101 → (OMA.S_mo_514613.A n).det ≠ 0

theorem main : H1 → H2 → OMA.R_mo_514613_R3_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mo_514613_R3_H2_R1_H2_R1
