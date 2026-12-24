import OMAReductions.R_oeis_a324309_R1_H1_R1

namespace OMA.R_oeis_a324309_R1_H1_R1_H2_R1

open OMA.S_oeis_a324309

/-- The powers of two in the bounded range have a repeated pair of digits. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 2048 → HasDouble (2 ^ n)

/-- The powers of two above the bounded range have a repeated pair of digits. -/
def H2 : Prop := ∀ n : ℕ, 2048 < n → HasDouble (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a324309_R1_H1_R1.H2 := by
  intro finite tail n hn
  by_cases le : n ≤ 2048
  · exact finite n hn le
  · exact tail n (by omega)

end OMA.R_oeis_a324309_R1_H1_R1_H2_R1
