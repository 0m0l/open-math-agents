import OMAReductions.R_oeis_a332664_R1_H4_R1

/-!
Split tail 614400 ≤ m at m = 615400.
-/

namespace OMA.R_oeis_a332664_R1_H4_R1_H2_R1

open OMA.S_oeis_a332664

def H1 : Prop :=
  ∀ m : ℕ, 614400 ≤ m → m ≤ 615400 → m ∉ NotRep 9

def H2 : Prop :=
  ∀ m : ℕ, 615400 < m → m ∉ NotRep 9

theorem main : H1 → H2 → OMA.R_oeis_a332664_R1_H4_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 615400
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a332664_R1_H4_R1_H2_R1
