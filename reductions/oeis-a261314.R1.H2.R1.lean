import OMAReductions.R_oeis_a261314_R1

namespace OMA.R_oeis_a261314_R1_H2_R1

/-- Even positive indices never take the value `34`. -/
def H1 : Prop :=
  ∀ n > 0, Even n → OMA.S_oeis_a261314.a n ≠ 34

/-- Odd positive indices never take the value `34`. -/
def H2 : Prop :=
  ∀ n > 0, Odd n → OMA.S_oeis_a261314.a n ≠ 34

theorem main : H1 → H2 → OMA.R_oeis_a261314_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a261314_R1_H2_R1
