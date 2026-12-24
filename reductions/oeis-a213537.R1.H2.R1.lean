import OMAReductions.R_oeis_a213537_R1

namespace OMA.R_oeis_a213537_R1_H2_R1

open OMA.S_oeis_a213537

/-- Primality of the integers four above record differences up to the last record in the checked prefix. -/
def H1 : Prop := ∀ v : ℕ, v ≤ 96457 → IsRecordDiff v → (v + 4).Prime

/-- Primality of the integers four above record differences for records beyond the checked prefix. -/
def H2 : Prop := ∀ v : ℕ, 96457 < v → IsRecordDiff v → (v + 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a213537_R1.H2 := by
  intro finite tail v hv
  rcases le_or_gt v 96457 with h | h
  · exact finite v h hv
  · exact tail v h hv

end OMA.R_oeis_a213537_R1_H2_R1
