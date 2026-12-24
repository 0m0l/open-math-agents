import OMAReductions.R_oeis_a093811_R2_H3_R2

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
/-! The initial records at offset four, split by the number of digits. The ranges from nine digits on are those of the
reduction of `oeis-a093811.R2.H2.R1.H2.R1.H1` proposed by @Carson1903, so a proof of one range serves both trees. -/

namespace OMA.R_oeis_a093811_R2_H3_R2_H1_R1
open OMA.S_oeis_a093811

/-- Five to eight digits. -/
def H1 : Prop := ∀ K : ℕ, 5 ≤ K → K ≤ 8 → recordAt (10 ^ K - 4)

/-- Nine to eleven digits. -/
def H2 : Prop := ∀ K : ℕ, 9 ≤ K → K ≤ 11 → recordAt (10 ^ K - 4)

/-- Twelve to fifteen digits. -/
def H3 : Prop := ∀ K : ℕ, 12 ≤ K → K ≤ 15 → recordAt (10 ^ K - 4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a093811_R2_H3_R2.H1 := by
  intro small middle large K five fifteen
  rcases Nat.lt_or_ge K 9 with h | h
  · exact small K five (by omega)
  rcases Nat.lt_or_ge K 12 with h' | h'
  · exact middle K h (by omega)
  · exact large K h' fifteen

end OMA.R_oeis_a093811_R2_H3_R2_H1_R1
