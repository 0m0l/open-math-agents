import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
/-! The records at offset four for twelve to fifteen digits, one number of digits per step. Certificate checks for these
records grow about twofold with each extra digit, so each number of digits needs a proof file of its own. -/

namespace OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1
open OMA.S_oeis_a093811

/-- Twelve digits. -/
def H1 : Prop := recordAt (10 ^ 12 - 4)

/-- Thirteen digits. -/
def H2 : Prop := recordAt (10 ^ 13 - 4)

/-- Fourteen digits. -/
def H3 : Prop := recordAt (10 ^ 14 - 4)

/-- Fifteen digits. -/
def H4 : Prop := recordAt (10 ^ 15 - 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H3_R2_H1_R1.H3 := by
  intro twelve thirteen fourteen fifteen K low high
  rcases (by omega : K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15) with rfl | rfl | rfl | rfl
  · exact twelve
  · exact thirteen
  · exact fourteen
  · exact fifteen

end OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1
