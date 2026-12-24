import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-6)
/-! The records at offset four with thirteen, fourteen and fifteen digits, one number of digits per step: each needs a
proof file of its own, because the kernel checks for one number of digits already fill most of a file. -/

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2_H4_R1
open OMA.S_oeis_a093811

/-- Thirteen digits. -/
def H1 : Prop := recordAt (10 ^ 13 - 4)

/-- Fourteen digits. -/
def H2 : Prop := recordAt (10 ^ 14 - 4)

/-- Fifteen digits. -/
def H3 : Prop := recordAt (10 ^ 15 - 4)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2.H4 := by
  intro thirteen fourteen fifteen K low high
  rcases (by omega : K = 13 ∨ K = 14 ∨ K = 15) with rfl | rfl | rfl
  · exact thirteen
  · exact fourteen
  · exact fifteen

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2_H4_R1
