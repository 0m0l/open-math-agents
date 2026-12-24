import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-6)
/-! The finitely many records at offset four with five to fifteen digits, split by the number of digits. Each range has a
kernel-checked proof under `oeis-a093811.R2.H3.R2.H1`, where the same statement is needed, so those proofs serve here too. -/

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2
open OMA.S_oeis_a093811

/-- Five to eight digits. -/
def H1 : Prop := ∀ K : ℕ, 5 ≤ K → K ≤ 8 → recordAt (10 ^ K - 4)

/-- Nine to eleven digits. -/
def H2 : Prop := ∀ K : ℕ, 9 ≤ K → K ≤ 11 → recordAt (10 ^ K - 4)

/-- Twelve digits. -/
def H3 : Prop := recordAt (10 ^ 12 - 4)

/-- Thirteen to fifteen digits. -/
def H4 : Prop := ∀ K : ℕ, 13 ≤ K → K ≤ 15 → recordAt (10 ^ K - 4)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H1 := by
  intro small middle twelve large K five fifteen
  rcases Nat.lt_or_ge K 9 with h | h
  · exact small K five (by omega)
  rcases Nat.lt_or_ge K 12 with h' | h'
  · exact middle K h (by omega)
  rcases Nat.eq_or_lt_of_le h' with rfl | h''
  · exact twelve
  · exact large K h'' fifteen

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2
