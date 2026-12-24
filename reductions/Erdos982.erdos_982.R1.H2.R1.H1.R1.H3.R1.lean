import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

-- Reduction Erdos982.erdos_982.R1.H2.R1.H1.R1.H3.R1 of step Erdos982.erdos_982.R1.H2.R1.H1.R1.H3
-- Credit: @sprajs

/-! Erdős #982, convex 12-gons, the three enclosing-circle cases with caps of sizes (1,4,4), (2,3,4), (2,4,3):
one hypothesis per case, so that each gets its own kernel-checked LRAT certificate (a proof file is capped at
512 KiB; the three trimmed certificates take about 100, 390 and 430 KiB). `caseCnf b c` is `gen 12 5` with the
unit clauses of the caps of the chords `(0, b)`, `(b, c)`, `(c, 0)`, as in the parent reduction. -/

open private OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf from OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

open Std.Sat

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1_H3_R1

/-- Caps of sizes (1,4,4): the chords (0,2), (2,7), (7,0). -/
def H1 : Prop := (OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf 2 7).Unsat

/-- Caps of sizes (2,3,4): the chords (0,3), (3,7), (7,0). -/
def H2 : Prop := (OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf 3 7).Unsat

/-- Caps of sizes (2,4,3): the chords (0,3), (3,8), (8,0). -/
def H3 : Prop := (OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.caseCnf 3 8).Unsat

theorem main : H1 → H2 → H3 → OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 bc hbc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbc
  rcases hbc with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1_H3_R1
