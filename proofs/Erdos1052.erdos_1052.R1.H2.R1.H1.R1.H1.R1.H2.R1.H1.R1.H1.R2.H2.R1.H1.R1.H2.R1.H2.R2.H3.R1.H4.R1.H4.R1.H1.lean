import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

/-
Excluding the exact support through 6091

Credit: @para1lel. This uses @astandrik's `H4FourCases` and @AmitPinchasi's
`SharpCheck` and `FastSharp` in the ancestor reductions.

The branch without 71 containing 127, 191, 487, 563, 1523 and 6091 reaches
state 1170. In particular 6091 + 1 consumes 1523, while 43 is still available.
The tops are 6091, 563, 487, 191, 73 and 43. All six powers of 3 permitted
below the cutoff have been spent. The empty frontier certificate checks every
remaining extension of this state.
-/

open private H4FourCases.state1170 H4FourCases.step H4FourCases.MatchesPrefix
  H4FourCases.publishedCount H4FourCases.leafTable from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem continuation6091 :
    H4FourCases.publishedCount H4FourCases.leafTable [] H4FourCases.state1170 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro p hp high residue far T allowed balance support
  refine H4FourCases.step (Q := fun _ => False) H4FourCases.state1170 [] continuation6091
    (by simp) p hp high residue far T allowed balance ?_
  change H4FourCases.MatchesPrefix (T.filter (· ≤ 6091)) H4FourCases.state1170
  rw [support]
  unfold H4FourCases.MatchesPrefix
  decide +kernel
