import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1

/-
Excluding the exact support through 257

Credit: @para1lel. This continues @astandrik's `H4FourCases` state 23 using
@AmitPinchasi's `SharpCheck` and `FastSharp` in the ancestor reductions.

The five primes 257, 73, 71, 61, 47 have not yet divided any successor r + 1.
The prefix has already used six powers of 3. The continuation therefore has
no ternary budget left below the cutoff. The empty frontier check below
excludes every way of extending these five chains and adding new leaves.
-/

open private H4FourCases.state23 H4FourCases.step H4FourCases.MatchesPrefix
  H4FourCases.publishedCount H4FourCases.leafTable from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem continuation257 :
    H4FourCases.publishedCount H4FourCases.leafTable [] H4FourCases.state23 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance support
  refine H4FourCases.step (Q := fun _ => False) H4FourCases.state23 [] continuation257
    (by simp) p hp high residue far T allowed balance ?_
  change H4FourCases.MatchesPrefix (T.filter (· ≤ 257)) H4FourCases.state23
  rw [support]
  unfold H4FourCases.MatchesPrefix
  decide +kernel
