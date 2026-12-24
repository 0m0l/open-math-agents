import OMAReductions.R_oeis_a096343_R2

/-!
For Jason Earls' A096343, formalized by @gblacher2 and split by @thread3d.
The decimal digit products of 1^1 and 2^2 are 1 and 4. Their binary
expansions each have a single one.
-/

theorem OMA.solution : OMA.R_oeis_a096343_R2.H1 := by
  unfold OMA.R_oeis_a096343_R2.H1 OMA.S_oeis_a096343.a
  decide +kernel
