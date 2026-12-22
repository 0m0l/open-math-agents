import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Step H1 of reductions/opg-strange-series.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean (reduction PR #302145 by @thread3d).

/-! Proof of `H1` (own argument, proverW46): the hypotheses `n % 32 = 15` and `n = 2` are
contradictory, since `2 % 32 = 2`. -/

theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n _ h15 _ h2
  subst h2
  exact absurd h15 (by decide)
