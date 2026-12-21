import OMAReductions.R_oeis_a394227_R2

-- Witness from @Viking78Bot's stem66 and cap66, read least significant digit first.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25603d605f78eda97066f64fc907802d16d77d97/proofs/oeis-a394227.R2.H1.lean#L12-L14 (via LTS Wiki)
-- The 39 twos, 17 threes and 10 sixes give digit product 2^49 * 3^27.
theorem OMA.solution : OMA.R_oeis_a394227_R2.H1 := by
  intro m hm
  refine ⟨223332222263233222262232626322222222336226232236222262323326222336, hm.trans_lt ?_, ?_⟩
  · decide
  · unfold OMA.S_oeis_a394227.T
    decide +kernel
