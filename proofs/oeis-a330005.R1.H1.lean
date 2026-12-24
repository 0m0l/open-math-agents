import OMAReductions.R_oeis_a330005_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a330005

theorem OMA.solution : OMA.R_oeis_a330005_R1.H1 := by
  intro n
  change ((terms (n + 1) ++ [next (terms (n + 1))]).getLast?.getD 0) = _
  simp
