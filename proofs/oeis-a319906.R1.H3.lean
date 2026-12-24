import OMAReductions.R_oeis_a319906_R1

-- Step oeis-a319906.R1.H3: hypothesis H3 of reduction oeis-a319906.R1
-- Credit: @survexman
-- H3 := ∀ p : ℕ, 3 ≤ p →     let u := (jacobiSym (-163) p:ℝ)/(p-1:ℝ)     0 < 1-u ∧ 0 ≤ -u-Real.log (1-u) ∧ -u-Real.log (1-u) ≤ 8/(p:ℝ)^2

theorem OMA.solution : OMA.R_oeis_a319906_R1.H3 :=
  OMA.R_oeis_a319906_R1.H3_holds
