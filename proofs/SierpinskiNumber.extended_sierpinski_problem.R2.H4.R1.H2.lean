import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1

-- Step SierpinskiNumber.extended_sierpinski_problem.R2.H4.R1.H2: hypothesis H2 of reduction SierpinskiNumber.extended_sierpinski_problem.R2.H4.R1

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1.H2 := by
  intro c hc
  exact OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2.candidate_search_iff c hc
