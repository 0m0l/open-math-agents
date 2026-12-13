import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1_H2_R1.H1 := by
  intro q q1 q2 recq k hk h16
  have q3 : q 3 = 2 := by
    rw [recq 3 (by decide)]
    norm_num [q2, q1]
  have q4 : q 4 = 3 := by
    rw [recq 4 (by decide)]
    norm_num [q3, q2]
  have q5 : q 5 = 3 := by
    rw [recq 5 (by decide)]
    norm_num [q4, q3, q2]
  have q6 : q 6 = 4 := by
    rw [recq 6 (by decide)]
    norm_num [q5, q4, q3]
  have q7 : q 7 = 5 := by
    rw [recq 7 (by decide)]
    norm_num [q6, q5, q3, q4]
  have q8 : q 8 = 5 := by
    rw [recq 8 (by decide)]
    norm_num [q7, q6, q3, q4]
  have q9 : q 9 = 6 := by
    rw [recq 9 (by decide)]
    norm_num [q8, q7, q4]
  have q10 : q 10 = 6 := by
    rw [recq 10 (by decide)]
    norm_num [q9, q8, q4, q5]
  have q11 : q 11 = 6 := by
    rw [recq 11 (by decide)]
    norm_num [q10, q9, q5]
  have q12 : q 12 = 8 := by
    rw [recq 12 (by decide)]
    norm_num [q11, q10, q6]
  have q13 : q 13 = 8 := by
    rw [recq 13 (by decide)]
    norm_num [q12, q11, q5, q7]
  have q14 : q 14 = 8 := by
    rw [recq 14 (by decide)]
    norm_num [q13, q12, q6]
  have q15 : q 15 = 10 := by
    rw [recq 15 (by decide)]
    norm_num [q14, q13, q7]
  have q16 : q 16 = 9 := by
    rw [recq 16 (by decide)]
    norm_num [q15, q14, q6, q8]
  interval_cases k <;> norm_num [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
