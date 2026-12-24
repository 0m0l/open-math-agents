import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R3

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R3.H3 := by
  intro F
  refine Finset.sup_le fun m h => ?_
  have := mem_support_iff.1 h
  rw [coeff_pderiv] at this
  exact (by simp : m.degree ≤ (m + Finsupp.single 0 1).degree).trans (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul this)))
