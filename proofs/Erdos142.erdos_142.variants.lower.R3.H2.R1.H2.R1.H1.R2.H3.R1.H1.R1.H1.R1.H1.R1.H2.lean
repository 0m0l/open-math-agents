import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Real Filter MvPolynomial Set
open scoped BigOperators NNReal Topology Classical

/-- Dilation monotonicity: the same witnesses work, because the only place the dilation factor
enters is the averaged quantity `(f - b) * T` with `T` a sum of nonnegative terms, and lowering
`b` can only raise it. -/
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k hk s n Q P H H' hH' hle hP p hp a ha N hNprime hNinj hNbal hNexp f B S hf hS hmean
  have ha0 : 0 ≤ a := le_trans (Real.exp_pos _).le ha
  have hba : H' * a ≤ H * a := mul_le_mul_of_nonneg_right hle ha0
  obtain ⟨q, d, M, u, w, Pp, φ, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hP p hp a ha N hNprime hNinj hNbal hNexp f hf hS hmean
  refine ⟨q, d, M, u, w, Pp, φ, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, le_trans h12 ?_⟩
  apply Finset.expect_le_expect
  intro t _
  apply mul_le_mul_of_nonneg_right
  · linarith
  · exact tsum_nonneg fun z => (h8 _).1
