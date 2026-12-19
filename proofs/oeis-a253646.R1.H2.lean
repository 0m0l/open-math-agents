import OMAReductions.R_oeis_a253646_R1
import Mathlib

/-! The reduction file already proves this hypothesis as `bounded_subset_Iic_is_finite`. -/

theorem OMA.solution : OMA.R_oeis_a253646_R1.H2 :=
  OMA.R_oeis_a253646_R1.bounded_subset_Iic_is_finite
