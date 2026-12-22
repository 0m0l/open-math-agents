import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R2.H1
-- Credit: @weed1231
-- Reuses weed1231's affine image/intersection count proof from PR 64328 on a distinct parent.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2.H1 := by
  intro S a d M hd
  refine (Finset.card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)) : ((Finset.Icc 1 M).filter _ |>.image fun j => a + d * j).card = _).symm.trans (congrArg _ ?_)
  ext
  simp
  aesop
