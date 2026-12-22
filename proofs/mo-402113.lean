import OMAStatements.S_mo_402113
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_402113.main := by
  intro E _ _ f p c1 c2 N1 N2 G1 G2 a1 a2 hf hc1 hc2 hdc1 hdc2 hdN1 hdN2 hG1 hG2
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hdf1 := hdf
  rw [← hc1] at hdf1
  have hdf2 := hdf
  rw [← hc2] at hdf2
  have K1 := (hdf1.comp_hasDerivWithinAt (x := (0:ℝ)) hdc1).clm_apply hdN1
  have K2 := (hdf2.comp_hasDerivWithinAt (x := (0:ℝ)) hdc2).clm_apply hdN2
  have L1 : HasDerivWithinAt G1 _ (Iic 0) 0 := K1.congr_of_mem (fun t ht => hG1 t ht) (Set.mem_Iic.2 le_rfl)
  have L2 : HasDerivWithinAt G2 _ (Iic 0) 0 := K2.congr_of_mem (fun t ht => hG2 t ht) (Set.mem_Iic.2 le_rfl)
  rw [L1.derivWithin (uniqueDiffWithinAt_Iic 0), L2.derivWithin (uniqueDiffWithinAt_Iic 0)]
  simp only [Function.comp_apply, hc1, hc2]
  rw [hsymm (N2 0) (N1 0)]
  abel
