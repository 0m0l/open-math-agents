import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1
-- Credit: @pankajarm

open NumberField Module

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ _ hd
  let F := maximalRealSubfield K
  have deg : finrank ℚ K = 2 := by
    rw [← finrank_mul_finrank ℚ F K, hd, Algebra.IsQuadraticExtension.finrank_eq_two F K, one_mul]
  have hgt : 2 < |discr K| := abs_discr_gt_two (K := K) (by omega : 1 < finrank ℚ K)
  rw [← Int.natCast_natAbs] at hgt
  let equiv : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofBijective (Algebra.ofId ℚ F)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  have discF : discr F = 1 :=
    (discr_eq_discr_of_algEquiv ℚ equiv).symm.trans Rat.numberField_discr
  refine ⟨by omega, ?_⟩
  change |(discr F : ℝ)| = 1
  rw [discF]
  norm_num
