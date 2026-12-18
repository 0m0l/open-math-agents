import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_Erdos90SawinH2
open NumberField

theorem h2 : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ _ h1
  have hbot : (⊥ : Subalgebra ℚ (maximalRealSubfield K)) = ⊤ :=
    Subalgebra.bot_eq_top_of_finrank_eq_one h1
  let e : maximalRealSubfield K ≃ₐ[ℚ] ℚ :=
    Subalgebra.topEquiv.symm.trans ((Subalgebra.equivOfEq _ _ hbot.symm).trans
      (Algebra.botEquiv ℚ (maximalRealSubfield K)))
  have hd : discr (maximalRealSubfield K) = 1 := by
    rw [discr_eq_discr_of_algEquiv _ e, NumberField.discr_rat]
  have h2 : Module.finrank (maximalRealSubfield K) K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have hK : Module.finrank ℚ K = 2 := by
    rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K, h1, h2]
  have hgt := abs_discr_gt_two (K := K) (by rw [hK]; norm_num)
  refine ⟨?_, by rw [hd]; norm_num⟩
  rw [← Int.natCast_natAbs] at hgt
  omega

end OMA.P_Erdos90SawinH2

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := OMA.P_Erdos90SawinH2.h2
