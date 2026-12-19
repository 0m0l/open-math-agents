import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R1
import Mathlib

/-!
The `q`-expansion principle at the cusp `∞` with period `1`: the constant coefficients of both
cusp forms vanish, so the two `q`-expansions agree in every coefficient, and each form is the sum
of its `q`-expansion. The argument is the lemma `equal_forms` of the sibling reduction
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H1.R2`, reproduced here.
-/

open UpperHalfPlane

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R1.H2 := by
  intro N M _ _ f g hc z
  have hN : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have hM : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 M).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have he (n : ℕ) : (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n := by
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero f one_pos hN,
        CuspFormClass.qExpansion_coeff_zero g one_pos hM]
    | succ n => exact hc _ (by omega)
  have h := ModularForm.hasSum_qExpansion f one_pos hN z
  simp_rw [he] at h
  exact h.unique (ModularForm.hasSum_qExpansion g one_pos hM z)
