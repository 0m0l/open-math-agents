import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3
import Mathlib

/-!
# The Fourier expansion on the positive imaginary axis

For @MBimrose's https://github.com/lefttosolve2/open-math-agents/pull/287337.
Adapted from FourierLogMoments.q_axis by @NotoriousPyro, PR #274093,
https://github.com/lefttosolve2/open-math-agents/blob/b331a4ec87780a7e79c8d7cf7e0ae5aa352e9132/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H1.lean
Git blob f36366552dac9a045e38d9ad7b5acf8d7f40bd4b.
-/

open UpperHalfPlane

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3.H2 := by
  intro N _ f c hc t ht
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hper : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let _ : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods zero_lt_one hper⟩
  let τ := ofComplex (Complex.I * ((c*t : ℝ) : ℂ))
  -- The constant term vanishes at the cusp, so the sum starts at one.
  have hs := (hasSum_nat_add_iff' 1).mpr
    (ModularForm.hasSum_qExpansion f zero_lt_one hper τ)
  rw [Finset.sum_range_one, CuspFormClass.qExpansion_coeff_zero f zero_lt_one hper,
    zero_mul, sub_zero] at hs
  refine hs.congr_fun ?_
  intro n
  simp [τ, Function.Periodic.qParam, ofComplex_apply_eq_ite, mul_pos hc ht,
    ← Complex.exp_nat_mul, Complex.ofReal_exp]
  grind [Complex.I_sq]
