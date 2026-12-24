import OMAStatements.S_mo_128153
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open OMA.S_mo_128153

theorem OMA.solution : type_of% @OMA.S_mo_128153.main := by
  intro n H hH z
  constructor
  · have decomp : hamVec H z = ∑ i : Fin n,
        (dP i H z • (Pi.single i (1 : ℝ), (0 : Fin n → ℝ)) +
         (-dQ i H z) • ((0 : Fin n → ℝ), Pi.single i (1 : ℝ))) := by
      ext j <;> simp [hamVec, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [decomp, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change dP i H z * dQ i H z + (-dQ i H z) * dP i H z = 0
    rw [neg_mul, mul_comm, add_neg_cancel]
  · have hd : DifferentiableAt ℝ (fderiv ℝ H) z :=
      (hH.fderiv_right (m := 1) le_rfl).differentiable (by simp) z
    have eval (v w : (Fin n → ℝ) × (Fin n → ℝ)) :
        fderiv ℝ (fun x => fderiv ℝ H x v) z w = fderiv ℝ (fderiv ℝ H) z w v := by
      rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv]
      simp
    apply Finset.sum_eq_zero
    intro i _
    simp only [hamVec, dQ, dP, fderiv_fun_neg, neg_apply, eval]
    rw [hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1, 0) (0, Pi.single i 1),
      add_neg_cancel]
