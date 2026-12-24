import OMAStatements.S_mo_86356
import Mathlib

open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_86356.main := by
  intro p W hW
  have hA : (W⁻¹).PosDef := hW.inv
  have hH := hA.isHermitian
  change ‖W⁻¹‖ ≤ W⁻¹.trace
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem
    (hH.eigenvectorUnitary).2), CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    hH.trace_eq_sum_eigenvalues]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hA.posSemidef.eigenvalues_nonneg i
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hnn i)).2 fun i => ?_
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs,
    abs_of_nonneg (hnn i)]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
