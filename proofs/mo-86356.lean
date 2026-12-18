import OMAStatements.S_mo_86356

open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_86356.main := by
  intro p W hW
  classical
  have hA : (W⁻¹).PosDef := hW.inv
  have hH := hA.isHermitian
  rw [← Matrix.cstar_norm_def]
  set U := hH.eigenvectorUnitary
  set D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have e : W⁻¹ = (U : Matrix (Fin p) (Fin p) ℝ) * D * star (U : Matrix (Fin p) (Fin p) ℝ) := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hnorm : ‖W⁻¹‖ = ‖D‖ := by
    rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem U.2),
      CStarRing.norm_coe_unitary_mul]
  rw [hnorm, Matrix.l2_opNorm_diagonal, hH.trace_eq_sum_eigenvalues]
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hA.posSemidef.eigenvalues_nonneg i
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => by simpa using hnn i)).mpr ?_
  intro i
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs,
    abs_of_nonneg (hnn i)]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
