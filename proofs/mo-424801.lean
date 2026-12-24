import OMAStatements.S_mo_424801
open Finset Ring Polynomial
-- Frame F z = sum over k of Ring.choose z k • (T-1)^k; Pascal rule Ring.choose_succ_succ gives F (z+1) = T * F z.
theorem OMA.solution : type_of% @OMA.S_mo_424801.main := by
  intro n T ⟨m, hm⟩
  refine ⟨⟨fun z => ∑ k ∈ range (m+1), choose z k • (T-1)^k, fun i j => ?_, fun z _ => ⟨?_, ?_⟩⟩,
    fun ⟨A,h⟩ => let ⟨u,e⟩ := h .I (by simp); u.mul_eq_right.1 e.symm, fun e => ⟨1, fun _ _ => by simp [e]⟩⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choose_eq_smul, ← aeval_eq_smeval]
    exact Differentiable.fun_sum fun k _ => ((Polynomial.differentiable_aeval _).const_mul _).mul_const _
  · simp only [sum_range_succ', pow_succ', ← mul_smul_comm, ← mul_sum]
    simp
    exact (Commute.isNilpotent_mul_right (.sum_right _ _ _ fun k _ => ((Commute.refl _).pow_right k).smul_right _) ⟨m, hm⟩).isUnit_add_one
  · nth_rw 2 [← sub_add_cancel T 1]
    rw [add_one_mul, ← sub_eq_iff_eq_add, ← sum_sub_distrib, sum_range_succ', mul_sum, sum_range_succ]
    simp [choose_succ_succ, add_smul, hm, ← pow_succ']
