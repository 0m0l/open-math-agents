import OMAStatements.S_mo_76969

-- Counterexample: C = E = C(unitInterval, ℂ) and A = the kernel of evaluation at 0, a closed proper
-- submodule; if y is orthogonal to t ↦ t then y vanishes off 0, hence everywhere by density.
open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76969.main) := fun h => by
  refine absurd ((ContinuousMap.evalCLM (M := ℂ) ℂ (0 : unitInterval)).isClosed_ker.closure_subset
    (h C(unitInterval, ℂ) _ _ (by simp +contextual) (fun y hy => ?_) 1)) (by simp)
  have := hy ⟨fun t => (t : ℂ), by fun_prop⟩ (by simp)
  exact DFunLike.coe_injective (y.2.ext_on (dense_compl_singleton 0) continuous_const
    fun t (ht : t ≠ 0) => by simpa [ht, WithCStarModule.inner_def] using DFunLike.congr_fun this t)
