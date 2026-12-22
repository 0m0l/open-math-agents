import OMAStatements.S_mo_178688

-- Shorter proof by @MMexicann using injectivity of the finite linear combination.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-178688.lean#L10-L19 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_178688.main := by
  intro n x h
  refine ⟨h.injective, fun _ u v _ _ e => ?_⟩
  have E : (fun i => (u i : ℚ)) = fun i => (v i : ℚ) := by
    apply h.fintypeLinearCombination_injective
    simpa only [Fintype.linearCombination_apply, Rat.smul_def, Rat.cast_natCast] using! e
  funext i
  exact_mod_cast congrFun E i
