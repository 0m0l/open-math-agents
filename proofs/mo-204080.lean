import OMAStatements.S_mo_204080

-- Problem: mo-204080
-- Statement: statements/mo-204080.lean (declaration OMA.S_mo_204080.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ)), fun _ => ((1:ℝ),(0:ℝ)), fun _ => (-(1/2:ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0:ℝ),(1:ℝ)), fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1:ℝ),(0:ℝ))) + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0:ℝ),(1:ℝ))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    ext <;> simp
  · simp
  · exact ContinuousLinearMap.contDiff _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · intro x
    ext <;> simp [OMA.S_mo_204080.pullVector]
  · intro x a b
    ext <;> simp <;> (try ring)
  · intro x a
    ext <;> simp [OMA.S_mo_204080.pullOne] <;> (try ring)
  · intro x
    refine ⟨((1:ℝ),(0:ℝ)), ?_⟩
    intro h
    have h2 := congrArg Prod.snd h
    norm_num [OMA.S_mo_204080.pullOne] at h2
  · rintro ⟨Q, hQ⟩
    have h := hQ 0 ((0:ℝ),(1:ℝ)) ((0:ℝ),(1:ℝ))
    have e1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) ((0:ℝ),(1:ℝ)) = -((0:ℝ),(1:ℝ)) := by ext <;> simp
    have e2 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) (0 : ℝ × ℝ) = 0 := by simp
    simp only [OMA.S_mo_204080.pullTwo, e1, e2, map_neg, ContinuousLinearMap.neg_apply, neg_neg] at h
    have h3 := congrArg Prod.fst h
    simp at h3
