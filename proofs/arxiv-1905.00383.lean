import OMAStatements.S_arxiv_1905_00383

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH _ _ hSE f
  set G' : MeasurableSpace Ω := G ⊔ MeasurableSpace.generateFrom {E} with hG'def
  have hG' : G' ≤ m₀ := sup_le hG (MeasurableSpace.generateFrom_le (by
    intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hE))
  have hE' : MeasurableSet[G'] E :=
    le_sup_right (a := G) _ (MeasurableSpace.measurableSet_generateFrom rfl)
  have hfi : Integrable f μ := (integrable_const (1:ℝ)).indicator (hH.inter hE)
  have hfE : E.indicator f = f := by
    simp only [f, Set.indicator_indicator]
    congr 1; ext x; simp [and_comm, and_assoc]
  have hcE : μ[f | G'] =ᵐ[μ] E.indicator (μ[f | G']) := by
    have := condExp_indicator (m := G') (μ := μ) hfi hE'
    rw [hfE] at this; exact this
  have key : μ[f | F] =ᵐ[μ] μ[μ[f | G'] | F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hF integrable_condExp
      (fun s _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro S hS _
    rw [setIntegral_condExp hF hfi hS, setIntegral_congr_ae (hF S hS) (hcE.mono fun x hx _ => hx),
      setIntegral_indicator hE, setIntegral_condExp hG' hfi (hSE S hS),
      ← setIntegral_indicator hE, hfE]
  exact (Filter.EventuallyEq.symm key).mono fun x hx => by simp only [Set.indicator]; rw [hx]
