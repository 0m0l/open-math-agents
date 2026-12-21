import OMAStatements.S_arxiv_2207_02319

open OMA.S_arxiv_2207_02319
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02319.main := by
  intro Y _ _ ν η₁ η₂ ψ h₁ h₂ hψ h
  have hm : Measurable (fun t ↦ (t, ψ t)) := measurable_id.prodMk hψ
  constructor
  · apply Measure.support_subset_of_isClosed isClosed_closure
    rw [mem_ae_map_iff hm.aemeasurable isClosed_closure.measurableSet]
    exact Filter.Eventually.of_forall fun t ↦ subset_closure (mem_range_self t)
  · apply closure_minimal
    · rintro _ ⟨t, rfl⟩
      exact h t
    · exact isClosed_eq (h₁.comp continuous_fst) (h₂.comp continuous_snd)
