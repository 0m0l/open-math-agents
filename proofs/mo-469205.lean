import OMAStatements.S_mo_469205
open MeasureTheory UniformSpace OMA.S_mo_469205

theorem OMA.solution : type_of% @OMA.S_mo_469205.main := by
  rintro α _ E F _ _ _ _ μ T f x ⟨hi, hx⟩
  simpa only [HasIntegralIn, ContinuousLinearMap.completion_apply_coe, hx] using
    And.intro (T.completion.integrable_comp hi) (T.completion.integral_comp_comm hi)
