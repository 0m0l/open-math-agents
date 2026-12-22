import OMAStatements.S_mo_209900

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hF hconv hU
  have hd := hasDerivAt_of_tendstoUniformlyOnFilter hU
    (Filter.Eventually.of_forall fun n => hF n.1 n.2) (Filter.Eventually.of_forall fun y => hconv y)
  exact not_differentiableAt_abs_zero hd.differentiableAt
