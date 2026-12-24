import OMAStatements.S_mo_220780

open OMA.S_mo_220780
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_220780.main := by
  intro D _ _ _
  exact has_limits_of_hasEqualizers_and_products
