import OMAStatements.S_mo_298243
import Mathlib

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

theorem OMA.solution : type_of% @OMA.S_mo_298243.main := by
  intro Y _ n
  infer_instance
