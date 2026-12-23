import OMAStatements.S_mo_468519

open OMA.S_mo_468519
open Set
open scoped Matroid

theorem OMA.solution : type_of% @OMA.S_mo_468519.main := by
  classical
  intro α M e he A
  rw [Matroid.deleteElem_indep_iff, he.contractElem_indep_iff]
  by_cases h : e ∈ A
  · simp [h, Set.insert_sdiff_self_of_mem h]
  · simp [h]
