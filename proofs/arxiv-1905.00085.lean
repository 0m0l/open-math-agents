import OMAStatements.S_arxiv_1905_00085

open OMA.S_arxiv_1905_00085
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00085.main := by
  intro n κ
  rw [← Fintype.sum_mul_sum (fun i : Fin n => κ i ^ 2) (fun i : Fin n => κ i ^ 2)]
  ring
