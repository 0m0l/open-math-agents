import OMAStatements.S_arxiv_1906_06192

open OMA.S_arxiv_1906_06192

-- Unfold degree and let one contextual simp split the sums (adding, or subtracting under the
-- copies-present hypothesis) and evaluate the complete-graph row sum as (n-1) copies of mu.
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06192.main := by
  unfold degree
  simp +contextual [Finset.sum_add_distrib, Finset.sum_tsub_distrib, complete, Finset.sum_ite,
    Finset.filter_ne', mul_comm]
