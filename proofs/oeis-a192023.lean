import OMAStatements.S_oeis_a192023

-- Credit (first proof): @agchua
-- n = 3: count 3 = 2, but the comb graph on 2 nodes has Wiener index 1.
open OMA.S_oeis_a192023 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192023.main) := by
  intro H
  have a : (comb 1).Adj (0, 0) (0, 1) := by simp [comb]
  have := H 3 (by norm_num)
  simp [show count 3 = 2 by decide, wiener, Fintype.sum_prod_type,
    SimpleGraph.dist_eq_one_iff_adj.2 a, SimpleGraph.dist_eq_one_iff_adj.2 a.symm] at this
