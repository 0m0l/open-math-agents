import OMAStatements.S_mo_402538
import Mathlib

-- Enlarging the set only decreases infDist; then use maximality of x over the pool.
theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  exact (Metric.infDist_le_infDist_of_subset (Set.subset_insert x selected) hs).trans (hx y hy)
