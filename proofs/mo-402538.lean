import OMAStatements.S_mo_402538
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  calc Metric.infDist y (insert x selected) ≤ Metric.infDist y selected :=
        Metric.infDist_le_infDist_of_subset (Set.subset_insert _ _) hs
    _ ≤ _ := hx y hy
