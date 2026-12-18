import OMAStatements.S_mo_108599
import Mathlib

open OMA.S_mo_108599 in
theorem OMA.solution : type_of% @OMA.S_mo_108599.main := by
  intro N K S _ _
  rw [expectedShared, ← Finset.sum_div]
  congr 1
  simp only [shared, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_boole, ← Finset.card_filter, ← Finset.card_powersetCard]
  congr 2
  ext P
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
  aesop
