import OMAStatements.S_mo_94992
import Mathlib

open OMA.S_mo_94992

theorem OMA.solution : type_of% @OMA.S_mo_94992.main := by
  intro xs
  induction xs with
  | nil =>
      intro target
      by_cases h : (0 : ℤ) = target
      · subst target
        simp [subsetSumTable, List.sublists'_nil]
      · simp [subsetSumTable, List.sublists'_nil, h]
  | cons a xs ih =>
      intro target
      rw [subsetSumTable]
      simp only [Finsupp.onFinset_apply]
      rw [ih target, ih (target - a)]
      rw [List.sublists'_cons, List.countP_append, List.countP_map]
      congr 1
      apply List.countP_congr
      intro ys _
      rw [Function.comp_apply, List.sum_cons]
      by_cases h : a + ys.sum = target
      · have h2 : ys.sum = target - a := by omega
        simp [h2]
      · have h2 : ¬ ys.sum = target - a := by omega
        simp [h, h2]
