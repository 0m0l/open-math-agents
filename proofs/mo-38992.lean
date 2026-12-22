import OMAStatements.S_mo_38992
import Mathlib

open OMA.S_mo_38992 in
theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  intro x hx
  cases x with
  | Binter a b =>
    have h : a + 2 - 1 = a + 1 := by omega
    by_cases ha : a = 0
    · subst ha; simp [parts, fork, total, selectedLabel]; field_simp; norm_num
    · simp [parts, fork, total, selectedLabel, ha, h]; field_simp; ring
  | Bend a =>
    have h : a + 2 - 1 = a + 1 := by omega
    by_cases ha : a = 0
    · subst ha; simp [parts, fork, total, selectedLabel]; norm_num
    · simp [parts, fork, total, selectedLabel, ha, h]; field_simp; ring
  | Cinter a b =>
    simp [parts, total, selectedLabel]; field_simp; ring
  | Dinter a b =>
    have h : a + 2 - 1 = a + 1 := by omega
    have h' : b + 2 - 1 = b + 1 := by omega
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [parts, fork, total, selectedLabel, ha, hb, h, h'] <;> field_simp <;> ring
  | Ecentre t =>
    fin_cases t <;> simp [parts, arms, centre, armLabels, total, selectedLabel, List.range_succ] <;> norm_num
  | Earm t a p =>
    fin_cases t <;> fin_cases a <;> fin_cases p <;>
      simp [eligible, arms, centre, armLabels, List.range_succ] at hx <;>
      simp [parts, arms, centre, armLabels, starH, List.insertionSort, total, selectedLabel, List.range_succ] <;> norm_num
  | F p =>
    fin_cases p <;> simp [parts, total, selectedLabel] <;> norm_num
  | G p =>
    fin_cases p <;> simp [parts, total, selectedLabel] <;> norm_num
