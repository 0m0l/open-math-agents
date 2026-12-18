import OMAStatements.S_oeis_a261931
import Mathlib

open OMA.S_oeis_a261931 in
theorem OMA.S_oeis_a261931.len_build : ∀ k, (build k).length = 2 * k + 2 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [build, step, ih]; ring

open OMA.S_oeis_a261931 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 : 2 * (m + 1) / 2 = m + 1 := by omega
  simp only [a261931, h2, build, step]
  have hl := len_build m
  rw [List.getD_append _ _ _ _ (by simp [hl]; omega), List.getD_append_right _ _ _ _ (by simp [hl]; omega)]
  rw [hl, show 2 * (m + 1) - (2 * m + 2) = 0 by omega]
  simp
