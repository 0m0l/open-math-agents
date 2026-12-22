import OMAStatements.S_oeis_a187252
import Mathlib

open OMA.S_oeis_a187252 PowerSeries Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a187252.main := by
  intro G hG n hn
  have E k : coeff (k + 2) G = coeff (k + 1) G + 1 / (k + 2) - 2 ^ k / (k + 2)! := by
    have h := congrArg (coeff (k + 2)) hG
    simp [mul_sub, coeff_X, logOneSub] at h
    linear_combination h / 4
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, E, factorial]
  field
