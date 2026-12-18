import OMAStatements.S_mo_457613
import Mathlib

open OMA.S_mo_457613

lemma gamma_zero (n : ℕ) : gamma 0 n = 1 := by
  induction n with
  | zero => simp [gamma]
  | succ n ih =>
    simp [gamma, ih]

theorem OMA.solution : type_of% @OMA.S_mo_457613.main := by
  constructor
  · intro n hn H hH
    interval_cases n <;> interval_cases H <;> decide
  · intro n
    induction n with
    | zero => norm_num [gamma]
    | succ n ih =>
      rcases ih with ⟨i1, i2, i3, i4, i5, i6, i7⟩
      have hz := gamma_zero n
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7]
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
        ring
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
        ring
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
        ring
      constructor
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
        ring
      · simp [gamma, hz, i1, i2, i3, i4, i5, i6, i7, Finset.sum_range_succ]
        ring
