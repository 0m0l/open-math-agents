import OMAStatements.S_mo_303323
import Mathlib

open OMA.S_mo_303323 in
/-- The Pluecker relation is a polynomial identity; a minor of the twisted shift is either the minor (i+1, j+1) of A or, when j is the last column, the minor (0, i+1) of A. -/
theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  constructor
  · intro R _ A
    simp only [minor2]
    ring
  · intro n A hA i j hij
    have hi : (i : ℕ) < n := by
      have h1 := j.2
      have h2 : (i : ℕ) < j := hij
      omega
    simp only [minor2, twistedShift]
    rw [dif_pos hi, dif_pos hi]
    by_cases hj : (j : ℕ) < n
    · rw [dif_pos hj, dif_pos hj]
      have h := hA ⟨i + 1, Nat.succ_lt_succ hi⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
        (by rw [Fin.lt_def]; show (i : ℕ) + 1 < j + 1; have h2 : (i : ℕ) < j := hij; omega)
      simp only [minor2] at h
      exact h
    · rw [dif_neg hj, dif_neg hj]
      have h := hA 0 ⟨i + 1, Nat.succ_lt_succ hi⟩
        (by rw [Fin.lt_def]; show (0 : ℕ) < i + 1; omega)
      simp only [minor2] at h
      linarith
