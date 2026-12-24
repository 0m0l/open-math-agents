import OMAStatements.S_mo_186445
import Mathlib

/-!
Testing the quadratic form on the basis vector `Pi.single k 1` gives `0 < -J k k`,
so every diagonal entry is negative and so is their sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have key : ∀ k, J k k < 0 := by
    intro k
    have hk := h (Pi.single k 1) (by simp)
    simp [Pi.single_apply] at hk
    linarith
  rw [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]
