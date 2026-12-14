import OMAStatements.S_mo_358971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358971.main := by
  intro E _ side A _ p q geom hpq hg e
  rw [hg, hg, hg, hg]
  have key : ∀ a, OMA.S_mo_358971.ends (p e a) (q e a) 0 - OMA.S_mo_358971.ends (p e a) (q e a) 1
      + OMA.S_mo_358971.ends (p e a) (q e a) 2 - OMA.S_mo_358971.ends (p e a) (q e a) 3
      = 2 * OMA.S_mo_358971.sign (p e a) (q e a) := by
    intro a
    have := hpq e a
    generalize p e a = i at *
    generalize q e a = j at *
    revert i j
    decide
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [key]
  rw [← Finset.mul_sum]
  omega
