import OMAStatements.S_mo_383157
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open OMA.S_mo_383157

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    unfold virasoroCocycle
    by_cases h : n + m = 0
    · have h' : m + n = 0 := by omega
      have hm : m = -n := by omega
      rw [if_pos h, if_pos h', hm]
      push_cast
      ring
    · have h' : ¬ m + n = 0 := by omega
      rw [if_neg h, if_neg h', neg_zero]
  · intro n m k
    unfold virasoroCocycle
    by_cases h : n + m + k = 0
    · have h1 : (n + m) + k = 0 := by omega
      have h2 : (m + k) + n = 0 := by omega
      have h3 : (k + n) + m = 0 := by omega
      have hk : k = -(n + m) := by omega
      rw [if_pos h1, if_pos h2, if_pos h3, hk]
      push_cast
      ring
    · have h1 : ¬ (n + m) + k = 0 := by omega
      have h2 : ¬ (m + k) + n = 0 := by omega
      have h3 : ¬ (k + n) + m = 0 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      ring
