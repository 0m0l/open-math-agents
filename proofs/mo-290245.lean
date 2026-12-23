import OMAStatements.S_mo_290245
import Mathlib

-- Counterexample: A = 0, B = 1, C = 0, D = 0, E = 0, F = 1, G = 0, y₀ = 1, x = 1.
-- The side condition holds and the denominator is 1, but the line is constant (derivative 0)
-- while the right-hand side equals 1.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hl : OMA.S_mo_290245.line 0 1 0 1 = fun _ => 1 := by
    funext x
    simp [OMA.S_mo_290245.line]
  have key := h 0 1 0 0 0 1 0 1 (by norm_num) (by norm_num) 1 (by rw [hl]; norm_num)
  rw [hl] at key
  simp at key
