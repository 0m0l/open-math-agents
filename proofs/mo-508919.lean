import OMAStatements.S_mo_508919
import Mathlib

/-!
# Disproof of `mo-508919`

Problem: Bogdan Grechuk, https://mathoverflow.net/questions/508919 (CC BY-SA).
Exhibits an explicit integer solution `(x, y, z)` to `(3x - 1)y^2 + x z^2 = x^3 - 2`,
as posted on MathOverflow question 508919 (found by GPT 6.3 Astra Ultra and Claude Fable 5.2).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508919.main) := by
  intro h
  exact h ⟨78417737604346066, 19775147899571350, 70541988543237903, by norm_num⟩
