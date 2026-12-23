import OMAStatements.S_mo_398071
import Mathlib

/-!
In the group Circle, z^m * z^n = z^(m+n), and the coercion to ℂ is multiplicative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398071.main := by
  intro m n
  funext z
  rw [zpow_add, Circle.coe_mul]
