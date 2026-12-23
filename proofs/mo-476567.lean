import OMAStatements.S_mo_476567
import Mathlib

open scoped Manifold ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476567.main) := by
  intro h
  have bad := h ℝ ℝ ∅ 0 Fin.elim0 (by simp [Set.InjOn])
  norm_num at bad
