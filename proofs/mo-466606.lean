import OMAStatements.S_mo_466606
import Mathlib

/-!
Both classes are the universal class: every set `x` belongs to `{x}`, and every set `x`
belongs to the von Neumann stage indexed by the successor of its rank.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  apply Set.ext
  intro x
  exact ⟨fun _ => ⟨_, ZFSet.mem_vonNeumann_succ x⟩, fun _ => ⟨{x}, ZFSet.mem_singleton.2 rfl⟩⟩
