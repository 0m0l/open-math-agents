import OMAStatements.S_mo_436687
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  obtain ⟨r, hr, a, b, hab, -⟩ := h ℚ 1 0 Nat.zero_lt_one (fun _ _ => 1) (fun _ j => j.elim0)
  have hr0 : r = 0 := Nat.le_zero.mp hr
  subst hr0
  have := congrFun (congrFun hab 0) 0
  simp [Matrix.mul_apply] at this
