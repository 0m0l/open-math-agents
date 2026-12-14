import OMAStatements.S_mo_408674
import Mathlib

open OMA.S_mo_408674

theorem OMA.solution : type_of% @OMA.S_mo_408674.main := by
  refine ⟨fun x y z t => ?_, fun l a h => ?_, fun l b h => ?_⟩
  · simp [Q]
  · have hP : P l 0 0 1 a = 0 := by unfold P; linear_combination h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Q, Qx, Qy, Qz, Qt, hP]
  · have hP : P l b 1 1 1 = 2 * b := by unfold P; linear_combination (b + 3) * h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Q, Qx, Qy, Qz, Qt, hP]
    · linear_combination b * h
    · linear_combination (1 + 8 * l * b) * h
    all_goals linear_combination (b + 8 * l * b) * h
