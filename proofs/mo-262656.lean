import OMAStatements.S_mo_262656
import Mathlib
open Set OMA.S_mo_262656
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262656.main) := by
  intro h
  have := ((h _ isOpen_Ioo (nonempty_Ioo.2 one_pos) fun _ => (1:ℝ)).1 ⟨0, MeasureTheory.integrableOn_zero, fun ε he => ⟨fun _ => 1, ⟨contDiffOn_const, by simp, by simp, 1, by simp⟩, by simp [he.le], by simp [he.le]⟩⟩).1.2 1 one_pos
  simp at this
  linarith [isCompact_Ioo_iff (a := (0:ℝ)) (b := 1) |>.1 this]
