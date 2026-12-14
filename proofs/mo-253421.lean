import OMAStatements.S_mo_253421
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_253421.main := by
  intro R _ h2 A B
  have hne : (-1 : R) ≠ 1 := by
    intro h; apply h2; linear_combination -h
  refine ⟨⟨-1, ?_, ?_, ?_⟩, ⟨-1, ?_, ?_, ?_⟩⟩
  · intro h
    have := congrArg (fun g : SpecialLinearGroup (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) 0 0) h
    simp at this
    exact hne this
  · ext i j; simp
  · ext i j; simp
  · intro h
    have := congrArg (fun g : GL (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) 0 0) h
    simp at this
    exact hne this
  · simp
  · simp
