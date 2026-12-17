import OMAStatements.S_arxiv_1807_05741
import Mathlib
open OMA.S_arxiv_1807_05741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  refine ⟨fun n β => ?_, fun n κ₃ κ₄ => ?_⟩
  · simp only [expect₁, mass₁, vals₁, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · simp only [expect₂, mass₂, vals₂, Fin.sum_univ_succ, Fin.sum_univ_zero, cumulant₃, cumulant₄,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · ring
    · ring
    · intro h
      have h1 := h 1
      have h3 := h 3
      simp only [mass₂, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_succ] at h1 h3
      have e : (3 : Fin 5) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
      rw [e] at h3
      simp only [Matrix.cons_val_succ, Matrix.cons_val_zero] at h3
      norm_num
      linarith
