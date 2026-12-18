import OMAStatements.S_mo_373950
import Mathlib

open OMA.S_mo_373950 in
theorem OMA.solution : type_of% @OMA.S_mo_373950.main := by
  refine ⟨![0, 1], ![0, 2], ![1/2, 1/2], ![1/2, 1/2], ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · rintro ⟨e, -, he⟩
    have h := he 0 1
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    have key : ∀ a b : Fin 2, a ≠ b → |(![0, 2] : Fin 2 → ℝ) a - ![0, 2] b| = 2 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
    rw [key _ _ hne] at h
    norm_num at h
