import OMAStatements.S_mo_270184
import Mathlib

open OMA.S_mo_270184

theorem OMA.solution : type_of% @OMA.S_mo_270184.main := by
  refine ⟨fun p hp => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, h⟩ := hp
    have h01 := h 1 0 (by decide)
    have h20 := h 2 0 (by decide)
    have h21 := h 2 1 (by decide)
    refine ⟨wedge (p 2) (p 0) * (p 1).2, -(wedge (p 2) (p 0) * (p 1).1),
      wedge (p 2) (p 1) * (p 0).2, -(wedge (p 2) (p 1) * (p 0).1), ?_, ?_⟩
    · have : wedge (p 2) (p 0) * (p 1).2 * -(wedge (p 2) (p 1) * (p 0).1) -
          -(wedge (p 2) (p 0) * (p 1).1) * (wedge (p 2) (p 1) * (p 0).2) =
          wedge (p 2) (p 0) * wedge (p 2) (p 1) * wedge (p 1) (p 0) := by
        simp only [wedge]; ring
      rw [this]; exact mul_ne_zero (mul_ne_zero h20 h21) h01
    · intro i; fin_cases i <;> simp [wedge, standard] <;> ring
  all_goals first
    | (refine ⟨fun i => ?_, fun i j hij => ?_⟩
       · fin_cases i <;> simp [standard, reversed]
       · fin_cases i <;> fin_cases j <;> simp_all [wedge, standard, reversed])
    | (rintro ⟨a, b, c, d, hd, h⟩
       have h0 := h 0; have h1 := h 1; have h2 := h 2
       simp [wedge, standard, reversed] at h0 h1 h2
       subst h0 h1
       have hd' : d = -a := by linarith
       subst hd'
       nlinarith [sq_nonneg a])
