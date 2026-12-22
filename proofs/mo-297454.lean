import OMAStatements.S_mo_297454
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  refine ⟨?_, ?_⟩
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have h : 0 < 1 + x ^ 2 := by positivity
    have hs : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h.le
    have hs0 : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp
    rw [hs]
  · rw [Complex.ofReal_arctan, Complex.arctan]
