import OMAStatements.S_mo_466818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := by
  intro A _ f
  have h1 : f (PresentedGroup.mk OMA.S_mo_466818.rels (FreeGroup.of 0 ^ 2)) = 1 := by
    rw [PresentedGroup.one_of_mem (by simp [OMA.S_mo_466818.rels]), map_one]
  have h2 : f (PresentedGroup.mk OMA.S_mo_466818.rels (FreeGroup.of 1 ^ 3)) = 1 := by
    rw [PresentedGroup.one_of_mem (by simp [OMA.S_mo_466818.rels]), map_one]
  have h3 : f (PresentedGroup.mk OMA.S_mo_466818.rels
      ((FreeGroup.of 0 * FreeGroup.of 1) ^ 7)) = 1 := by
    rw [PresentedGroup.one_of_mem (by simp [OMA.S_mo_466818.rels]), map_one]
  simp only [map_pow, map_mul] at h1 h2 h3
  set x := f (PresentedGroup.mk OMA.S_mo_466818.rels (FreeGroup.of 0))
  set y := f (PresentedGroup.mk OMA.S_mo_466818.rels (FreeGroup.of 1))
  have hxy : x * y = 1 := by
    have : (x * y) ^ 7 = (x ^ 2) ^ 3 * x * (y ^ 3) ^ 2 * y := by
      rw [mul_pow]; group
    rw [this, h1, h2] at h3; simpa using h3
  have hx : x = 1 := by
    have hy : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
    have : x ^ 3 = 1 := by
      have := h2; rw [hy, inv_pow, inv_eq_one] at this; exact this
    have e : x = x ^ 3 * (x ^ 2)⁻¹ := by group
    rw [e, this, h1]; simp
  have hy : y = 1 := by rw [hx, one_mul] at hxy; exact hxy
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
