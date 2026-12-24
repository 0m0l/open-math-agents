import OMAStatements.S_mo_339573
import Mathlib
-- Credit: @pankajarm

open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339573.main) := by
  intro h
  have hD : (-1 : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := by
    simpa using (Matrix.isHermitian_one (n := Fin 1) (α := ℂ)).neg
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
  have e := h 1 le_rfl (-1) 1 hD hS (by simp)
  set A : Matrix (Fin 1) (Fin 1) ℂ := 1 + Complex.I • 1 with hA
  set B : Matrix (Fin 1) (Fin 1) ℂ := -1 + Complex.I • 1 with hB
  have dA : IsUnit A.det := by
    rw [Matrix.det_unique]
    simp only [hA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have dB : IsUnit B.det := by
    rw [Matrix.det_unique]
    simp only [hB, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have eAB : A = B := by
    rw [← Matrix.nonsing_inv_nonsing_inv A dA, ← Matrix.nonsing_inv_nonsing_inv B dB, e]
  have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) eAB
  simp [hA, hB] at this
  norm_num at this
