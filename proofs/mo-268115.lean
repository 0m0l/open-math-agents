import OMAStatements.S_mo_268115
import Mathlib

open scoped ComplexOrder in
open OMA.S_mo_268115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  let J : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun u x => u 0 * (x : ℂ) + u 1 * (1 - (x : ℂ))
      map_add' := by intro u w; funext x; simp; ring
      map_smul' := by intro c u; funext x; simp; ring }
  have hJ : Function.Injective J := by
    intro u w huw
    have h0 := congrFun huw 0
    have h1 := congrFun huw 1
    simp [J] at h0 h1
    funext i; fin_cases i
    · exact h1
    · exact h0
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hu : Radial (J ![1, 1]) := by
    intro x y _
    simp [J]
  have key := h 2 J hJ S hS ![1, 1] hu Real.pi 1 (-1) (by norm_num)
  have hE : ((Real.pi : ℂ) * Complex.I) • S = Matrix.diagonal ![(Real.pi : ℂ) * Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  rw [hE, Matrix.exp_diagonal] at key
  simp [J, Matrix.mulVec_diagonal, ← Complex.exp_eq_exp_ℂ] at key
  norm_num at key
